const http = require("node:http");
const fs = require("node:fs");
const path = require("node:path");
const { randomBytes, randomInt, createHash, createCipheriv, createDecipheriv, scrypt, timingSafeEqual } = require("node:crypto");
const { promisify } = require("node:util");
const zlib = require("node:zlib");
const mysql = require("mysql2/promise");
const nodemailer = require("nodemailer");
const dns = require("node:dns").promises;
const https = require("node:https");
const { McpServer } = require("@modelcontextprotocol/sdk/server/mcp.js");
const { StreamableHTTPServerTransport } = require("@modelcontextprotocol/sdk/server/streamableHttp.js");
const { z } = require("zod");
const { createApiKey, hashApiKey, verifyApiKey } = require("./integrations/security");
const { WEBHOOK_EVENTS, isPublicAddress, parseWebhookUrl, validateWebhookEvents, signWebhook } = require("./integrations/webhooks");

const scryptAsync = promisify(scrypt);
const publicDir = path.join(__dirname, "public");
const publicOrigin = (() => { try { const candidate = new URL(process.env.PUBLIC_BASE_URL || "https://lumekh.com"); return candidate.protocol === "https:" && !candidate.username && !candidate.password ? candidate.origin : "https://lumekh.com"; } catch (_) { return "https://lumekh.com"; } })();
const adminEmail = String(process.env.ADMIN_EMAIL || "lumekh000@gmail.com").trim().toLowerCase();
const mailUser = process.env.SMTP_USER || "noreply@lumekh.com";
const mimeTypes = { ".css": "text/css; charset=utf-8", ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".svg": "image/svg+xml", ".png": "image/png", ".jpg": "image/jpeg", ".webp": "image/webp" };
const SECURITY_HEADERS = Object.freeze({
  "Content-Security-Policy": "default-src 'self'; base-uri 'self'; object-src 'none'; frame-ancestors 'none'; form-action 'self'; script-src 'self'; script-src-attr 'none'; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src 'self' data: https://fonts.gstatic.com; img-src 'self' data: https:; media-src 'self' data: https:; connect-src 'self'; frame-src 'self'; manifest-src 'self'; worker-src 'self'; upgrade-insecure-requests",
  "X-Content-Type-Options": "nosniff",
  "X-Frame-Options": "DENY",
  "Referrer-Policy": "strict-origin-when-cross-origin",
  "Strict-Transport-Security": "max-age=31536000",
  "Permissions-Policy": "camera=(), microphone=(), geolocation=()"
});

const dbConfigured = Boolean(process.env.DB_NAME && process.env.DB_USER && process.env.DB_PASSWORD);
const dbPool = dbConfigured ? mysql.createPool({
  host: process.env.DB_HOST === "localhost" ? "127.0.0.1" : (process.env.DB_HOST || "127.0.0.1"),
  port: Number(process.env.DB_PORT || 3306),
  user: process.env.DB_USER,
  password: process.env.DB_PASSWORD,
  database: process.env.DB_NAME,
  waitForConnections: true,
  connectionLimit: 8,
  queueLimit: 0,
  timezone: "Z",
  decimalNumbers: true
}) : null;
let dbReady = false;
const loginAttempts = new Map();
const MAX_LOGIN_ATTEMPT_KEYS = 10000;
const mcpRateLimits = new Map();
let webhookWorkerTimer = null;
let webhookWorkerBusy = false;

function decodePngRgba(input) {
  if (!Buffer.isBuffer(input) || input.length < 33 || input.toString("ascii", 1, 4) !== "PNG") return null;
  let width=0,height=0,bitDepth=0,colorType=0,interlace=0;const chunks=[];
  for(let offset=8;offset+12<=input.length;){const length=input.readUInt32BE(offset),type=input.toString("ascii",offset+4,offset+8),data=input.subarray(offset+8,offset+8+length);if(type==="IHDR"){width=data.readUInt32BE(0);height=data.readUInt32BE(4);bitDepth=data[8];colorType=data[9];interlace=data[12]}else if(type==="IDAT")chunks.push(data);else if(type==="IEND")break;offset+=length+12}
  if(!width||!height||width>512||height>512||bitDepth!==8||colorType!==6||interlace!==0)return null;
  const packed=zlib.inflateSync(Buffer.concat(chunks)),stride=width*4,raw=Buffer.alloc(stride*height);let p=0;
  for(let y=0;y<height;y++){const filter=packed[p++],row=y*stride;for(let x=0;x<stride;x++){const value=packed[p++],left=x>=4?raw[row+x-4]:0,up=y?raw[row-stride+x]:0,upperLeft=y&&x>=4?raw[row-stride+x-4]:0;let predictor=0;if(filter===1)predictor=left;else if(filter===2)predictor=up;else if(filter===3)predictor=Math.floor((left+up)/2);else if(filter===4){const estimate=left+up-upperLeft,dl=Math.abs(estimate-left),du=Math.abs(estimate-up),dul=Math.abs(estimate-upperLeft);predictor=dl<=du&&dl<=dul?left:du<=dul?up:upperLeft}else if(filter!==0)throw new Error("Unsupported logo PNG filter");raw[row+x]=(value+predictor)&255}}
  const rgb=Buffer.alloc(width*height*3),alpha=Buffer.alloc(width*height);for(let i=0,j=0;i<raw.length;i+=4,j++){rgb[j*3]=raw[i];rgb[j*3+1]=raw[i+1];rgb[j*3+2]=raw[i+2];alpha[j]=raw[i+3]}return{width,height,rgb,alpha};
}

function makePdf(objects) {
  const parts=[Buffer.from("%PDF-1.4\n","ascii")],offsets=[0];let length=parts[0].length;
  for(let i=1;i<objects.length;i++){offsets[i]=length;const part=Buffer.concat([Buffer.from(i+" 0 obj\n","ascii"),Buffer.isBuffer(objects[i])?objects[i]:Buffer.from(String(objects[i]),"binary"),Buffer.from("\nendobj\n","ascii")]);parts.push(part);length+=part.length}
  const xref=length;let tail="xref\n0 "+objects.length+"\n0000000000 65535 f \n";for(let i=1;i<objects.length;i++)tail+=String(offsets[i]).padStart(10,"0")+" 00000 n \n";tail+="trailer\n<< /Size "+objects.length+" /Root 1 0 R >>\nstartxref\n"+xref+"\n%%EOF";parts.push(Buffer.from(tail,"ascii"));return Buffer.concat(parts);
}

function brandedInvoicePdf({title,number,date,status,customer,email,phone,address,service,provider,dates,items,total,notes}) {
  const esc=value=>String(value??"—").replace(/₹/g,"INR ").replace(/™/g,"\\231").replace(/[^\x20-\x7E\\]/g,"").replace(/\\(?![0-7]{3})/g,"\\\\").replace(/\(/g,"\\(").replace(/\)/g,"\\)").replace(/\s+/g," ").trim()||"—";
  const commands=[],text=(value,x,y,size=10,color="0.12 0.12 0.13")=>commands.push("BT /F1 "+size+" Tf "+color+" rg 1 0 0 1 "+x+" "+y+" Tm ("+esc(value)+") Tj ET"),roundRect=(x,y,w,h,r,fill,stroke=null,lw=1)=>{const path=[(x+r)+" "+y+" m",(x+w-r)+" "+y+" l"];const arc=(cx,cy,from,to)=>{for(let i=1;i<=6;i++){const a=(from+(to-from)*i/6)*Math.PI/180;path.push((cx+r*Math.cos(a))+" "+(cy+r*Math.sin(a))+" l")}};arc(x+w-r,y+r,-90,0);arc(x+w-r,y+h-r,0,90);arc(x+r,y+h-r,90,180);arc(x+r,y+r,180,270);commands.push("q "+(stroke?lw+" w "+stroke+" RG ":"")+fill+" rg "+path.join(" ")+" h "+(stroke?"B":"f")+" Q")};
  commands.push("0.98 0.97 0.95 rg 0 0 595 842 re f");roundRect(34,731,535,76,18,"0.07 0.07 0.08",null);roundRect(30,736,535,76,18,"0.07 0.07 0.08","0.07 0.07 0.08",1.2);text("LuMekH™",98,778,18,"1 1 1");text("LOVE WE MAKE",99,761,7,"0.91 0.87 0.85");text(title,380,783,14,"1 1 1");text("#"+number,380,760,10,"1 1 1");
  text("INVOICE SUMMARY",42,704,8,"0.91 0.25 0.17");text("Issued "+date,42,684,10);text("Status: "+status,365,684,10);
  roundRect(42,548,519,104,8,"0.07 0.07 0.08",null);roundRect(38,553,519,104,8,"1 1 1","0.07 0.07 0.08",1.2);text("CUSTOMER",54,630,8,"0.91 0.25 0.17");text(customer,54,608,12);text(email,54,589,9,"0.36 0.35 0.38");text(phone,320,608,10);text(address,320,589,9,"0.36 0.35 0.38");
  text(title==="Booking invoice"?"BOOKING DETAILS":"ORDER DETAILS",42,525,8,"0.91 0.25 0.17");text(service,42,502,12);if(provider)text("Provider: "+provider,42,483,9,"0.36 0.35 0.38");
  let y=460;if(dates?.length){text("BOOKING DATE(S)",42,y,8,"0.91 0.25 0.17");y-=17;const dateLine=dates.join(" · ");for(let i=0;i<dateLine.length;i+=86){text(dateLine.slice(i,i+86),42,y,8,"0.36 0.35 0.38");y-=13;if(i>=172)break}y-=4}
  const rows=items?.length?items:[{name:"Service booking",quantity:1,price:total,total}];const rowCount=Math.min(rows.length,10),tableHeight=54+22*rowCount,tableBottom=y-42-22*rowCount;roundRect(46,tableBottom-4,511,tableHeight,9,"0.07 0.07 0.08",null);roundRect(42,tableBottom,511,tableHeight,9,"1 1 1","0.07 0.07 0.08",1.2);text("ITEM",48,y-2,8,"0.36 0.35 0.38");text("QTY",345,y-2,8,"0.36 0.35 0.38");text("UNIT PRICE",405,y-2,8,"0.36 0.35 0.38");text("AMOUNT",493,y-2,8,"0.36 0.35 0.38");commands.push("0.90 0.86 0.82 RG 42 "+(y-12)+" m 553 "+(y-12)+" l S");y-=30;for(const item of rows.slice(0,10)){text(item.name||item.product_name||"Item",48,y,9);text(String(item.quantity||1),350,y,9);text("INR "+Number(item.price??item.unitPrice??0).toFixed(2),405,y,8);text("INR "+Number(item.total??item.line_total??Number(item.price??item.unitPrice??0)*Number(item.quantity||1)).toFixed(2),493,y,8);y-=22}
  if(notes){y-=5;text("Notes: "+notes,48,y,8,"0.36 0.35 0.38");y-=18}
  commands.push("0.90 0.86 0.82 RG 42 "+(y-2)+" m 553 "+(y-2)+" l S");roundRect(349,y-74,208,52,8,"0.07 0.07 0.08",null);roundRect(345,y-70,208,52,8,"1 1 1","0.07 0.07 0.08",1.2);text("TOTAL",360,y-40,9,"0.36 0.35 0.38");text("INR "+Number(total||0).toFixed(2),435,y-42,13,"0.91 0.25 0.17");text("Thank you for choosing LuMekH™.",42,54,9,"0.36 0.35 0.38");text("This document is a transaction summary, not a tax invoice.",42,38,7,"0.48 0.46 0.45");
  const content=Buffer.from(commands.join("\n"),"ascii"),objects=[null,"<< /Type /Catalog /Pages 2 0 R >>","<< /Type /Pages /Kids [3 0 R] /Count 1 >>",null,"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",null,null,null,null];
  let resources="/Font << /F1 4 0 R >>";objects[4]="<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>";try{const logo=decodePngRgba(fs.readFileSync(path.join(publicDir,"assets/lumekh-logo.png")));if(logo){const alpha=zlib.deflateSync(logo.alpha),rgb=zlib.deflateSync(logo.rgb);objects[6]=Buffer.concat([Buffer.from("<< /Type /XObject /Subtype /Image /Width "+logo.width+" /Height "+logo.height+" /ColorSpace /DeviceGray /BitsPerComponent 8 /Filter /FlateDecode /Length "+alpha.length+" >>\nstream\n","ascii"),alpha,Buffer.from("\nendstream","ascii")]);objects[7]=Buffer.concat([Buffer.from("<< /Type /XObject /Subtype /Image /Width "+logo.width+" /Height "+logo.height+" /ColorSpace /DeviceRGB /BitsPerComponent 8 /SMask 6 0 R /Filter /FlateDecode /Length "+rgb.length+" >>\nstream\n","ascii"),rgb,Buffer.from("\nendstream","ascii")]);resources+=" /XObject << /Logo 7 0 R >>";commands.splice(3,0,"q 42 0 0 42 48 753 cm /Logo Do Q");}}
  catch(error){console.warn("Could not embed LuMekH logo in invoice PDF:",error.message)}
  objects[3]="<< /Type /Page /Parent 2 0 R /MediaBox [0 0 595 842] /Resources << "+resources+" >> /Contents 5 0 R >>";const finalContent=Buffer.from(commands.join("\n"),"ascii");objects[5]=Buffer.concat([Buffer.from("<< /Length "+finalContent.length+" >>\nstream\n","ascii"),finalContent,Buffer.from("\nendstream","ascii")]);return makePdf(objects);
}


const schema = [
  "CREATE TABLE IF NOT EXISTS app_users (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, name VARCHAR(120) NOT NULL, email VARCHAR(254) NOT NULL UNIQUE, phone VARCHAR(40) NOT NULL DEFAULT '', password_hash VARCHAR(255) NOT NULL, role ENUM('customer','admin') NOT NULL DEFAULT 'customer', email_verified TINYINT(1) NOT NULL DEFAULT 0, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_users_created (created_at)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS app_sessions (token_hash CHAR(64) NOT NULL PRIMARY KEY, user_id BIGINT UNSIGNED NOT NULL, csrf_token CHAR(64) NOT NULL, expires_at DATETIME NOT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_sessions_user (user_id), INDEX idx_sessions_expiry (expires_at), CONSTRAINT fk_sessions_user FOREIGN KEY (user_id) REFERENCES app_users(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS email_tokens (token_hash CHAR(64) NOT NULL PRIMARY KEY, user_id BIGINT UNSIGNED NOT NULL, purpose ENUM('verify','reset') NOT NULL, expires_at DATETIME NOT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_email_tokens_user (user_id), CONSTRAINT fk_email_tokens_user FOREIGN KEY (user_id) REFERENCES app_users(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS products (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, name VARCHAR(160) NOT NULL, description TEXT NOT NULL, price DECIMAL(10,2) NOT NULL, stock INT NULL, image_url VARCHAR(1000) NULL, active TINYINT(1) NOT NULL DEFAULT 1, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_products_active (active, created_at)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS services (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, name VARCHAR(160) NOT NULL, description TEXT NOT NULL, duration_minutes SMALLINT UNSIGNED NOT NULL DEFAULT 60, price DECIMAL(10,2) NOT NULL DEFAULT 0, active TINYINT(1) NOT NULL DEFAULT 1, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_services_active (active, created_at)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS service_images (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, service_id BIGINT UNSIGNED NOT NULL, image_url VARCHAR(1000) NOT NULL, sort_order SMALLINT UNSIGNED NOT NULL DEFAULT 0, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_service_images (service_id,sort_order), CONSTRAINT fk_service_image_service FOREIGN KEY (service_id) REFERENCES services(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS service_categories (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, name VARCHAR(120) NOT NULL UNIQUE, description VARCHAR(1000) NOT NULL DEFAULT '', active TINYINT(1) NOT NULL DEFAULT 1, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS booking_resources (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, resource_type ENUM('agent','studio') NOT NULL, name VARCHAR(160) NOT NULL, email VARCHAR(254) NOT NULL DEFAULT '', location VARCHAR(500) NOT NULL DEFAULT '', timezone VARCHAR(80) NOT NULL DEFAULT 'Asia/Kolkata', active TINYINT(1) NOT NULL DEFAULT 1, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_booking_resources (resource_type,active,name)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS service_extras (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, service_id BIGINT UNSIGNED NOT NULL, name VARCHAR(160) NOT NULL, description VARCHAR(1000) NOT NULL DEFAULT '', price DECIMAL(10,2) NOT NULL DEFAULT 0, duration_minutes SMALLINT UNSIGNED NOT NULL DEFAULT 0, price_per_day TINYINT(1) NOT NULL DEFAULT 0, active TINYINT(1) NOT NULL DEFAULT 1, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_service_extras (service_id,active), CONSTRAINT fk_service_extra_service FOREIGN KEY (service_id) REFERENCES services(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS google_calendar_oauth_states (state_hash CHAR(64) NOT NULL PRIMARY KEY, resource_id BIGINT UNSIGNED NOT NULL, user_id BIGINT UNSIGNED NOT NULL, expires_at DATETIME NOT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_google_oauth_expiry (expires_at), CONSTRAINT fk_google_oauth_resource FOREIGN KEY (resource_id) REFERENCES booking_resources(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS google_calendar_events (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, booking_id BIGINT UNSIGNED NOT NULL, resource_id BIGINT UNSIGNED NOT NULL, google_event_id VARCHAR(255) NOT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_google_booking_resource (booking_id,resource_id), UNIQUE KEY uq_google_event_id (resource_id,google_event_id), CONSTRAINT fk_google_event_resource FOREIGN KEY (resource_id) REFERENCES booking_resources(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS booking_settings (setting_key VARCHAR(80) NOT NULL PRIMARY KEY, setting_value TEXT NOT NULL, updated_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP ON UPDATE CURRENT_TIMESTAMP) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS bookings (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, user_id BIGINT UNSIGNED NOT NULL, service_id BIGINT UNSIGNED NOT NULL, starts_at DATETIME NOT NULL, status ENUM('requested','confirmed','cancelled','completed') NOT NULL DEFAULT 'requested', notes VARCHAR(1000) NOT NULL DEFAULT '', created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_bookings_start (starts_at, status), INDEX idx_bookings_user (user_id, starts_at), CONSTRAINT fk_bookings_user FOREIGN KEY (user_id) REFERENCES app_users(id), CONSTRAINT fk_bookings_service FOREIGN KEY (service_id) REFERENCES services(id)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS orders (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, user_id BIGINT UNSIGNED NOT NULL, total DECIMAL(10,2) NOT NULL, status ENUM('new','processing','completed','cancelled') NOT NULL DEFAULT 'new', full_name VARCHAR(160) NOT NULL, phone VARCHAR(40) NOT NULL, address VARCHAR(500) NOT NULL, city VARCHAR(120) NOT NULL, postal_code VARCHAR(24) NOT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_orders_user (user_id, created_at), INDEX idx_orders_created (created_at), CONSTRAINT fk_orders_user FOREIGN KEY (user_id) REFERENCES app_users(id)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS order_items (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, order_id BIGINT UNSIGNED NOT NULL, product_id BIGINT UNSIGNED NOT NULL, product_name VARCHAR(160) NOT NULL, quantity SMALLINT UNSIGNED NOT NULL, unit_price DECIMAL(10,2) NOT NULL, INDEX idx_order_items_order (order_id), CONSTRAINT fk_order_items_order FOREIGN KEY (order_id) REFERENCES orders(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS product_categories (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, name VARCHAR(120) NOT NULL, slug VARCHAR(150) NOT NULL UNIQUE, description VARCHAR(1000) NOT NULL DEFAULT '', active TINYINT(1) NOT NULL DEFAULT 1, sort_order INT NOT NULL DEFAULT 0, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS product_variants (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, product_id BIGINT UNSIGNED NOT NULL, sku VARCHAR(64) NULL UNIQUE, name VARCHAR(160) NOT NULL, attributes_json TEXT NOT NULL, price DECIMAL(10,2) NULL, stock INT NULL, active TINYINT(1) NOT NULL DEFAULT 1, INDEX idx_variant_product (product_id,active), CONSTRAINT fk_variant_product FOREIGN KEY (product_id) REFERENCES products(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS product_images (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, product_id BIGINT UNSIGNED NOT NULL, image_url VARCHAR(1000) NOT NULL, alt_text VARCHAR(180) NOT NULL DEFAULT '', sort_order INT NOT NULL DEFAULT 0, INDEX idx_product_images (product_id,sort_order), CONSTRAINT fk_product_image_product FOREIGN KEY (product_id) REFERENCES products(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS media_assets (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, file_name VARCHAR(255) NOT NULL, mime_type VARCHAR(120) NOT NULL, file_size INT UNSIGNED NOT NULL, is_private TINYINT(1) NOT NULL DEFAULT 0, data MEDIUMBLOB NOT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_media_private (is_private,created_at)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS coupons (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, code VARCHAR(80) NOT NULL UNIQUE, discount_type ENUM('percent','fixed_cart','fixed_product') NOT NULL DEFAULT 'percent', amount DECIMAL(10,2) NOT NULL, minimum_amount DECIMAL(10,2) NOT NULL DEFAULT 0, usage_limit INT NULL, used_count INT NOT NULL DEFAULT 0, expires_at DATETIME NULL, active TINYINT(1) NOT NULL DEFAULT 1, applies_to ENUM('products','bookings','both') NOT NULL DEFAULT 'products', product_ids_json TEXT NULL, service_ids_json TEXT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS coupon_usage (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, coupon_id BIGINT UNSIGNED NOT NULL, user_id BIGINT UNSIGNED NOT NULL, order_id BIGINT UNSIGNED NULL, booking_id BIGINT UNSIGNED NULL, used_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, UNIQUE KEY uq_coupon_order (coupon_id,order_id), UNIQUE KEY uq_coupon_booking (coupon_id,booking_id), INDEX idx_coupon_user (coupon_id,user_id), CONSTRAINT fk_coupon_usage_coupon FOREIGN KEY (coupon_id) REFERENCES coupons(id), CONSTRAINT fk_coupon_usage_user FOREIGN KEY (user_id) REFERENCES app_users(id), CONSTRAINT fk_coupon_usage_order FOREIGN KEY (order_id) REFERENCES orders(id), CONSTRAINT fk_coupon_usage_booking FOREIGN KEY (booking_id) REFERENCES bookings(id)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS customer_addresses (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, user_id BIGINT UNSIGNED NOT NULL, label VARCHAR(60) NOT NULL DEFAULT 'Home', full_name VARCHAR(160) NOT NULL, phone VARCHAR(40) NOT NULL, address VARCHAR(500) NOT NULL, city VARCHAR(120) NOT NULL, region VARCHAR(120) NOT NULL DEFAULT '', postal_code VARCHAR(24) NOT NULL, country VARCHAR(80) NOT NULL DEFAULT 'India', is_default TINYINT(1) NOT NULL DEFAULT 0, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_address_user (user_id), CONSTRAINT fk_address_user FOREIGN KEY (user_id) REFERENCES app_users(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS wishlists (user_id BIGINT UNSIGNED NOT NULL, product_id BIGINT UNSIGNED NOT NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, PRIMARY KEY (user_id,product_id), CONSTRAINT fk_wishlist_user FOREIGN KEY (user_id) REFERENCES app_users(id) ON DELETE CASCADE, CONSTRAINT fk_wishlist_product FOREIGN KEY (product_id) REFERENCES products(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS product_reviews (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, product_id BIGINT UNSIGNED NOT NULL, user_id BIGINT UNSIGNED NOT NULL, rating TINYINT UNSIGNED NOT NULL, title VARCHAR(160) NOT NULL DEFAULT '', body VARCHAR(2000) NOT NULL DEFAULT '', status ENUM('pending','approved','rejected') NOT NULL DEFAULT 'pending', created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, UNIQUE KEY uq_review_user_product (product_id,user_id), INDEX idx_review_product (product_id,status), CONSTRAINT fk_review_product FOREIGN KEY (product_id) REFERENCES products(id) ON DELETE CASCADE, CONSTRAINT fk_review_user FOREIGN KEY (user_id) REFERENCES app_users(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS store_settings (setting_key VARCHAR(80) NOT NULL PRIMARY KEY, setting_value TEXT NOT NULL, updated_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP ON UPDATE CURRENT_TIMESTAMP) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS stock_logs (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, product_id BIGINT UNSIGNED NOT NULL, delta INT NOT NULL, reason VARCHAR(160) NOT NULL, user_id BIGINT UNSIGNED NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_stock_product (product_id,created_at), CONSTRAINT fk_stock_product FOREIGN KEY (product_id) REFERENCES products(id), CONSTRAINT fk_stock_user FOREIGN KEY (user_id) REFERENCES app_users(id) ON DELETE SET NULL) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS mcp_api_keys (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, name VARCHAR(100) NOT NULL, token_hash CHAR(64) NOT NULL UNIQUE, active TINYINT(1) NOT NULL DEFAULT 1, last_used_at DATETIME NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, INDEX idx_mcp_keys_active (active,created_at)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS webhook_endpoints (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, name VARCHAR(100) NOT NULL, endpoint_url VARCHAR(2048) NOT NULL, events_json TEXT NOT NULL, secret_enc TEXT NOT NULL, active TINYINT(1) NOT NULL DEFAULT 1, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, updated_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP ON UPDATE CURRENT_TIMESTAMP, INDEX idx_webhook_endpoints_active (active,created_at)) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
  "CREATE TABLE IF NOT EXISTS webhook_deliveries (id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY, endpoint_id BIGINT UNSIGNED NOT NULL, event_type VARCHAR(80) NOT NULL, payload_json MEDIUMTEXT NOT NULL, status ENUM('pending','delivering','delivered','failed') NOT NULL DEFAULT 'pending', attempts TINYINT UNSIGNED NOT NULL DEFAULT 0, response_status SMALLINT UNSIGNED NULL, next_attempt_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, delivered_at DATETIME NULL, created_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP, updated_at DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP ON UPDATE CURRENT_TIMESTAMP, INDEX idx_webhook_due (status,next_attempt_at), INDEX idx_webhook_endpoint_history (endpoint_id,created_at), CONSTRAINT fk_webhook_delivery_endpoint FOREIGN KEY (endpoint_id) REFERENCES webhook_endpoints(id) ON DELETE CASCADE) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4",
];

async function initializeDatabase() {
  if (!dbPool) return;
  try {
    for (const sql of schema) await dbPool.query(sql);
    for (const [table,column,definition] of [
      ["app_users","phone","VARCHAR(40) NOT NULL DEFAULT ''"],
      ["app_users","address","VARCHAR(500) NOT NULL DEFAULT ''"],
      ["app_users","city","VARCHAR(120) NOT NULL DEFAULT ''"],
      ["app_users","postal_code","VARCHAR(24) NOT NULL DEFAULT ''"],
      ["app_users","is_deleted","TINYINT(1) NOT NULL DEFAULT 0"],
      ["services","category_id","BIGINT UNSIGNED NULL"],
      ["services","resource_ids","TEXT NULL"],
      ["bookings","resource_id","BIGINT UNSIGNED NULL"],
      ["bookings","customer_full_name","VARCHAR(160) NOT NULL DEFAULT ''"],
      ["bookings","customer_phone","VARCHAR(40) NOT NULL DEFAULT ''"],
      ["bookings","customer_address","VARCHAR(500) NOT NULL DEFAULT ''"],
      ["bookings","customer_city","VARCHAR(120) NOT NULL DEFAULT ''"],
      ["bookings","customer_postal_code","VARCHAR(24) NOT NULL DEFAULT ''"],
      ["services","booking_mode","ENUM('hourly','daily') NOT NULL DEFAULT 'hourly'"],
      ["services","buffer_minutes","SMALLINT UNSIGNED NOT NULL DEFAULT 0"],
      ["services","available_weekdays","VARCHAR(40) NOT NULL DEFAULT '0,1,2,3,4,5,6'"],
      ["services","start_time","TIME NULL"],
      ["services","end_time","TIME NULL"],
      ["services","min_notice_hours","SMALLINT UNSIGNED NOT NULL DEFAULT 0"],
      ["services","max_advance_days","SMALLINT UNSIGNED NOT NULL DEFAULT 365"],
      ["bookings","booking_dates_json","TEXT NULL"],
      ["bookings","booking_extras_json","TEXT NULL"],
      ["service_extras","sale_price","DECIMAL(10,2) NULL"],
      ["service_extras","max_quantity","SMALLINT UNSIGNED NOT NULL DEFAULT 1"],
      ["service_extras","image_url","VARCHAR(1000) NULL"],
      ["service_extras","images_json","TEXT NULL"],
      ["booking_resources","image_url","VARCHAR(1000) NULL"],
      ["booking_resources","calendar_email","VARCHAR(254) NOT NULL DEFAULT ''"],
      ["booking_resources","google_refresh_token_enc","TEXT NULL"],
      ["booking_resources","google_calendar_id","VARCHAR(255) NOT NULL DEFAULT 'primary'"],
      ["bookings","total_price","DECIMAL(10,2) NOT NULL DEFAULT 0"],
      ["bookings","payment_method","VARCHAR(32) NOT NULL DEFAULT 'manual'"],
      ["bookings","payment_status","VARCHAR(24) NOT NULL DEFAULT 'pending'"],
      ["bookings","coupon_code","VARCHAR(80) NULL"],
      ["bookings","discount_total","DECIMAL(10,2) NOT NULL DEFAULT 0"],
      ["coupons","applies_to","ENUM('products','bookings','both') NOT NULL DEFAULT 'products'"],
      ["coupons","product_ids_json","TEXT NULL"],
      ["coupons","service_ids_json","TEXT NULL"],
      ["products","sku","VARCHAR(64) NULL"],
      ["products","sale_price","DECIMAL(10,2) NULL"],
      ["products","category_id","BIGINT UNSIGNED NULL"],
      ["products","featured","TINYINT(1) NOT NULL DEFAULT 0"],
      ["products","is_virtual","TINYINT(1) NOT NULL DEFAULT 0"],
      ["products","weight_grams","INT UNSIGNED NULL"],
      ["products","product_type","ENUM('simple','variable','digital') NOT NULL DEFAULT 'simple'"],
      ["products","short_description","VARCHAR(500) NOT NULL DEFAULT ''"],
      ["products","download_media_id","BIGINT UNSIGNED NULL"],
      ["orders","subtotal","DECIMAL(10,2) NOT NULL DEFAULT 0"],
      ["orders","discount_total","DECIMAL(10,2) NOT NULL DEFAULT 0"],
      ["orders","shipping_total","DECIMAL(10,2) NOT NULL DEFAULT 0"],
      ["orders","tax_total","DECIMAL(10,2) NOT NULL DEFAULT 0"],
      ["orders","payment_method","VARCHAR(32) NOT NULL DEFAULT 'manual'"],
      ["orders","payment_status","VARCHAR(24) NOT NULL DEFAULT 'pending'"],
      ["orders","fulfillment_status","VARCHAR(24) NOT NULL DEFAULT 'unfulfilled'"],
      ["orders","shipping_method","VARCHAR(80) NOT NULL DEFAULT 'manual'"],
      ["orders","coupon_code","VARCHAR(80) NULL"],
      ["orders","tracking_number","VARCHAR(160) NULL"],
      ["orders","customer_note","VARCHAR(1000) NOT NULL DEFAULT ''"],
      ["orders","provider_order_id","VARCHAR(100) NULL"],
      ["orders","provider_payment_id","VARCHAR(100) NULL"],
      ["orders","updated_at","DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP ON UPDATE CURRENT_TIMESTAMP"],
      ["order_items","variant_id","BIGINT UNSIGNED NULL"],
      ["order_items","sku","VARCHAR(64) NULL"],
      ["order_items","image_url","VARCHAR(1000) NULL"],
      ["product_variants","sale_price","DECIMAL(10,2) NULL"],
      ["product_variants","image_url","VARCHAR(1000) NULL"],
      ["order_items","line_total","DECIMAL(10,2) NOT NULL DEFAULT 0"]
    ]) {
      const [columns] = await dbPool.execute("SELECT COUNT(*) AS found FROM INFORMATION_SCHEMA.COLUMNS WHERE TABLE_SCHEMA=DATABASE() AND TABLE_NAME=? AND COLUMN_NAME=?", [table,column]);
      if (Number(columns[0].found) === 0) await dbPool.query("ALTER TABLE `" + table + "` ADD COLUMN `" + column + "` " + definition);
    }
    const [[couponUsageOrderColumn]] = await dbPool.query("SELECT IS_NULLABLE AS nullable FROM INFORMATION_SCHEMA.COLUMNS WHERE TABLE_SCHEMA=DATABASE() AND TABLE_NAME='coupon_usage' AND COLUMN_NAME='order_id'");
    if (couponUsageOrderColumn && couponUsageOrderColumn.nullable !== "YES") await dbPool.query("ALTER TABLE coupon_usage MODIFY COLUMN order_id BIGINT UNSIGNED NULL");
    const [[couponUsageBookingColumn]] = await dbPool.query("SELECT COUNT(*) AS found FROM INFORMATION_SCHEMA.COLUMNS WHERE TABLE_SCHEMA=DATABASE() AND TABLE_NAME='coupon_usage' AND COLUMN_NAME='booking_id'");
    if (Number(couponUsageBookingColumn.found) === 0) await dbPool.query("ALTER TABLE coupon_usage ADD COLUMN booking_id BIGINT UNSIGNED NULL");
    const [[couponUsageBookingIndex]] = await dbPool.query("SELECT COUNT(*) AS found FROM INFORMATION_SCHEMA.STATISTICS WHERE TABLE_SCHEMA=DATABASE() AND TABLE_NAME='coupon_usage' AND INDEX_NAME='uq_coupon_booking'");
    if (Number(couponUsageBookingIndex.found) === 0) await dbPool.query("ALTER TABLE coupon_usage ADD UNIQUE KEY uq_coupon_booking (coupon_id,booking_id)");
    await dbPool.query("INSERT IGNORE INTO store_settings (setting_key,setting_value) VALUES ('currency','INR'),('currency_symbol','₹'),('tax_enabled','0'),('tax_rate','0'),('tax_label','GST'),('shipping_flat_rate','0'),('shipping_free_threshold','0'),('shipping_pickup_enabled','1'),('shipping_local_delivery_enabled','0'),('shipping_local_delivery_rate','0'),('coupon_enabled','1'),('store_name','LuMekH™'),('low_stock_threshold','5')");
    const [ownerRows] = await dbPool.execute("SELECT id FROM app_users WHERE LOWER(email)=? LIMIT 1",[adminEmail]);
    if (ownerRows.length) {
      await dbPool.execute("UPDATE app_users SET role='admin',email_verified=1 WHERE id=?",[ownerRows[0].id]);
    } else {
      const bootstrapPassword = randomBytes(48).toString("base64url");
      const bootstrapHash = await hashPassword(bootstrapPassword);
      await dbPool.execute("INSERT INTO app_users (name,email,password_hash,role,email_verified) VALUES (?,?,?,'admin',1)",["LuMekH Admin",adminEmail,bootstrapHash]);
    }
    dbReady = true;
    startWebhookWorker();
    console.log("LuMekH database is ready.");
  } catch (error) {
    dbReady = false;
    console.error("Database initialization failed:", error.message);
    setTimeout(initializeDatabase, 15000).unref();
  }
}

function hashToken(token) { return createHash("sha256").update(token).digest("hex"); }
function safeEqual(a, b) {
  if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) return false;
  return timingSafeEqual(Buffer.from(a), Buffer.from(b));
}
async function hashPassword(password) {
  const salt = randomBytes(16);
  const derived = await scryptAsync(password, salt, 64);
  return "scrypt$" + salt.toString("hex") + "$" + Buffer.from(derived).toString("hex");
}
async function verifyPassword(password, stored) {
  const parts = String(stored || "").split("$");
  if (parts.length !== 3 || parts[0] !== "scrypt") return false;
  const salt = Buffer.from(parts[1], "hex");
  const expected = Buffer.from(parts[2], "hex");
  if (!salt.length || expected.length !== 64) return false;
  const actual = Buffer.from(await scryptAsync(password, salt, 64));
  return timingSafeEqual(actual, expected);
}
function sendJson(res, status, payload, headers) {
  res.writeHead(status, Object.assign({ "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff" }, headers || {}));
  res.end(JSON.stringify(payload));
}
function sendError(res, status, message) { sendJson(res, status, { error: message }); }
function parseCookies(header) {
  const result = {};
  for (const item of String(header || "").split(";")) {
    const index = item.indexOf("=");
    if (index < 0) continue;
    try { result[item.slice(0, index).trim()] = decodeURIComponent(item.slice(index + 1).trim()); } catch (_) {}
  }
  return result;
}
function originIsSame(req) {
  const origin = req.headers.origin;
  if (!origin) return true;
  try { const parsed = new URL(origin); return parsed.protocol === "https:" && parsed.origin === publicOrigin; } catch (_) { return false; }
}
async function readJson(req) {
  const chunks = [];
  let size = 0;
  for await (const chunk of req) {
    size += chunk.length;
    if (size > 100000) throw Object.assign(new Error("Request is too large."), { status: 413 });
    chunks.push(chunk);
  }
  const raw = Buffer.concat(chunks).toString("utf8");
  if (!raw) return {};
  try { return JSON.parse(raw); } catch (_) { throw Object.assign(new Error("Please submit valid form data."), { status: 400 }); }
}
async function readRaw(req, limit) {
  const chunks = [];
  let size = 0;
  for await (const chunk of req) {
    size += chunk.length;
    if (size > limit) throw Object.assign(new Error("That file is too large."), { status: 413 });
    chunks.push(chunk);
  }
  return Buffer.concat(chunks);
}
function cleanText(value, max) { return String(value || "").trim().slice(0, max); }
function validEmail(value) { return /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(value) && value.length <= 254; }
function validPhone(value) { const phone=String(value||"").trim(); const digits=phone.replace(/\D/g,""); return /^\+?[0-9().\s-]{10,24}$/.test(phone) && digits.length>=10 && digits.length<=15; }
function mailTransport() {
  if (!process.env.SMTP_PASS) return null;
  return nodemailer.createTransport({
    host: process.env.SMTP_HOST || "smtp.hostinger.com",
    port: Number(process.env.SMTP_PORT || 465),
    secure: String(process.env.SMTP_SECURE || "true") !== "false",
    auth: { user: mailUser, pass: process.env.SMTP_PASS }
  });
}
async function sendMail(to, subject, html) {
  const transport = mailTransport();
  if (!transport) return false;
  await transport.sendMail({ from: process.env.MAIL_FROM || "LuMekH™ <noreply@lumekh.com>", to, subject, html });
  return true;
}
async function sendAdminActivityEmail(subject, html) {
  if (!adminEmail || !process.env.SMTP_PASS) return false;
  try {
    return await sendMail(adminEmail, subject, html);
  } catch (error) {
    // Admin notifications must never undo a customer-facing action that has
    // already been committed to the database.
    console.error("Admin activity email failed:", error.message);
    return false;
  }
}
async function sendCustomerNotificationEmail(to, subject, html) {
  const recipient = String(to || "").trim().toLowerCase();
  if (!validEmail(recipient) || !process.env.SMTP_PASS) return false;
  try {
    return await sendMail(recipient, subject, html);
  } catch (error) {
    console.error("Customer notification email failed:", error.message);
    return false;
  }
}
function escapeHtml(value) {
  return String(value || "").replace(/[&<>"']/g, char => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[char]));
}
async function sendCustomerWelcomeEmail(user, origin) {
  const name = escapeHtml(user.name || "there");
  const accountUrl = origin + "/My-Account";
  const storeUrl = origin + "/Store";
  const html = "<div style='margin:0;padding:36px 14px;background:#fff8ef;font-family:Arial,Helvetica,sans-serif;color:#22212a'><table role='presentation' cellpadding='0' cellspacing='0' style='width:100%;max-width:600px;margin:0 auto;background:#fff;border:1px solid #f0dfcf;border-radius:22px;overflow:hidden'><tr><td style='padding:24px 30px;background:#111114;color:#fff'><img src='" + origin + "/assets/lumekh-logo.png' width='48' height='48' alt='LuMekH logo' style='display:inline-block;vertical-align:middle;margin-right:12px;border:0'><span style='display:inline-block;vertical-align:middle;font-size:22px;font-weight:700'>LuMekH™<span style='display:block;margin-top:4px;color:#f4c7d6;font-size:10px;font-weight:600;letter-spacing:2px'>LOVE WE MAKE</span></span></td></tr><tr><td style='padding:36px 30px 30px'><p style='margin:0 0 10px;color:#e64f3d;font-size:11px;font-weight:700;letter-spacing:2px'>CUSTOMER ACCOUNT</p><h1 style='margin:0 0 14px;color:#19191d;font-size:28px;line-height:1.2'>Welcome to LuMekH, " + name + "!</h1><p style='margin:0;color:#66636d;font-size:16px;line-height:1.65'>Your email is confirmed and your customer account is ready. You can sign in to manage your details, orders and bookings.</p><table role='presentation' cellpadding='0' cellspacing='0' style='margin:26px 0'><tr><td style='border-radius:999px;background:#ed5039'><a href='" + accountUrl + "' style='display:inline-block;padding:15px 28px;border:1px solid #ed5039;border-radius:999px;color:#fff;text-decoration:none;font-size:15px;font-weight:700'>Visit my account</a></td><td style='padding-left:12px'><a href='" + storeUrl + "' style='color:#26232a;text-decoration:underline;font-size:15px;font-weight:700'>Explore the store</a></td></tr></table><p style='margin:0;color:#716d76;font-size:14px;line-height:1.6'>Thank you for joining LuMekH™. Love We Make.</p></td></tr><tr><td style='padding:17px 30px;background:#faf8f6;border-top:1px solid #f0ebe5;color:#89858d;font-size:12px'>© 2026 LuMekH™ · Love We Make</td></tr></table></div>";
  await sendMail(user.email, "Welcome to LuMekH", html);
}
function receiptEmailHtml(origin, {eyebrow,title,intro,reference,details=[],items=[],totals=[],note=""}) {
  const detailRows=details.filter(([,value])=>value!==undefined&&value!==null&&String(value).trim()).map(([label,value])=>"<tr><td style='padding:9px 0;color:#716d76;border-bottom:1px solid #f0ebe5'>"+escapeHtml(label)+"</td><td style='padding:9px 0;color:#22212a;font-weight:700;text-align:right;border-bottom:1px solid #f0ebe5'>"+escapeHtml(value)+"</td></tr>").join("");
  const itemRows=items.map(item=>"<tr><td style='padding:11px 8px 11px 0;border-bottom:1px solid #f0ebe5'><strong>"+escapeHtml(item.name)+"</strong>"+(item.description?"<br><small style='color:#716d76'>"+escapeHtml(item.description)+"</small>":"")+"</td><td style='padding:11px 8px;text-align:center;border-bottom:1px solid #f0ebe5'>"+escapeHtml(item.quantity||1)+"</td><td style='padding:11px 0 11px 8px;text-align:right;font-weight:700;border-bottom:1px solid #f0ebe5'>"+escapeHtml(item.amount)+"</td></tr>").join("");
  const totalRows=totals.map((item,index)=>"<tr><td style='padding:8px 0;color:"+(index===totals.length-1?"#22212a":"#716d76")+";font-weight:"+(index===totals.length-1?"700":"400")+"'>"+escapeHtml(item[0])+"</td><td style='padding:8px 0;text-align:right;color:#22212a;font-weight:"+(index===totals.length-1?"700":"400")+"'>"+escapeHtml(item[1])+"</td></tr>").join("");
  return "<div style='margin:0;padding:32px 12px;background:#fff8ef;font-family:Arial,Helvetica,sans-serif;color:#22212a'><table role='presentation' cellpadding='0' cellspacing='0' style='width:100%;max-width:640px;margin:0 auto;background:#fff;border:1px solid #f0dfcf;border-radius:20px;overflow:hidden'><tr><td style='padding:22px 28px;background:#111114;color:#fff'><img src='"+origin+"/assets/lumekh-logo.png' width='44' height='44' alt='LuMekH logo' style='display:inline-block;vertical-align:middle;margin-right:10px;border:0'><span style='display:inline-block;vertical-align:middle;font-size:21px;font-weight:700'>LuMekH™<span style='display:block;margin-top:3px;color:#f4c7d6;font-size:10px;letter-spacing:2px'>LOVE WE MAKE</span></span></td></tr><tr><td style='padding:30px 28px'><p style='margin:0 0 8px;color:#e64f3d;font-size:11px;font-weight:700;letter-spacing:2px'>"+escapeHtml(eyebrow)+"</p><h1 style='margin:0 0 10px;color:#19191d;font-size:27px;line-height:1.2'>"+escapeHtml(title)+"</h1><p style='margin:0 0 18px;color:#66636d;font-size:15px;line-height:1.6'>"+escapeHtml(intro)+"</p><div style='margin:0 0 20px;padding:13px 16px;border-radius:12px;background:#fff8ef;color:#22212a;font-size:14px;font-weight:700'>"+escapeHtml(reference)+"</div>"+(detailRows?"<h2 style='margin:0 0 6px;font-size:17px'>Details</h2><table role='presentation' cellpadding='0' cellspacing='0' style='width:100%;margin-bottom:20px'>"+detailRows+"</table>":"")+(itemRows?"<h2 style='margin:0 0 6px;font-size:17px'>Summary</h2><table role='presentation' cellpadding='0' cellspacing='0' style='width:100%;border-collapse:collapse'><thead><tr><th align='left' style='padding:8px 8px 8px 0;color:#716d76;font-size:11px'>ITEM</th><th style='padding:8px;color:#716d76;font-size:11px'>QTY</th><th align='right' style='padding:8px 0 8px 8px;color:#716d76;font-size:11px'>AMOUNT</th></tr></thead><tbody>"+itemRows+"</tbody></table>":"")+"<table role='presentation' cellpadding='0' cellspacing='0' style='width:100%;margin-top:16px;border-top:1px solid #272323'>"+totalRows+"</table>"+(note?"<p style='margin:18px 0 0;padding:13px 15px;border-radius:12px;background:#f7f5f3;color:#66636d;font-size:13px;line-height:1.6'>"+escapeHtml(note)+"</p>":"")+"<p style='margin:22px 0 0;color:#716d76;font-size:13px;line-height:1.6'>You can view your requests in <a href='"+origin+"/My-Account' style='color:#6554be;font-weight:700'>My Account</a>. Thank you for choosing LuMekH™.</p></td></tr><tr><td style='padding:16px 28px;background:#faf8f6;border-top:1px solid #f0ebe5;color:#89858d;font-size:12px'>© 2026 LuMekH™ · Love We Make</td></tr></table></div>";
}
function receiptMoney(value) { return "₹"+Number(value||0).toFixed(2); }
function receiptDate(value) { const date=String(value||"").slice(0,10);if(!/^\d{4}-\d{2}-\d{2}$/.test(date))return date;return new Date(date+"T12:00:00Z").toLocaleDateString("en-IN",{weekday:"short",day:"numeric",month:"short",year:"numeric",timeZone:"UTC"}); }
function originFor(req) {
  return publicOrigin;
}
async function createSession(res, userId) {
  const token = randomBytes(32).toString("hex");
  const csrf = randomBytes(32).toString("hex");
  await dbPool.execute("INSERT INTO app_sessions (token_hash,user_id,csrf_token,expires_at) VALUES (?,?,?,DATE_ADD(UTC_TIMESTAMP(), INTERVAL 30 DAY))", [hashToken(token), userId, csrf]);
  res.setHeader("Set-Cookie", "sid=" + encodeURIComponent(token) + "; HttpOnly; Secure; SameSite=Lax; Path=/; Max-Age=2592000");
  return csrf;
}
async function getSession(req) {
  if (!dbReady) return null;
  const token = parseCookies(req.headers.cookie).sid;
  if (!token || token.length > 200) return null;
  const [rows] = await dbPool.execute("SELECT s.csrf_token,u.id,u.name,u.email,u.role,u.email_verified FROM app_sessions s JOIN app_users u ON u.id=s.user_id WHERE s.token_hash=? AND s.expires_at>UTC_TIMESTAMP() AND u.is_deleted=0 LIMIT 1", [hashToken(token)]);
  if (!rows.length) return null;
  return { csrfToken: rows[0].csrf_token, user: { id: rows[0].id, name: rows[0].name, email: rows[0].email, role: rows[0].role, emailVerified: Boolean(rows[0].email_verified) } };
}
async function requireSession(req, res, roles) {
  const session = await getSession(req);
  if (!session) { sendError(res, 401, "Please sign in to continue."); return null; }
  if (roles && !roles.includes(session.user.role)) { sendError(res, 403, "You do not have access to this page."); return null; }
  if (!safeEqual(String(req.headers["x-csrf-token"] || ""), session.csrfToken)) { sendError(res, 403, "Please refresh the page and try again."); return null; }
  return session;
}
async function publicSession(req, res) {
  const session = await getSession(req);
  sendJson(res, 200, { user: session ? session.user : null, csrfToken: session ? session.csrfToken : null, databaseReady: dbReady, emailReady: Boolean(process.env.SMTP_PASS) });
}
function attemptKey(req, email) { return (req.socket.remoteAddress || "unknown") + ":" + email; }
function makeLoginAttemptRoom(now = Date.now()) {
  for (const [key, entry] of loginAttempts) if (now - entry.started > 15 * 60 * 1000) loginAttempts.delete(key);
  while (loginAttempts.size >= MAX_LOGIN_ATTEMPT_KEYS) loginAttempts.delete(loginAttempts.keys().next().value);
}
function loginFailureCount(req, email) {
  const key=attemptKey(req,email),now=Date.now(),entry=loginAttempts.get(key);
  if(!entry||now-entry.started>15*60*1000){loginAttempts.delete(key);if(loginAttempts.size>=MAX_LOGIN_ATTEMPT_KEYS)makeLoginAttemptRoom(now);loginAttempts.set(key,{started:now,count:0});return 0}
  return entry.count;
}
function recordLoginFailure(req,email) {
  const key=attemptKey(req,email),now=Date.now(),entry=loginAttempts.get(key);
  if(!entry||now-entry.started>15*60*1000){loginAttempts.delete(key);if(loginAttempts.size>=MAX_LOGIN_ATTEMPT_KEYS)makeLoginAttemptRoom(now);loginAttempts.set(key,{started:now,count:1});return 1}
  entry.count+=1;return entry.count;
}
function clearAttempts(req, email) { loginAttempts.delete(attemptKey(req, email)); }
function allowLogin(req, email) {
  const failures = loginFailureCount(req, email);
  if (failures >= 8) return false;
  recordLoginFailure(req, email);
  return true;
}

async function readStoreSettings() {
  if (!dbReady) return {};
  const [rows] = await dbPool.query("SELECT setting_key,setting_value FROM store_settings");
  return Object.fromEntries(rows.map(row => [row.setting_key, row.setting_value]));
}
function couponDiscount(coupon, subtotal) {
  if (!coupon || subtotal < Number(coupon.minimum_amount || 0)) return 0;
  const raw = coupon.discount_type === "percent" ? subtotal * Number(coupon.amount) / 100 : Number(coupon.amount);
  return Math.max(0, Math.min(subtotal, Math.round(raw * 100) / 100));
}
function couponAllowsContext(coupon, context) {
  return coupon.applies_to === "both" || coupon.applies_to === context;
}
function couponIds(value) {
  try { const ids = typeof value === "string" ? JSON.parse(value || "[]") : value; return Array.isArray(ids) ? [...new Set(ids.map(Number).filter(id => Number.isInteger(id) && id > 0))] : []; }
  catch (_) { return []; }
}
function couponEligibleSubtotal(coupon, context, lines) {
  if (!couponAllowsContext(coupon, context)) return 0;
  const allowed = context === "products" ? couponIds(coupon.product_ids_json) : couponIds(coupon.service_ids_json);
  const eligible = (lines || []).filter(line => !allowed.length || allowed.includes(Number(context === "products" ? line.productId : line.serviceId)));
  return Math.round(eligible.reduce((sum, line) => sum + Math.max(0, Number(line.amount || 0)), 0) * 100) / 100;
}
function normalizeCouponInput(body) {
  const code = cleanText(body.code, 80).toUpperCase();
  const discountType = body.discountType === "fixed" || body.discount_type === "fixed_cart" ? "fixed_cart" : "percent";
  const amount = Number(body.amount), minimumAmount = Number(body.minimumAmount ?? body.minimum_amount ?? 0);
  const appliesTo = ["products", "bookings", "both"].includes(body.appliesTo || body.applies_to) ? (body.appliesTo || body.applies_to) : "products";
  const productIds = couponIds(body.productIds ?? body.product_ids_json), serviceIds = couponIds(body.serviceIds ?? body.service_ids_json);
  const usageValue = body.usageLimit ?? body.usage_limit;
  const usageLimit = usageValue === "" || usageValue === null || usageValue === undefined ? null : Number(usageValue);
  const expiryValue = cleanText(body.expiresAt ?? body.expires_at, 40);
  const expiresAt = expiryValue ? (expiryValue.length === 10 ? expiryValue + " 23:59:59" : expiryValue.replace("T", " ").slice(0, 19)) : null;
  const active = body.active === undefined ? true : Boolean(body.active);
  if (!/^[A-Z0-9_-]{3,80}$/.test(code)) throw Object.assign(Error("Use 3–80 letters, numbers, hyphens, or underscores for the code."), {status:400});
  if (!Number.isFinite(amount) || amount <= 0 || (discountType === "percent" && amount > 100)) throw Object.assign(Error("Enter a valid discount. Percentage discounts must be 100% or less."), {status:400});
  if (!Number.isFinite(minimumAmount) || minimumAmount < 0) throw Object.assign(Error("Minimum spend must be zero or more."), {status:400});
  if (usageLimit !== null && (!Number.isInteger(usageLimit) || usageLimit < 1)) throw Object.assign(Error("Usage limit must be a positive whole number or left blank."), {status:400});
  if (expiresAt && Number.isNaN(Date.parse(expiresAt))) throw Object.assign(Error("Choose a valid expiry date."), {status:400});
  if (appliesTo === "products" && serviceIds.length) throw Object.assign(Error("This coupon is for products only."), {status:400});
  if (appliesTo === "bookings" && productIds.length) throw Object.assign(Error("This coupon is for bookings only."), {status:400});
  return {code,discountType,amount,minimumAmount,usageLimit,expiresAt,active,appliesTo,productIds,serviceIds};
}

function googleTokenKey(){return createHash("sha256").update(String(process.env.GOOGLE_TOKEN_ENCRYPTION_KEY||process.env.DB_PASSWORD||"")).digest()}
function encryptGoogleToken(value){const iv=randomBytes(12),cipher=createCipheriv("aes-256-gcm",googleTokenKey(),iv),data=Buffer.concat([cipher.update(String(value),"utf8"),cipher.final()]);return Buffer.concat([iv,cipher.getAuthTag(),data]).toString("base64")}
function decryptGoogleToken(value){const raw=Buffer.from(String(value||""),"base64"),iv=raw.subarray(0,12),tag=raw.subarray(12,28),cipher=createDecipheriv("aes-256-gcm",googleTokenKey(),iv);cipher.setAuthTag(tag);return Buffer.concat([cipher.update(raw.subarray(28)),cipher.final()]).toString("utf8")}
async function googleAccessToken(resource){if(!resource?.google_refresh_token_enc||!process.env.GOOGLE_CLIENT_ID||!process.env.GOOGLE_CLIENT_SECRET)return null;const refreshToken=decryptGoogleToken(resource.google_refresh_token_enc),body=new URLSearchParams({client_id:process.env.GOOGLE_CLIENT_ID,client_secret:process.env.GOOGLE_CLIENT_SECRET,refresh_token:refreshToken,grant_type:"refresh_token"}),response=await fetch("https://oauth2.googleapis.com/token",{method:"POST",headers:{"Content-Type":"application/x-www-form-urlencoded"},body}),data=await response.json();if(!response.ok||!data.access_token)throw Error(data.error_description||"Google Calendar authorization needs to be reconnected.");return data.access_token}
async function googleCalendars(resource){const token=await googleAccessToken(resource);if(!token)throw Error("Connect this company to Google Calendar first.");const calendars=[];let pageToken="";for(let page=0;page<10;page++){const params=new URLSearchParams({maxResults:"250",showDeleted:"false"});if(pageToken)params.set("pageToken",pageToken);const response=await fetch("https://www.googleapis.com/calendar/v3/users/me/calendarList?"+params,{headers:{Authorization:"Bearer "+token}}),data=await response.json();if(!response.ok)throw Error(data.error?.message||"Could not load Google calendars. Reconnect Google Calendar and try again.");for(const item of data.items||[])calendars.push({id:item.id,summary:item.summary||item.id,primary:Boolean(item.primary),accessRole:item.accessRole||"reader"});pageToken=data.nextPageToken||"";if(!pageToken)break}return calendars}
async function syncGoogleBooking(resourceId,bookingId,service,bookingDates,extras,customer){if(!resourceId)return false;try{const [[resource]]=await dbPool.execute("SELECT id,name,timezone,google_calendar_id,google_refresh_token_enc FROM booking_resources WHERE id=? AND resource_type='agent' AND active=1 LIMIT 1",[resourceId]);if(!resource?.google_refresh_token_enc)return false;const token=await googleAccessToken(resource);if(!token)return false;const dates=Array.isArray(bookingDates)?bookingDates:[];let synced=false;for(const slot of dates){const date=String(slot.date||""),daily=service.booking_mode==="daily";if(!date)continue;const duration=daily?Math.max(1,Math.ceil(Number(service.duration_minutes||1440)/1440)):0,endDate=daily?new Date(Date.parse(date+"T00:00:00Z")+duration*86400000).toISOString().slice(0,10):date,time=String(slot.time||"09:00"),startDateTime=date+"T"+time+":00",endDateTime=new Date(Date.parse(date+"T"+time+":00Z")+Number(service.duration_minutes||60)*60000).toISOString().replace(".000Z",""),event={summary:service.name+" · "+resource.name,description:"LuMekH booking #"+bookingId+"\nCustomer: "+customer.name+"\nPhone: "+customer.phone+"\nExtras: "+(extras||[]).map(x=>x.name+" × "+x.quantity).join(", "),start:daily?{date,timeZone:resource.timezone||"Asia/Kolkata"}:{dateTime:startDateTime,timeZone:resource.timezone||"Asia/Kolkata"},end:daily?{date:endDate,timeZone:resource.timezone||"Asia/Kolkata"}:{dateTime:endDateTime,timeZone:resource.timezone||"Asia/Kolkata"}};const response=await fetch("https://www.googleapis.com/calendar/v3/calendars/"+encodeURIComponent(resource.google_calendar_id||"primary")+"/events",{method:"POST",headers:{Authorization:"Bearer "+token,"Content-Type":"application/json"},body:JSON.stringify(event)}),data=await response.json();if(!response.ok||!data.id)continue;await dbPool.execute("INSERT IGNORE INTO google_calendar_events (booking_id,resource_id,google_event_id) VALUES (?,?,?)",[bookingId,resourceId,data.id]);synced=true}return synced}catch(error){console.error("Google Calendar booking sync failed:",error.message);return false}}
async function authenticateMcpKey(req) {
  const match=String(req.headers.authorization||"").match(/^Bearer\s+(lmh_[A-Za-z0-9_-]{43})$/);
  if(!match||!dbReady)return null;
  const token=match[1],tokenHash=hashApiKey(token);
  const [rows]=await dbPool.execute("SELECT id,token_hash FROM mcp_api_keys WHERE token_hash=? AND active=1 LIMIT 1",[tokenHash]);
  if(!rows.length||!verifyApiKey(token,rows[0].token_hash))return null;
  const now=Date.now(),entry=mcpRateLimits.get(tokenHash);
  if(!entry||now-entry.started>=60000){if(mcpRateLimits.size>=2000)mcpRateLimits.delete(mcpRateLimits.keys().next().value);mcpRateLimits.set(tokenHash,{started:now,count:1})}
  else if(++entry.count>120)return {rateLimited:true};
  await dbPool.execute("UPDATE mcp_api_keys SET last_used_at=UTC_TIMESTAMP() WHERE id=?",[rows[0].id]);
  return {id:rows[0].id};
}
function registerMcpCatalogTools(server) {
  server.registerTool("list_products",{title:"List LuMekH products",description:"Search the public product catalog. Returns active products and starting prices only.",inputSchema:{query:z.string().trim().max(100).optional(),limit:z.number().int().min(1).max(48).optional()}},async({query="",limit=20})=>{
    if(!dbReady)return {isError:true,content:[{type:"text",text:"The public catalog is temporarily unavailable."}]};
    const q=cleanText(query,100),like="%"+q+"%";
    const [rows]=await dbPool.execute("SELECT p.id,p.name,p.short_description,p.description,COALESCE((SELECT MIN(COALESCE(v.sale_price,v.price,p.sale_price,p.price)) FROM product_variants v WHERE v.product_id=p.id AND v.active=1 AND (v.stock IS NULL OR v.stock>0)),COALESCE(p.sale_price,p.price)) AS starting_price,p.product_type,c.name AS category_name FROM products p LEFT JOIN product_categories c ON c.id=p.category_id WHERE p.active=1 AND (?='' OR p.name LIKE ? OR p.description LIKE ? OR c.name LIKE ?) ORDER BY p.featured DESC,p.created_at DESC LIMIT ?",[q,like,like,like,Math.max(1,Math.min(48,Number(limit)||20))]);
    return {content:[{type:"text",text:JSON.stringify(rows)}]};
  });
  server.registerTool("get_product",{title:"Get LuMekH product",description:"Read one active public product with its active options and prices.",inputSchema:{productId:z.number().int().positive()}},async({productId})=>{
    if(!dbReady)return {isError:true,content:[{type:"text",text:"The public catalog is temporarily unavailable."}]};
    const [[product]]=await dbPool.execute("SELECT p.id,p.name,p.description,p.short_description,p.price,p.sale_price,COALESCE(p.sale_price,p.price) AS current_price,p.product_type,p.image_url,c.name AS category_name FROM products p LEFT JOIN product_categories c ON c.id=p.category_id WHERE p.id=? AND p.active=1 LIMIT 1",[productId]);
    if(!product)return {isError:true,content:[{type:"text",text:"Product not found."}]};
    const [variants]=await dbPool.execute("SELECT id,name,attributes_json,price,sale_price,image_url FROM product_variants WHERE product_id=? AND active=1 ORDER BY id LIMIT 100",[productId]);
    return {content:[{type:"text",text:JSON.stringify({...product,variants})}]};
  });
  server.registerTool("list_services",{title:"List LuMekH services",description:"Read public bookable services, schedules and published prices. Does not return customer or booking records.",inputSchema:{query:z.string().trim().max(100).optional()}},async({query=""})=>{
    if(!dbReady)return {isError:true,content:[{type:"text",text:"Public services are temporarily unavailable."}]};
    const q=cleanText(query,100),like="%"+q+"%";
    const [rows]=await dbPool.execute("SELECT s.id,s.name,s.description,s.duration_minutes,s.price,s.booking_mode,s.available_weekdays,s.start_time,s.end_time,c.name AS category_name FROM services s LEFT JOIN service_categories c ON c.id=s.category_id WHERE s.active=1 AND (?='' OR s.name LIKE ? OR s.description LIKE ? OR c.name LIKE ?) ORDER BY c.name,s.created_at DESC LIMIT 100",[q,like,like,like]);
    return {content:[{type:"text",text:JSON.stringify(rows)}]};
  });
}
async function handleMcpRequest(req,res) {
  if(req.method!=="POST"){res.writeHead(405,{Allow:"POST"});res.end("Method not allowed.");return;}
  if(!dbReady)return sendError(res,503,"MCP catalog is being prepared.");
  const auth=await authenticateMcpKey(req);
  if(!auth)return sendJson(res,401,{error:"A valid MCP bearer token is required."},{"WWW-Authenticate":"Bearer"});
  if(auth.rateLimited)return sendError(res,429,"MCP request limit reached. Try again shortly.");
  const mcp=new McpServer({name:"lumekh-store",version:"1.0.0"});
  registerMcpCatalogTools(mcp);
  const transport=new StreamableHTTPServerTransport({sessionIdGenerator:undefined,maxRequestBodySize:100000});
  try{await mcp.connect(transport);await transport.handleRequest(req,res)}
  catch(error){console.error("MCP request failed:",error.message);if(!res.headersSent)sendError(res,500,"MCP request could not be completed.");else if(!res.writableEnded)res.end()}
  finally{await transport.close().catch(()=>{});await mcp.close().catch(()=>{})}
}
async function verifyWebhookDestination(value) {
  const url=parseWebhookUrl(value),answers=await dns.lookup(url.hostname,{all:true,verbatim:true});
  if(!answers.length||answers.some(item=>!isPublicAddress(item.address)))throw new Error("Webhook host must resolve only to public IP addresses.");
  return {url,address:answers[0]};
}
async function postWebhook(destination,secret,eventType,deliveryId,payload) {
  const {url,address}=await verifyWebhookDestination(destination),body=JSON.stringify(payload),timestamp=String(Math.floor(Date.now()/1000)),signature=signWebhook(secret,timestamp,body);
  return await new Promise((resolve,reject)=>{
    const request=https.request({protocol:"https:",hostname:url.hostname,port:url.port||443,method:"POST",path:url.pathname+url.search,agent:false,servername:url.hostname,lookup:(_host,options,callback)=>{const resolved={address:address.address,family:address.family};if(options&&options.all)return callback(null,[resolved]);callback(null,resolved.address,resolved.family)},headers:{"Content-Type":"application/json","Content-Length":Buffer.byteLength(body),"User-Agent":"LuMekH-Webhooks/1.0","X-LuMekH-Event":eventType,"X-LuMekH-Delivery":deliveryId,"X-LuMekH-Timestamp":timestamp,"X-LuMekH-Signature":"t="+timestamp+",v1="+signature}});
    const timeout=setTimeout(()=>request.destroy(new Error("Webhook request timed out.")),8000);
    request.on("response",response=>{response.resume();response.on("end",()=>{clearTimeout(timeout);resolve(Number(response.statusCode)||0)})});
    request.on("error",error=>{clearTimeout(timeout);reject(error)});request.end(body);
  });
}
function webhookMoney(value,currency="INR") {
  const amount=Number(value||0);
  return currency==="INR"?"₹"+amount.toFixed(2):currency+" "+amount.toFixed(2);
}
function webhookCustomerLines(customer={}) {
  return [
    "Customer: "+(customer.fullName||"—"),
    "Email: "+(customer.email||"—"),
    "Phone: "+(customer.phone||"—"),
    "Address: "+[customer.address,customer.city,customer.postalCode].filter(Boolean).join(", ")
  ];
}
function formatOrderWebhookSummary(order) {
  const lines=["ORDER #"+order.orderId,"Status: "+order.status,"Created: "+order.createdAt,...(order.updatedAt?["Updated: "+order.updatedAt]:[]),...(order.changes||[]).map(change=>"Changed "+change.field+": "+(change.from??"—")+" → "+(change.to??"—")),...webhookCustomerLines(order.customer),"Items:"];
  for(const item of order.items||[])lines.push("- "+item.name+(item.sku?" · SKU "+item.sku:"")+" × "+item.quantity+" · "+webhookMoney(item.unitPrice,order.currency)+" each · line "+webhookMoney(item.lineTotal,order.currency));
  lines.push("Subtotal: "+webhookMoney(order.subtotal,order.currency),"Shipping: "+webhookMoney(order.shippingTotal,order.currency),"Tax: "+webhookMoney(order.taxTotal,order.currency),"TOTAL: "+webhookMoney(order.total,order.currency));
  return lines.join("\n");
}
function formatBookingWebhookSummary(booking) {
  const lines=["BOOKING #"+booking.bookingId,"Status: "+booking.status,"Created: "+booking.createdAt,...(booking.updatedAt?["Updated: "+booking.updatedAt]:[]),...(booking.changes||[]).map(change=>"Changed "+change.field+": "+(change.from??"—")+" → "+(change.to??"—")),...webhookCustomerLines(booking.customer),"Service: "+(booking.service?.name||"—"),"Booking mode: "+(booking.service?.bookingMode||"—"),"Provider: "+(booking.provider?.name||"—"),"Date and time slot(s):"];
  for(const slot of booking.bookingDates||[]){
    if(booking.service?.bookingMode==="daily")lines.push("- "+slot.date+(slot.lastDate&&slot.lastDate!==slot.date?" to "+slot.lastDate:"")+" · all day ("+slot.durationDays+" day(s))");
    else lines.push("- "+slot.date+" · "+slot.time+"–"+slot.endTime+" · "+slot.durationMinutes+" min · UTC "+slot.startsAt+" to "+slot.endsAt);
  }
  lines.push("Service unit price: "+webhookMoney(booking.service?.unitPrice,booking.currency),"Extras:");
  if(booking.extras?.length){for(const extra of booking.extras)lines.push("- "+extra.name+" × "+extra.quantity+" · "+webhookMoney(extra.unitPrice,booking.currency)+" each"+(extra.pricePerDay?" per day":"")+" · line "+webhookMoney(extra.lineTotal,booking.currency))}
  else lines.push("- None");
  lines.push("Service subtotal: "+webhookMoney(booking.serviceSubtotal,booking.currency),"Extras subtotal: "+webhookMoney(booking.extrasSubtotal,booking.currency),"Subtotal: "+webhookMoney(booking.subtotal,booking.currency),"TOTAL: "+webhookMoney(booking.total,booking.currency),"Notes: "+(booking.notes||"None"));
  return lines.join("\n");
}
function isWebhookEventSubscribed(events,eventType) {
  if(Array.isArray(events)&&events.includes(eventType))return true;
  const base=eventType==="order.updated"?"order.created":eventType==="booking.updated"?"booking.created":eventType==="customer.updated"?"customer.registered":null;
  return Boolean(base&&Array.isArray(events)&&events.includes(base));
}
async function buildWebhookTestData(eventType,recordId) {
  const id=Number(recordId);
  if(!Number.isSafeInteger(id)||id<1)throw Object.assign(new Error("Choose a valid existing record."),{statusCode:400});
  if(eventType==="order.created"||eventType==="order.updated"){
    const [[row]]=await dbPool.execute("SELECT o.id,o.total,o.status,o.payment_method,o.payment_status,o.full_name,o.phone,o.address,o.city,o.postal_code,o.created_at,u.name AS account_name,u.email AS customer_email FROM orders o JOIN app_users u ON u.id=o.user_id WHERE o.id=? LIMIT 1",[id]);
    if(!row)throw Object.assign(new Error("That order was not found."),{statusCode:404});
    const [items]=await dbPool.execute("SELECT oi.product_id,oi.product_name,oi.quantity,oi.unit_price,(oi.quantity*oi.unit_price) AS line_total,p.product_type FROM order_items oi LEFT JOIN products p ON p.id=oi.product_id WHERE oi.order_id=? ORDER BY oi.id",[id]);
    const total=Number(row.total||0),data={orderId:Number(row.id),status:row.status,createdAt:new Date(row.created_at).toISOString(),currency:"INR",customer:{fullName:row.full_name||row.account_name,email:row.customer_email,phone:row.phone||"",address:row.address||"",city:row.city||"",postalCode:row.postal_code||""},items:items.map(item=>({productId:Number(item.product_id),variantId:null,name:item.product_name,sku:null,imageUrl:null,productType:item.product_type||"physical",quantity:Number(item.quantity),unitPrice:Number(Number(item.unit_price||0).toFixed(2)),lineTotal:Number(Number(item.line_total||0).toFixed(2))})),subtotal:total,shippingTotal:0,taxTotal:0,total};
    if(eventType==="order.updated")data.updatedAt=new Date().toISOString();data.summary=formatOrderWebhookSummary(data);data.test=true;return data;
  }
  if(eventType==="booking.created"||eventType==="booking.updated"){
    const [[row]]=await dbPool.execute("SELECT b.id,b.starts_at,b.booking_dates_json,b.booking_extras_json,b.total_price,b.status,b.payment_method,b.payment_status,b.notes,b.created_at,b.customer_full_name,b.customer_phone,b.customer_address,b.customer_city,b.customer_postal_code,u.name AS account_name,u.email AS customer_email,u.phone AS account_phone,u.address AS account_address,u.city AS account_city,u.postal_code AS account_postal_code,s.id AS service_id,s.name AS service_name,s.duration_minutes,s.buffer_minutes,s.booking_mode,s.price,r.id AS resource_id,r.name AS resource_name FROM bookings b JOIN app_users u ON u.id=b.user_id JOIN services s ON s.id=b.service_id LEFT JOIN booking_resources r ON r.id=b.resource_id WHERE b.id=? LIMIT 1",[id]);
    if(!row)throw Object.assign(new Error("That booking was not found."),{statusCode:404});
    let dateRows=[],extraRows=[];try{dateRows=JSON.parse(row.booking_dates_json||"[]")}catch(_){}try{extraRows=JSON.parse(row.booking_extras_json||"[]")}catch(_){}
    const durationMinutes=Number(row.duration_minutes||0),daily=row.booking_mode==="daily",durationDays=dateRows.length?Math.max(1,...dateRows.map(slot=>{if(!slot.date||!slot.endDate)return 1;return Math.ceil((Date.parse(slot.endDate+"T00:00:00Z")-Date.parse(slot.date+"T00:00:00Z"))/86400000)})):1;
    const bookingDates=(Array.isArray(dateRows)?dateRows:[]).map(slot=>{const date=slot.date||new Date(row.starts_at).toISOString().slice(0,10),startsAt=slot.startsAt||new Date(row.starts_at).toISOString(),lastDate=daily&&slot.endDate?new Date(Date.parse(slot.endDate+"T00:00:00Z")-86400000).toISOString().slice(0,10):date;let endTime=null,endsAt=null;if(!daily&&slot.time){const [hour,minute]=String(slot.time).split(":").map(Number),endMinutes=hour*60+minute+durationMinutes;endTime=String(Math.floor(endMinutes/60)%24).padStart(2,"0")+":"+String(endMinutes%60).padStart(2,"0");endsAt=new Date(Date.parse(startsAt)+durationMinutes*60000).toISOString()}return {date,endDate:slot.endDate||null,lastDate,time:slot.time||null,endTime,startsAt,endsAt,durationMinutes:daily?null:durationMinutes,durationDays:daily?durationDays:null,bufferMinutes:daily?0:Number(row.buffer_minutes||0)}});
    const serviceUnitPrice=Number(Number(row.price||0).toFixed(2)),serviceSubtotal=Number((serviceUnitPrice*bookingDates.length).toFixed(2)),extras=(Array.isArray(extraRows)?extraRows:[]).map(extra=>{const quantity=Number(extra.quantity||1),unitPrice=Number(extra.unitPrice??extra.price??0),pricePerDay=Boolean(extra.pricePerDay??extra.price_per_day),lineTotal=Number((unitPrice*quantity*(pricePerDay?durationDays*bookingDates.length:1)).toFixed(2));return {extraId:Number(extra.id||extra.extraId||0)||null,name:extra.name||"Extra",quantity,unitPrice:Number(unitPrice.toFixed(2)),pricePerDay,lineTotal}});
    const extrasSubtotal=Number((Number(row.total_price||0)-serviceSubtotal).toFixed(2)),data={bookingId:Number(row.id),status:row.status,createdAt:new Date(row.created_at).toISOString(),currency:"INR",customer:{fullName:row.customer_full_name||row.account_name,email:row.customer_email,phone:row.customer_phone||row.account_phone||"",address:row.customer_address||row.account_address||"",city:row.customer_city||row.account_city||"",postalCode:row.customer_postal_code||row.account_postal_code||""},service:{serviceId:Number(row.service_id),name:row.service_name,bookingMode:row.booking_mode,durationMinutes,bufferMinutes:Number(row.buffer_minutes||0),unitPrice:serviceUnitPrice},provider:{resourceId:row.resource_id?Number(row.resource_id):null,name:row.resource_name||""},bookingDates,startsAt:bookingDates.map(slot=>slot.startsAt),extras,notes:row.notes||"",total:Number(Number(row.total_price||0).toFixed(2)),subtotal:Number(Number(row.total_price||0).toFixed(2)),serviceSubtotal,extrasSubtotal};
    if(eventType==="booking.updated")data.updatedAt=new Date().toISOString();data.summary=formatBookingWebhookSummary(data);data.test=true;return data;
  }
  if(eventType==="customer.registered"||eventType==="customer.updated"){
    const [[row]]=await dbPool.execute("SELECT id,name,email,phone,address,city,postal_code,email_verified,created_at FROM app_users WHERE id=? AND role='customer' AND is_deleted=0 AND email_verified=1 LIMIT 1",[id]);
    if(!row)throw Object.assign(new Error("That verified customer was not found."),{statusCode:404});
    const data={customerId:Number(row.id),status:eventType==="customer.updated"?"updated":"verified",registeredAt:new Date(row.created_at).toISOString(),...(eventType==="customer.updated"?{updatedAt:new Date().toISOString(),changedFields:["test snapshot"]}:{}),customer:{fullName:row.name,email:row.email,phone:row.phone||"",address:row.address||"",city:row.city||"",postalCode:row.postal_code||""}};
    data.summary=formatCustomerWebhookSummary(data);data.test=true;return data;
  }
  throw Object.assign(new Error("Choose a supported webhook event."),{statusCode:400});
}
function formatCustomerWebhookSummary(customer) {
  const updated=customer.status==="updated";
  return [(updated?"CUSTOMER UPDATE #":"CUSTOMER REGISTRATION #")+customer.customerId,"Status: "+customer.status,updated?"Updated: "+customer.updatedAt:"Registered: "+customer.registeredAt,...(customer.changedFields?.length?["Changed fields: "+customer.changedFields.join(", ")]:[]),...webhookCustomerLines(customer.customer)].join("\n");
}
async function enqueueWebhookEvent(eventType,data) {
  if(!dbReady||!WEBHOOK_EVENTS.includes(eventType))return;
  const [endpoints]=await dbPool.execute("SELECT id,events_json FROM webhook_endpoints WHERE active=1 ORDER BY id LIMIT 50");
  const payload={id:randomBytes(16).toString("hex"),type:eventType,createdAt:new Date().toISOString(),data};
  for(const endpoint of endpoints){let events=[];try{events=JSON.parse(endpoint.events_json||"[]")}catch(_){}if(!isWebhookEventSubscribed(events,eventType))continue;await dbPool.execute("INSERT INTO webhook_deliveries (endpoint_id,event_type,payload_json,status,next_attempt_at) VALUES (?,?,?,'pending',UTC_TIMESTAMP())",[endpoint.id,eventType,JSON.stringify(payload)])}
}
async function deliverWebhookRow(row) {
  const attempt=Number(row.attempts)+1;
  await dbPool.execute("UPDATE webhook_deliveries SET status='delivering',attempts=attempts+1 WHERE id=? AND status='pending'",[row.id]);
  try{
    const [[endpoint]]=await dbPool.execute("SELECT endpoint_url,secret_enc FROM webhook_endpoints WHERE id=? AND active=1 LIMIT 1",[row.endpoint_id]);
    if(!endpoint)throw Object.assign(new Error("Webhook endpoint is disabled."),{statusCode:0});
    const secret=decryptGoogleToken(endpoint.secret_enc),status=await postWebhook(endpoint.endpoint_url,secret,row.event_type,String(row.id),JSON.parse(row.payload_json));
    if(status>=200&&status<300){await dbPool.execute("UPDATE webhook_deliveries SET status='delivered',response_status=?,delivered_at=UTC_TIMESTAMP() WHERE id=?",[status,row.id]);return;}
    throw Object.assign(new Error("Webhook returned a non-success status."),{statusCode:status});
  }catch(error){
    const status=Number(error.statusCode)||null,maxAttempts=6,delays=[30,120,600,3600,21600],retry=attempt<maxAttempts;
    if(retry){const delay=delays[Math.min(attempt-1,delays.length-1)];await dbPool.execute("UPDATE webhook_deliveries SET status='pending',response_status=?,next_attempt_at=DATE_ADD(UTC_TIMESTAMP(),INTERVAL "+delay+" SECOND) WHERE id=?",[status,row.id])}
    else await dbPool.execute("UPDATE webhook_deliveries SET status='failed',response_status=? WHERE id=?",[status,row.id]);
    console.warn("Webhook delivery failed:",row.id,error.message);
  }
}
async function processWebhookQueue() {
  if(!dbReady||webhookWorkerBusy)return;
  webhookWorkerBusy=true;
  try{
    await dbPool.execute("UPDATE webhook_deliveries SET status='pending' WHERE status='delivering' AND updated_at<DATE_SUB(UTC_TIMESTAMP(),INTERVAL 10 MINUTE)");
    const [rows]=await dbPool.execute("SELECT d.id,d.endpoint_id,d.event_type,d.payload_json,d.attempts FROM webhook_deliveries d JOIN webhook_endpoints e ON e.id=d.endpoint_id AND e.active=1 WHERE d.status='pending' AND d.next_attempt_at<=UTC_TIMESTAMP() ORDER BY d.created_at LIMIT 10");
    for(const row of rows)await deliverWebhookRow(row);
  }catch(error){console.error("Webhook queue failed:",error.message)}
  finally{webhookWorkerBusy=false}
}
function startWebhookWorker(){if(webhookWorkerTimer)return;webhookWorkerTimer=setInterval(()=>{processWebhookQueue().catch(error=>console.error("Webhook queue failed:",error.message))},15000);webhookWorkerTimer.unref();processWebhookQueue().catch(error=>console.error("Webhook queue failed:",error.message))}

async function api(req, res, url) {
  const route = url.pathname;
  if (req.method === "GET" && route === "/api/health") return sendJson(res, 200, { status: "ok", databaseReady: dbReady, emailReady: Boolean(process.env.SMTP_PASS) });
  if (route.startsWith("/api/") && route !== "/api/google-calendar/callback" && !originIsSame(req)) return sendError(res, 403, "Request origin could not be verified.");

  if (req.method === "GET" && route === "/api/google-calendar/callback") {
    const code=String(url.searchParams.get("code")||""),state=String(url.searchParams.get("state")||"");
    const finish=(ok)=>{const target=originFor(req)+"/Admin/Services?view=resources&calendar="+(ok?"connected":"error");res.writeHead(302,{Location:target,"Cache-Control":"no-store"});return res.end()};
    if(!code||!state||!process.env.GOOGLE_CLIENT_ID||!process.env.GOOGLE_CLIENT_SECRET)return finish(false);
    const [[entry]]=await dbPool.execute("SELECT resource_id,user_id FROM google_calendar_oauth_states WHERE state_hash=? AND expires_at>UTC_TIMESTAMP() LIMIT 1",[hashToken(state)]);
    await dbPool.execute("DELETE FROM google_calendar_oauth_states WHERE state_hash=?",[hashToken(state)]);if(!entry)return finish(false);
    try{const redirectUri=originFor(req)+"/api/google-calendar/callback",body=new URLSearchParams({code,client_id:process.env.GOOGLE_CLIENT_ID,client_secret:process.env.GOOGLE_CLIENT_SECRET,redirect_uri:redirectUri,grant_type:"authorization_code"}),response=await fetch("https://oauth2.googleapis.com/token",{method:"POST",headers:{"Content-Type":"application/x-www-form-urlencoded"},body}),tokens=await response.json();if(!response.ok||!tokens.access_token)return finish(false);
      let refresh=tokens.refresh_token;if(!refresh){const [[old]]=await dbPool.execute("SELECT google_refresh_token_enc FROM booking_resources WHERE id=?",[entry.resource_id]);refresh=old?.google_refresh_token_enc?decryptGoogleToken(old.google_refresh_token_enc):"";}if(!refresh)return finish(false);
      const profileResponse=await fetch("https://openidconnect.googleapis.com/v1/userinfo",{headers:{Authorization:"Bearer "+tokens.access_token}}),profile=await profileResponse.json(),email=cleanText(profile.email,254).toLowerCase();
      await dbPool.execute("UPDATE booking_resources SET google_refresh_token_enc=?,google_calendar_id=COALESCE(NULLIF(google_calendar_id,''),'primary'),calendar_email=? WHERE id=? AND resource_type='agent'",[encryptGoogleToken(refresh),email,entry.resource_id]);return finish(true)
    }catch(error){console.error("Google Calendar OAuth failed:",error.message);return finish(false)}
  }
  if (req.method === "GET" && route === "/api/auth/session") return publicSession(req, res);

  const publicMediaMatch = route.match(/^\/api\/media\/(\d+)$/);
  if (req.method === "GET" && publicMediaMatch) {
    if (!dbReady) return sendError(res,503,"Media is being prepared.");
    const [[media]] = await dbPool.execute("SELECT file_name,mime_type,file_size,data FROM media_assets WHERE id=? AND is_private=0 LIMIT 1",[Number(publicMediaMatch[1])]);
    if (!media) return sendError(res,404,"Image not found.");
    res.writeHead(200,{"Content-Type":media.mime_type,"Content-Length":media.file_size,"Cache-Control":"public, max-age=31536000, immutable","X-Content-Type-Options":"nosniff"});
    return res.end(media.data);
  }
  const downloadMatch = route.match(/^\/api\/orders\/(\d+)\/downloads\/(\d+)$/);
  if (req.method === "GET" && downloadMatch) {
    const session = await getSession(req);
    if (!session) return sendError(res,401,"Please sign in to download your purchase.");
    const [[asset]] = await dbPool.execute("SELECT m.file_name,m.file_size,m.data FROM orders o JOIN order_items oi ON oi.order_id=o.id JOIN products p ON p.id=oi.product_id JOIN media_assets m ON m.id=p.download_media_id WHERE o.id=? AND o.user_id=? AND p.id=? AND p.product_type='digital' AND (o.status='completed' OR o.payment_status='paid') LIMIT 1",[Number(downloadMatch[1]),session.user.id,Number(downloadMatch[2])]);
    if (!asset) return sendError(res,404,"This download is not available for that order.");
    const fileName = cleanText(asset.file_name,180).replace(/[\\"\r\n]/g,"_") || "download";
    res.writeHead(200,{"Content-Type":"application/octet-stream","Content-Length":asset.file_size,"Content-Disposition":"attachment; filename*=UTF-8''"+encodeURIComponent(fileName),"Cache-Control":"private, no-store","X-Content-Type-Options":"nosniff"});
    return res.end(asset.data);
  }

  if (req.method === "POST" && route === "/api/auth/register") {
    if (!dbReady) return sendError(res, 503, "Account setup is still being prepared. Please try again shortly.");
    if (!process.env.SMTP_PASS) return sendError(res, 503, "Email confirmation is temporarily unavailable. Please try again later.");
    const body = await readJson(req);
    const name = cleanText(body.name, 120);
    const email = cleanText(body.email, 254).toLowerCase();
    const submittedPhone = cleanText(body.phone, 40);
    const phoneDigits = submittedPhone.replace(/\D/g, "");
    const phone = phoneDigits.length === 10 ? "+91" + phoneDigits : phoneDigits.length === 12 && phoneDigits.startsWith("91") ? "+" + phoneDigits : submittedPhone;
    const password = String(body.password || "");
    if (name.length < 2 || !validEmail(email) || !validPhone(phone) || password.length < 10) return sendError(res, 400, "Enter your name, a valid email, an Indian mobile number with 10 digits, and a password with at least 10 characters.");
    const passwordHash = await hashPassword(password);
    const conn = await dbPool.getConnection();
    try {
      await conn.beginTransaction();
      const [result] = await conn.execute("INSERT INTO app_users (name,email,phone,password_hash,email_verified) VALUES (?,?,?,?,0)", [name, email, phone, passwordHash]);
      const userId = Number(result.insertId);
      const code = String(randomInt(0, 10000)).padStart(4, "0");
      await conn.execute("INSERT INTO email_tokens (token_hash,user_id,purpose,expires_at) VALUES (?,?,'verify',DATE_ADD(UTC_TIMESTAMP(), INTERVAL 15 MINUTE))", [hashToken(code), userId]);
      const logo = originFor(req) + "/assets/lumekh-logo.png";
      const html = "<div style='margin:0;padding:36px 14px;background:#fff8ef;font-family:Arial,Helvetica,sans-serif;color:#22212a'><table role='presentation' cellpadding='0' cellspacing='0' style='width:100%;max-width:600px;margin:0 auto;background:#fff;border:1px solid #f0dfcf;border-radius:22px;overflow:hidden'><tr><td style='padding:24px 30px;background:#111114;color:#fff'><img src='" + logo + "' width='48' height='48' alt='LuMekH logo' style='display:inline-block;vertical-align:middle;margin-right:12px;border:0'><span style='display:inline-block;vertical-align:middle;font-size:22px;font-weight:700'>LuMekH™<span style='display:block;margin-top:4px;color:#f4c7d6;font-size:10px;font-weight:600;letter-spacing:2px'>LOVE WE MAKE</span></span></td></tr><tr><td style='padding:36px 30px 30px'><p style='margin:0 0 10px;color:#e64f3d;font-size:11px;font-weight:700;letter-spacing:2px'>CUSTOMER ACCOUNT</p><h1 style='margin:0 0 14px;color:#19191d;font-size:28px;line-height:1.2'>Your email confirmation code</h1><p style='margin:0;color:#66636d;font-size:16px;line-height:1.65'>Enter this 4-digit code on LuMekH to confirm your email address and finish creating your account.</p><div style='margin:26px 0;padding:18px 24px;border:1px solid #f0dfcf;border-radius:14px;background:#fff8ef;color:#19191d;font-size:34px;font-weight:700;letter-spacing:12px;text-align:center'>" + code + "</div><p style='margin:0;color:#716d76;font-size:14px;line-height:1.6'>This code expires in 15 minutes and can only be used once. You do not need to verify your mobile number.</p></td></tr><tr><td style='padding:17px 30px;background:#faf8f6;border-top:1px solid #f0ebe5;color:#89858d;font-size:12px'>© 2026 LuMekH™ · Love We Make</td></tr></table></div>";
      await sendMail(email, "Your LuMekH email confirmation code", html);
      await conn.commit();
      return sendJson(res, 201, { message: "Account created. Enter the 4-digit code sent to your email. It expires in 15 minutes." });
    } catch (error) {
      await conn.rollback();
      if (error && error.code === "ER_DUP_ENTRY") return sendError(res, 409, "An account already exists for that email.");
      throw error;
    } finally { conn.release(); }
  }

  if (req.method === "POST" && route === "/api/auth/verify") {
    if (!dbReady) return sendError(res, 503, "Account setup is still being prepared.");
    const body = await readJson(req);
    const token = String(body.token || body.code || "").trim();
    const isCode = /^\d{4}$/.test(token);
    const isLegacyLinkToken = /^[a-f0-9]{64}$/i.test(token);
    if (!isCode && !isLegacyLinkToken) return sendError(res, 400, "Enter the 4-digit code from your email.");
    if (!allowLogin(req, "verify-email-code")) return sendError(res, 429, "Too many confirmation attempts. Please wait 15 minutes.");
    const conn = await dbPool.getConnection();
    try {
      await conn.beginTransaction();
      const [tokens] = await conn.execute("SELECT user_id FROM email_tokens WHERE token_hash=? AND purpose='verify' AND expires_at>UTC_TIMESTAMP() LIMIT 1 FOR UPDATE", [hashToken(token)]);
      if (!tokens.length) { await conn.rollback(); return sendError(res, 400, "This confirmation link expired or was already used."); }
      const userId = tokens[0].user_id;
      await conn.execute("UPDATE app_users SET email_verified=1 WHERE id=?", [userId]);
      await conn.execute("DELETE FROM email_tokens WHERE token_hash=?", [hashToken(token)]);
      const [users] = await conn.execute("SELECT email FROM app_users WHERE id=? LIMIT 1", [userId]);
      if (users.length && users[0].email.toLowerCase() === adminEmail) {
        await conn.execute("UPDATE app_users SET role='customer' WHERE role='admin' AND id<>?", [userId]);
        await conn.execute("UPDATE app_users SET role='admin' WHERE id=?", [userId]);
      }
      await conn.commit();
      clearAttempts(req, "verify-email-code");
      const [rows] = await conn.execute("SELECT id,name,email,phone,address,city,postal_code,role,email_verified,created_at FROM app_users WHERE id=?", [userId]);
      if(rows[0]?.role==="customer"&&Number(rows[0].email_verified)===1){sendCustomerWelcomeEmail(rows[0],originFor(req)).catch(error=>console.error("Customer welcome email failed:",error.message));const customerEvent={customerId:Number(rows[0].id),status:"verified",registeredAt:new Date().toISOString(),customer:{fullName:rows[0].name,email:rows[0].email,phone:rows[0].phone||"",address:rows[0].address||"",city:rows[0].city||"",postalCode:rows[0].postal_code||""}};customerEvent.summary=formatCustomerWebhookSummary(customerEvent);const customerNoticeHtml=receiptEmailHtml(originFor(req),{eyebrow:"NEW CUSTOMER ACCOUNT",title:"A customer verified their account",intro:"A new LuMekH customer account is ready.",reference:"Customer #"+customerEvent.customerId,details:[["Name",customerEvent.customer.fullName],["Email",customerEvent.customer.email],["Mobile",customerEvent.customer.phone],["Address",customerEvent.customer.address],["City / PIN",[customerEvent.customer.city,customerEvent.customer.postalCode].filter(Boolean).join(" · ")]],totals:[],note:"This is an admin notification. No sign-in or email verification codes are included."});sendAdminActivityEmail("New LuMekH customer · #"+customerEvent.customerId,customerNoticeHtml).catch(()=>{});enqueueWebhookEvent("customer.registered",customerEvent).catch(error=>console.error("Customer registration webhook enqueue failed:",error.message));}
      return sendJson(res, 200, { message: "Email confirmed. You can now sign in.", role: rows[0].role });
    } catch (error) {
      await conn.rollback();
      throw error;
    } finally { conn.release(); }
  }

  if (req.method === "POST" && route === "/api/auth/login") {
    if (!dbReady) return sendError(res, 503, "Account setup is still being prepared.");
    const body = await readJson(req);
    const email = cleanText(body.email, 254).toLowerCase();
    const password = String(body.password || "");
    if (!validEmail(email) || password.length > 200) return sendError(res, 401, "Email or password is incorrect.");
    const [rows] = await dbPool.execute("SELECT id,name,email,password_hash,role,email_verified FROM app_users WHERE email=? AND is_deleted=0 LIMIT 1", [email]);
    const validPassword=rows.length?await verifyPassword(password,rows[0].password_hash):false;
    if (!validPassword) {
      const failures=recordLoginFailure(req,email);
      return sendError(res,failures>=8?429:401,failures>=8?"Too many incorrect sign-in attempts. Try again later.":"Email or password is incorrect.");
    }
    if (!rows[0].email_verified) return sendError(res, 403, "Confirm your email before signing in.");
    clearAttempts(req, email);
    const csrfToken = await createSession(res, rows[0].id);
    return sendJson(res, 200, { user: { id: rows[0].id, name: rows[0].name, email: rows[0].email, role: rows[0].role }, csrfToken });
  }

  if (req.method === "POST" && route === "/api/auth/logout") {
    const session = await requireSession(req, res);
    if (!session) return;
    const token = parseCookies(req.headers.cookie).sid;
    await dbPool.execute("DELETE FROM app_sessions WHERE token_hash=?", [hashToken(token)]);
    res.setHeader("Set-Cookie", "sid=; HttpOnly; Secure; SameSite=Lax; Path=/; Max-Age=0");
    return sendJson(res, 200, { message: "Signed out." });
  }

  if (req.method === "POST" && route === "/api/auth/forgot") {
    if (!dbReady) return sendError(res, 503, "Account setup is still being prepared.");
    if (!process.env.SMTP_PASS) return sendError(res, 503, "Hostinger email is not connected yet.");
    const body = await readJson(req);
    const email = cleanText(body.email, 254).toLowerCase();
    if (!validEmail(email)) return sendError(res, 400, "Enter a valid email address.");
    const [users] = await dbPool.execute("SELECT id FROM app_users WHERE email=? AND email_verified=1 LIMIT 1", [email]);
    if (users.length) {
      const token = randomBytes(32).toString("hex");
      await dbPool.execute("INSERT INTO email_tokens (token_hash,user_id,purpose,expires_at) VALUES (?,?,'reset',DATE_ADD(UTC_TIMESTAMP(), INTERVAL 1 HOUR))", [hashToken(token), users[0].id]);
      const link = originFor(req) + "/Reset-Password?token=" + encodeURIComponent(token);
      const logo = originFor(req) + "/assets/lumekh-logo.png";
      const html = "<div style='margin:0;padding:36px 14px;background:#fff8ef;font-family:Arial,Helvetica,sans-serif;color:#22212a'><table role='presentation' cellpadding='0' cellspacing='0' style='width:100%;max-width:600px;margin:0 auto;background:#fff;border:1px solid #f0dfcf;border-radius:22px;overflow:hidden'><tr><td style='padding:24px 30px;background:#111114;color:#fff'><img src='" + logo + "' width='48' height='48' alt='LuMekH logo' style='display:inline-block;vertical-align:middle;margin-right:12px;border:0'><span style='display:inline-block;vertical-align:middle;font-size:22px;font-weight:700'>LuMekH™<span style='display:block;margin-top:4px;color:#f4c7d6;font-size:10px;font-weight:600;letter-spacing:2px'>LOVE WE MAKE</span></span></td></tr><tr><td style='padding:36px 30px 30px'><p style='margin:0 0 10px;color:#e64f3d;font-size:11px;font-weight:700;letter-spacing:2px'>ACCOUNT SECURITY</p><h1 style='margin:0 0 14px;color:#19191d;font-size:28px;line-height:1.2'>Reset your password</h1><p style='margin:0;color:#66636d;font-size:16px;line-height:1.65'>We received a request to reset the password for your LuMekH account. Use the button below to choose a new password.</p><table role='presentation' cellpadding='0' cellspacing='0' style='margin:26px 0'><tr><td style='border-radius:999px;background:#ed5039'><a href='" + link + "' style='display:inline-block;padding:15px 28px;border:1px solid #ed5039;border-radius:999px;color:#fff;text-decoration:none;font-size:15px;font-weight:700'>Choose a new password</a></td></tr></table><p style='margin:0;color:#716d76;font-size:14px;line-height:1.6'>This secure link expires in one hour and can only be used once.</p><p style='margin:18px 0 0;color:#716d76;font-size:14px;line-height:1.6'>If you didn’t request a password reset, you can ignore this message. Your current password will remain unchanged.</p><p style='margin:24px 0 0;color:#9a969e;font-size:12px;line-height:1.6'>If the button doesn’t work, copy and paste this link into your browser:<br><a href='" + link + "' style='color:#6554be;word-break:break-all'>" + link + "</a></p></td></tr><tr><td style='padding:17px 30px;background:#faf8f6;border-top:1px solid #f0ebe5;color:#89858d;font-size:12px'>© 2026 LuMekH™ · Love We Make</td></tr></table></div>";
      await sendMail(email, "Reset your LuMekH password", html);
    }
    return sendJson(res, 200, { message: "If that account exists, a reset link has been sent." });
  }

  if (req.method === "POST" && route === "/api/auth/reset") {
    if (!dbReady) return sendError(res, 503, "Account setup is still being prepared.");
    const body = await readJson(req);
    const token = String(body.token || "");
    const password = String(body.password || "");
    if (token.length < 32 || password.length < 10) return sendError(res, 400, "Use a valid reset link and a password with at least 10 characters.");
    const [rows] = await dbPool.execute("SELECT user_id FROM email_tokens WHERE token_hash=? AND purpose='reset' AND expires_at>UTC_TIMESTAMP() LIMIT 1", [hashToken(token)]);
    if (!rows.length) return sendError(res, 400, "This reset link expired or was already used.");
    const conn = await dbPool.getConnection();
    try {
      await conn.beginTransaction();
      await conn.execute("UPDATE app_users SET password_hash=? WHERE id=?", [await hashPassword(password), rows[0].user_id]);
      await conn.execute("DELETE FROM email_tokens WHERE token_hash=?", [hashToken(token)]);
      await conn.execute("DELETE FROM app_sessions WHERE user_id=?", [rows[0].user_id]);
      await conn.commit();
      return sendJson(res, 200, { message: "Password updated. Sign in with your new password." });
    } catch (error) {
      await conn.rollback();
      throw error;
    } finally { conn.release(); }
  }

  if (req.method === "GET" && route === "/api/store/config") {
    if (!dbReady) return sendError(res, 503, "The store is being set up.");
    const settings = await readStoreSettings();
    const razorpayAvailable = Boolean(process.env.RAZORPAY_KEY_ID && process.env.RAZORPAY_KEY_SECRET);
    const shippingMethods = [{ id: "flat_rate", name: "Standard delivery", cost: Number(settings.shipping_flat_rate || 0) }];
    if (settings.shipping_pickup_enabled === "1") shippingMethods.push({ id: "pickup", name: "Local pickup", cost: 0 });
    if (settings.shipping_local_delivery_enabled === "1") shippingMethods.push({ id: "local_delivery", name: "Local delivery", cost: Number(settings.shipping_local_delivery_rate || 0) });
    return sendJson(res, 200, {
      currency: settings.currency || "INR", currencySymbol: settings.currency_symbol || "₹",
      taxEnabled: settings.tax_enabled === "1", taxRate: Number(settings.tax_rate || 0), taxLabel: settings.tax_label || "Tax",
      couponEnabled: settings.coupon_enabled !== "0", freeShippingThreshold: Number(settings.shipping_free_threshold || 0),
      shippingMethods, paymentMethods: [{ id: "manual", name: "Manual payment" }, { id: "cod", name: "Cash on delivery" }, ...(razorpayAvailable ? [{ id: "razorpay", name: "Pay online", keyId: process.env.RAZORPAY_KEY_ID }] : [])]
    });
  }
  if (req.method === "GET" && route === "/api/categories") {
    if (!dbReady) return sendError(res, 503, "The store is being set up.");
    const [categories] = await dbPool.query("SELECT id,name,slug,description FROM product_categories WHERE active=1 ORDER BY sort_order,name");
    return sendJson(res, 200, { categories });
  }
  if (req.method === "GET" && route === "/api/products") {
    if (!dbReady) return sendError(res, 503, "The store is being set up.");
    const query = cleanText(url.searchParams.get("q"), 100);
    const category = Number(url.searchParams.get("category") || 0);
    const min = Number(url.searchParams.get("min") || 0);
    const max = Number(url.searchParams.get("max") || 0);
    const sort = url.searchParams.get("sort") || "newest";
    const page = Math.max(1, Math.min(1000, Number(url.searchParams.get("page") || 1)));
    const perPage = Math.max(1, Math.min(48, Number(url.searchParams.get("limit") || 24)));
    const where = ["p.active=1"];
    const params = [];
    if (query) { where.push("(p.name LIKE ? OR p.description LIKE ? OR p.sku LIKE ?)"); const needle = "%" + query + "%"; params.push(needle,needle,needle); }
    if (Number.isInteger(category) && category > 0) { where.push("p.category_id=?"); params.push(category); }
    if (Number.isFinite(min) && min > 0) { where.push("COALESCE(p.sale_price,p.price)>=?"); params.push(min); }
    if (Number.isFinite(max) && max > 0) { where.push("COALESCE(p.sale_price,p.price)<=?"); params.push(max); }
    const sortMap = { newest:"p.created_at DESC", price_asc:"COALESCE(p.sale_price,p.price) ASC", price_desc:"COALESCE(p.sale_price,p.price) DESC", name:"p.name ASC", featured:"p.featured DESC,p.created_at DESC" };
    const orderBy = sortMap[sort] || sortMap.newest;
    const [rows] = await dbPool.execute("SELECT p.id,p.name,p.description,p.price,p.sale_price,COALESCE(p.sale_price,p.price) AS current_price,p.stock,p.image_url,p.sku,p.featured,p.is_virtual,p.product_type,p.weight_grams,c.name AS category_name,(SELECT COUNT(*) FROM product_reviews r WHERE r.product_id=p.id AND r.status='approved') AS review_count,(SELECT ROUND(AVG(r.rating),1) FROM product_reviews r WHERE r.product_id=p.id AND r.status='approved') AS average_rating FROM products p LEFT JOIN product_categories c ON c.id=p.category_id WHERE " + where.join(" AND ") + " ORDER BY " + orderBy + " LIMIT ? OFFSET ?", [...params,perPage,(page-1)*perPage]);
    const [[count]] = await dbPool.execute("SELECT COUNT(*) AS total FROM products p WHERE " + where.map(x=>x.replaceAll("p.","p.")).join(" AND "), params);
    return sendJson(res, 200, { products: rows, total: Number(count.total), page, pages: Math.ceil(Number(count.total)/perPage) });
  }
  const productMatch = route.match(/^\/api\/products\/(\d+)$/);
  if (req.method === "GET" && productMatch) {
    if (!dbReady) return sendError(res, 503, "The store is being set up.");
    const id = Number(productMatch[1]);
    const [[product]] = await dbPool.execute("SELECT p.id,p.name,p.description,p.price,p.sale_price,COALESCE(p.sale_price,p.price) AS current_price,p.stock,p.image_url,p.sku,p.featured,p.is_virtual,p.product_type,p.weight_grams,c.name AS category_name,(SELECT COUNT(*) FROM product_reviews r WHERE r.product_id=p.id AND r.status='approved') AS review_count,(SELECT ROUND(AVG(r.rating),1) FROM product_reviews r WHERE r.product_id=p.id AND r.status='approved') AS average_rating FROM products p LEFT JOIN product_categories c ON c.id=p.category_id WHERE p.id=? AND p.active=1 LIMIT 1",[id]);
    if (!product) return sendError(res,404,"Product not found.");
    const [images] = await dbPool.execute("SELECT id,image_url,alt_text FROM product_images WHERE product_id=? ORDER BY sort_order,id",[id]);
    const [variants] = await dbPool.execute("SELECT id,sku,name,attributes_json,price,sale_price,image_url,stock FROM product_variants WHERE product_id=? AND active=1 ORDER BY id",[id]);
    const [reviews] = await dbPool.execute("SELECT r.rating,r.title,r.body,r.created_at,u.name AS customer_name FROM product_reviews r JOIN app_users u ON u.id=r.user_id WHERE r.product_id=? AND r.status='approved' ORDER BY r.created_at DESC LIMIT 50",[id]);
    return sendJson(res,200,{product,images,variants,reviews});
  }
  if (req.method === "POST" && route === "/api/coupons/validate") {
    if (!dbReady) return sendError(res,503,"Store is being set up.");
    const body=await readJson(req), code=cleanText(body.code,80).toUpperCase(), context=body.context==="bookings"?"bookings":"products";
    const settings=await readStoreSettings();
    if(settings.coupon_enabled==="0")return sendError(res,400,"Coupons are not available at checkout.");
    if(!code)return sendError(res,400,"Enter a coupon code.");
    const [[coupon]]=await dbPool.execute("SELECT * FROM coupons WHERE code=? AND active=1 LIMIT 1",[code]);
    if(!coupon)return sendError(res,404,"That coupon code is not valid.");
    if(coupon.expires_at && new Date(coupon.expires_at).getTime()<Date.now())return sendError(res,400,"That coupon has expired.");
    if(coupon.usage_limit!==null && Number(coupon.used_count)>=Number(coupon.usage_limit))return sendError(res,400,"That coupon has reached its usage limit.");
    if(!couponAllowsContext(coupon,context))return sendError(res,400,context==="bookings"?"This coupon is for products only.":"This coupon is for bookings only.");
    let lines=[],subtotal=0;
    if(context==="products"){
      const items=Array.isArray(body.items)?body.items.slice(0,30):[];
      if(!items.length)return sendError(res,400,"Add products before applying a coupon.");
      for(const item of items){const productId=Number(item.productId),quantity=Number(item.quantity),variantId=Number(item.variantId||0);if(!Number.isInteger(productId)||productId<1||!Number.isInteger(quantity)||quantity<1||quantity>25)return sendError(res,400,"One of the basket items is not valid.");const [[product]]=await dbPool.execute("SELECT id,price,sale_price,active,product_type FROM products WHERE id=? LIMIT 1",[productId]);if(!product||!product.active)return sendError(res,409,"A product in your basket is no longer available.");let unitPrice=Number(product.sale_price!==null?product.sale_price:product.price);if(product.product_type==="variable"){const [[variant]]=await dbPool.execute("SELECT id,price,sale_price FROM product_variants WHERE id=? AND product_id=? AND active=1 LIMIT 1",[variantId,productId]);if(!variant)return sendError(res,400,"Choose a valid product option.");unitPrice=Number(variant.sale_price!==null?variant.sale_price:variant.price??unitPrice)}const amount=unitPrice*quantity;subtotal+=amount;lines.push({productId,amount})}
    }else{
      const serviceId=Number(body.serviceId),dates=Array.isArray(body.dates)?[...new Set(body.dates)].slice(0,31):[],dateCount=Math.max(1,dates.length),extras=Array.isArray(body.extras)?body.extras.slice(0,20):[];if(!Number.isInteger(serviceId)||serviceId<1)return sendError(res,400,"Choose a service before applying a coupon.");const [[service]]=await dbPool.execute("SELECT id,price,duration_minutes,booking_mode FROM services WHERE id=? AND active=1 LIMIT 1",[serviceId]);if(!service)return sendError(res,404,"That service is not available.");let total=Number(service.price||0)*dateCount;const durationDays=service.booking_mode==="daily"?Math.max(1,Math.ceil(Number(service.duration_minutes||1440)/1440)):1;for(const extra of extras){const id=Number(extra.id),quantity=Number(extra.quantity||1);if(!Number.isInteger(id)||id<1||!Number.isInteger(quantity)||quantity<1)continue;const [[row]]=await dbPool.execute("SELECT price,sale_price,price_per_day,active FROM service_extras WHERE id=? AND service_id=? LIMIT 1",[id,serviceId]);if(!row||!row.active)continue;total+=Number(row.sale_price!==null?row.sale_price:row.price)*quantity*(Number(row.price_per_day)?durationDays:1)}subtotal=total;lines=[{serviceId,amount:total}];
    }
    const eligibleSubtotal=couponEligibleSubtotal(coupon,context,lines);
    if(subtotal<Number(coupon.minimum_amount||0))return sendError(res,400,"Your basket does not meet this coupon’s minimum spend.");
    if(eligibleSubtotal<=0)return sendError(res,400,"This coupon does not apply to the items you selected.");
    const discount=Math.max(0,Math.min(eligibleSubtotal,Math.round((coupon.discount_type==="percent"?eligibleSubtotal*Number(coupon.amount)/100:Number(coupon.amount))*100)/100));
    if(discount<=0)return sendError(res,400,"Your basket does not meet this coupon’s requirements.");
    return sendJson(res,200,{code:coupon.code,discount,subtotal,eligibleSubtotal,total:Math.max(0,subtotal-discount),discountType:coupon.discount_type,message:"Coupon applied."});
  }
  if (req.method === "GET" && route === "/api/wishlist") {
    const session=await getSession(req);if(!session)return sendError(res,401,"Sign in to view your wishlist.");
    const [products]=await dbPool.execute("SELECT p.id,p.name,p.description,p.price,p.sale_price,COALESCE(p.sale_price,p.price) AS current_price,p.stock,p.image_url FROM wishlists w JOIN products p ON p.id=w.product_id WHERE w.user_id=? AND p.active=1 ORDER BY w.created_at DESC",[session.user.id]);
    return sendJson(res,200,{products});
  }
  if (req.method === "POST" && route === "/api/wishlist") {
    const session=await requireSession(req,res);if(!session)return;
    const body=await readJson(req),id=Number(body.productId);
    if(!Number.isInteger(id)||id<1)return sendError(res,400,"Choose a valid product.");
    await dbPool.execute("INSERT IGNORE INTO wishlists (user_id,product_id) SELECT ?,id FROM products WHERE id=? AND active=1",[session.user.id,id]);
    return sendJson(res,200,{message:"Saved to your wishlist."});
  }
  const wishlistMatch=route.match(/^\/api\/wishlist\/(\d+)$/);
  if(req.method==="DELETE"&&wishlistMatch){
    const session=await requireSession(req,res);if(!session)return;
    await dbPool.execute("DELETE FROM wishlists WHERE user_id=? AND product_id=?",[session.user.id,Number(wishlistMatch[1])]);
    return sendJson(res,200,{message:"Removed from wishlist."});
  }
  const reviewMatch=route.match(/^\/api\/products\/(\d+)\/reviews$/);
  if(req.method==="POST"&&reviewMatch){
    const session=await requireSession(req,res);if(!session)return;
    const body=await readJson(req),rating=Number(body.rating),title=cleanText(body.title,160),text=cleanText(body.body,2000);
    if(!Number.isInteger(rating)||rating<1||rating>5||text.length<5)return sendError(res,400,"Choose a 1–5 star rating and write a short review.");
    try{await dbPool.execute("INSERT INTO product_reviews (product_id,user_id,rating,title,body) VALUES (?,?,?,?,?)",[Number(reviewMatch[1]),session.user.id,rating,title,text]);return sendJson(res,201,{message:"Review submitted for approval."});}
    catch(error){if(error.code==="ER_DUP_ENTRY")return sendError(res,409,"You already reviewed this product.");throw error;}
  }

  if (req.method === "GET" && route === "/api/booking-settings") {
    if (!dbReady) return sendError(res,503,"Booking settings are loading.");
    const [rows]=await dbPool.query("SELECT setting_key,setting_value FROM booking_settings");
    const settings=Object.fromEntries(rows.map(row=>[row.setting_key,row.setting_value]));
    return sendJson(res,200,{settings:{timezone:settings.timezone||"Asia/Kolkata",slotIntervalMinutes:Number(settings.slot_interval_minutes||30),cancellationNoticeHours:Number(settings.cancellation_notice_hours||24),customerCanCancel:settings.customer_can_cancel!=="0"}});
  }

  if (req.method === "GET" && route === "/api/services") {
    if (!dbReady) return sendError(res, 503, "Appointments are being set up.");
    const [rows] = await dbPool.execute("SELECT s.id,s.name,s.description,s.duration_minutes,s.price,s.booking_mode,s.buffer_minutes,s.available_weekdays,s.start_time,s.end_time,s.min_notice_hours,s.max_advance_days,s.resource_ids,c.name AS category_name FROM services s LEFT JOIN service_categories c ON c.id=s.category_id WHERE s.active=1 ORDER BY c.name,s.created_at DESC LIMIT 100");
    const [extras] = await dbPool.execute("SELECT id,service_id,name,description,price,sale_price,max_quantity,image_url,images_json,0 AS duration_minutes,price_per_day FROM service_extras WHERE active=1 ORDER BY service_id,name");
    for (const extra of extras) { try { extra.images=JSON.parse(extra.images_json||"[]"); } catch (_) { extra.images=[]; } if (!extra.images.length&&extra.image_url) extra.images=[extra.image_url]; delete extra.images_json; }
    const [serviceImages] = await dbPool.execute("SELECT service_id,image_url FROM service_images ORDER BY service_id,sort_order,id");
    const [resources] = await dbPool.execute("SELECT id,resource_type,name,location,image_url FROM booking_resources WHERE active=1 ORDER BY resource_type,name");
    for (const row of rows) { row.extras = extras.filter(extra => Number(extra.service_id) === Number(row.id)); row.images=serviceImages.filter(image=>Number(image.service_id)===Number(row.id)).map(image=>image.image_url); let ids=[];try{ids=JSON.parse(row.resource_ids||"[]").map(Number)}catch(_){} row.resources=ids.map(id=>resources.find(resource=>Number(resource.id)===id)).filter(Boolean); }
    return sendJson(res, 200, { services: rows });
  }

  if (req.method === "GET" && route === "/api/booking-availability") {
    if (!dbReady) return sendError(res, 503, "Booking availability is loading.");
    const serviceId=Number(url.searchParams.get("serviceId"));
    const from=String(url.searchParams.get("from")||""),to=String(url.searchParams.get("to")||"");
    const date=String(url.searchParams.get("date")||""),startsAtValue=String(url.searchParams.get("startsAt")||""),includeSlots=url.searchParams.get("includeSlots")==="1";
    const validDate=value=>/^\d{4}-\d{2}-\d{2}$/.test(value)&&!Number.isNaN(Date.parse(value+"T00:00:00Z"))&&new Date(value+"T00:00:00Z").toISOString().slice(0,10)===value;
    if(!Number.isInteger(serviceId)||serviceId<1)return sendError(res,400,"Choose a valid service.");
    if((from||to)&&(!validDate(from)||!validDate(to)||to<from||(Date.parse(to+"T00:00:00Z")-Date.parse(from+"T00:00:00Z"))/86400000>62))return sendError(res,400,"Choose a valid availability date range.");
    if(date&&!validDate(date))return sendError(res,400,"Choose a valid booking date.");
    const [services]=await dbPool.execute("SELECT id,duration_minutes,booking_mode,buffer_minutes,resource_ids,start_time,end_time,available_weekdays,min_notice_hours,max_advance_days FROM services WHERE id=? AND active=1 LIMIT 1",[serviceId]);
    if(!services.length)return sendError(res,404,"That service is not available.");
    const service=services[0];let resourceId=null,assigned=[];
    try{assigned=JSON.parse(service.resource_ids||"[]").map(Number)}catch(_){}
    if(assigned.length){const marks=assigned.map(()=>"?").join(",");const [active]=await dbPool.execute("SELECT id FROM booking_resources WHERE active=1 AND id IN ("+marks+")",assigned);const activeIds=new Set(active.map(row=>Number(row.id)));resourceId=assigned.find(id=>activeIds.has(id))||null;if(!resourceId)return sendError(res,400,"The company assigned to this service is no longer available.")}
    const [rows]=await dbPool.execute("SELECT b.starts_at,b.service_id,b.resource_id,DATE_FORMAT(b.starts_at,'%Y-%m-%d') AS legacy_date,DATE_FORMAT(b.starts_at,'%H:%i') AS legacy_time,b.booking_dates_json,s.duration_minutes,s.booking_mode,s.buffer_minutes FROM bookings b JOIN services s ON s.id=b.service_id WHERE b.status IN ('requested','confirmed')");
    const addDays=(value,days)=>new Date(Date.parse(value+"T00:00:00Z")+days*86400000).toISOString().slice(0,10);
    const durationDays=service.booking_mode==="daily"?Math.max(1,Math.ceil(Number(service.duration_minutes||1440)/1440)):1;
    const settingsRows=await dbPool.execute("SELECT setting_key,setting_value FROM booking_settings WHERE setting_key IN ('timezone','slot_interval_minutes')");
    const settings=Object.fromEntries((settingsRows[0]||[]).map(row=>[row.setting_key,row.setting_value]));
    const interval=Math.min(240,Math.max(5,Number(settings.slot_interval_minutes||30)));
    const toZonedIso=(day,clock,timezone)=>{
      const [year,month,dayOfMonth]=day.split("-").map(Number),[hour,minute]=clock.split(":").map(Number),target=Date.UTC(year,month-1,dayOfMonth,hour,minute);
      let instant=target;
      for(let i=0;i<3;i++){
        const parts=new Intl.DateTimeFormat("en-GB",{timeZone:timezone||"Asia/Kolkata",year:"numeric",month:"2-digit",day:"2-digit",hour:"2-digit",minute:"2-digit",hourCycle:"h23"}).formatToParts(new Date(instant)),values=Object.fromEntries(parts.map(part=>[part.type,part.value]));
        instant+=target-Date.UTC(Number(values.year),Number(values.month)-1,Number(values.day),Number(values.hour),Number(values.minute));
      }
      return new Date(instant);
    };
    const timezone=settings.timezone||"Asia/Kolkata";
    const weekdays=String(service.available_weekdays||"0,1,2,3,4,5,6").split(",").map(Number);
    const clock=value=>value?String(value).slice(0,5):"";
    const open=clock(service.start_time),close=clock(service.end_time);
    const withinBookingWindow=startsAt=>{
      const value=startsAt instanceof Date?startsAt.getTime():new Date(startsAt).getTime();
      return Number.isFinite(value)&&value>=Date.now()+Number(service.min_notice_hours||0)*3600000&&value<=Date.now()+Number(service.max_advance_days||365)*86400000;
    };
    const serviceDateAllowed=(day,time=null)=>{
      const weekday=new Date(day+"T12:00:00Z").getUTCDay();
      if(!weekdays.includes(weekday))return false;
      if(service.booking_mode!=="daily"&&open&&close){
        if(!time)return true;
        const duration=Number(service.duration_minutes||60)+Number(service.buffer_minutes||0);
        const start=Number(time.slice(0,2))*60+Number(time.slice(3));
        const end=Number(close.slice(0,2))*60+Number(close.slice(3));
        if(time<open||time>=close||start+duration>end)return false;
      }
      return true;
    };
    const conflicts=(candidate)=>rows.some(row=>{
      const sameService=Number(row.service_id)===serviceId;
      const sameResource=Boolean(resourceId&&row.resource_id&&Number(resourceId)===Number(row.resource_id));
      if(!sameService&&!sameResource)return false;
      let saved;try{saved=row.booking_dates_json?JSON.parse(row.booking_dates_json):null}catch(_){}
      const slots=Array.isArray(saved)&&saved.length?saved:[{date:row.legacy_date,time:row.legacy_time}];
      return slots.some(slot=>{
        if(!slot?.date)return false;
        const rowDays=row.booking_mode==="daily"?Math.max(1,Math.ceil(Number(row.duration_minutes||1440)/1440)):1;
        const slotEnd=slot.endDate||addDays(slot.date,rowDays);
        if(service.booking_mode==="daily"||row.booking_mode==="daily")return candidate.date<slotEnd&&candidate.endDate>slot.date;
        if(slot.date!==candidate.date||!candidate.startsAt)return false;
        const bookedStart=slot.startsAt?new Date(slot.startsAt).getTime():new Date(slot.date+"T"+(slot.time||"00:00")+":00Z").getTime();
        const currentStart=new Date(candidate.startsAt).getTime();
        if(!Number.isFinite(bookedStart)||!Number.isFinite(currentStart))return false;
        const bookedMinutes=Number(row.duration_minutes||60)+Number(row.buffer_minutes||0),currentMinutes=Number(service.duration_minutes||60)+Number(service.buffer_minutes||0);
        return currentStart<bookedStart+bookedMinutes*60000&&currentStart+currentMinutes*60000>bookedStart;
      });
    });
    const unavailableDates=[];
    if(from&&to){
      for(let cursor=from;cursor<=to;cursor=addDays(cursor,1)){
        if(service.booking_mode==="daily"&&(!serviceDateAllowed(cursor)||!withinBookingWindow(toZonedIso(cursor,"00:00",timezone))||conflicts({date:cursor,endDate:addDays(cursor,durationDays)})))unavailableDates.push(cursor);
      }
    }
    if(date&&startsAtValue&&!Number.isFinite(new Date(startsAtValue).getTime()))return sendError(res,400,"Choose a valid booking time.");
    let isAvailable=true;
    if(date){
      const start=startsAtValue?new Date(startsAtValue):toZonedIso(date,service.booking_mode==="daily"?"00:00":(open||"00:00"),timezone);
      const localTime=startsAtValue?new Intl.DateTimeFormat("en-GB",{timeZone:timezone,hour:"2-digit",minute:"2-digit",hourCycle:"h23"}).format(start):null;
      isAvailable=serviceDateAllowed(date,localTime)&&withinBookingWindow(start)&&!conflicts({date,endDate:addDays(date,durationDays),startsAt:startsAtValue?start:null});
    }
    let availableSlots;
    if(includeSlots&&date&&service.booking_mode!=="daily"){
      availableSlots=[];
      const weekday=new Date(date+"T12:00:00Z").getUTCDay();
      if(weekdays.includes(weekday)&&open&&close){
        const openMinutes=Number(open.slice(0,2))*60+Number(open.slice(3)),closeMinutes=Number(close.slice(0,2))*60+Number(close.slice(3)),needed=Number(service.duration_minutes||60)+Number(service.buffer_minutes||0);
        for(let minute=openMinutes;minute+needed<=closeMinutes&&availableSlots.length<240;minute+=interval){
          const time=String(Math.floor(minute/60)).padStart(2,"0")+":"+String(minute%60).padStart(2,"0"),startsAt=toZonedIso(date,time,settings.timezone);
          availableSlots.push({time,available:withinBookingWindow(startsAt)&&serviceDateAllowed(date,time)&&!conflicts({date,endDate:addDays(date,1),startsAt})});
        }
      }
    }
    return sendJson(res,200,{serviceId,unavailableDates,isAvailable,availableSlots,reason:isAvailable?null:"That date or time is already booked."});
  }

  if (req.method === "POST" && route === "/api/bookings") {
    const session = await requireSession(req, res);
    if (!session) return;
    if (session.user.role !== "customer") return sendError(res,403,"Sign in with a customer account to request a booking.");
    const body = await readJson(req);
    const serviceId = Number(body.serviceId);
    let resourceId = null, resourceName = null;
    const dates = Array.isArray(body.dates) ? [...new Set(body.dates.map(x => cleanText(x, 10)).filter(x => /^[0-9]{4}-[0-9]{2}-[0-9]{2}$/.test(x)))].sort() : [];
    const dateTimes = new Map((Array.isArray(body.dateTimes) ? body.dateTimes : []).filter(x => x && /^[0-9]{4}-[0-9]{2}-[0-9]{2}$/.test(String(x.date)) && typeof x.startsAt === "string").map(x => [x.date, x.startsAt]));
    const time = String(body.time || "09:00");
    const notes = cleanText(body.notes, 1000);
    const fullName = cleanText(body.fullName,160) || cleanText(session.user.name,120);
    const phone = cleanText(body.phone,40);
    const email = cleanText(body.email,254).toLowerCase();
    const address = cleanText(body.address,500);
    const city = cleanText(body.city,120);
    const postalCode = cleanText(body.postalCode,24);
    const requestedExtras = Array.isArray(body.extras) ? body.extras : (Array.isArray(body.extraIds) ? body.extraIds.map(id=>({id,quantity:1})) : []);
    const extraSelections = [...new Map(requestedExtras.map(x=>[Number(x?.id),{id:Number(x?.id),quantity:Number(x?.quantity||1)}]).filter(([id,x])=>Number.isInteger(id)&&id>0&&Number.isInteger(x.quantity)&&x.quantity>0).slice(0,20))].map(([id,x])=>x);
    const extraIds = extraSelections.map(x=>x.id);
    if (!Number.isInteger(serviceId) || serviceId < 1 || !dates.length || dates.length > 31 || !/^([01][0-9]|2[0-3]):[0-5][0-9]$/.test(time)) return sendError(res, 400, "Choose a service, a valid time, and between 1 and 31 booking dates.");
    if (!validEmail(email) || email !== String(session.user.email || "").toLowerCase()) return sendError(res,400,"Enter the email address linked to your customer account.");
    if (!fullName || !phone || !address || !postalCode) return sendError(res,400,"Complete your full name, mobile number, address, and PIN code.");
    const conn = await dbPool.getConnection();
    let locks = [];
    try {
      await conn.beginTransaction();
      const [services] = await conn.execute("SELECT id,name,duration_minutes,price,booking_mode,buffer_minutes,available_weekdays,start_time,end_time,min_notice_hours,max_advance_days,resource_ids FROM services WHERE id=? AND active=1 LIMIT 1", [serviceId]);
      if (!services.length) { await conn.rollback(); return sendError(res, 404, "That service is not available."); }
      const service = services[0];
      if (service.booking_mode === "daily" && dates.length !== 1) { await conn.rollback(); return sendError(res, 400, "Choose one event start date per booking. The event end date is calculated from the service duration."); }
      let assignedResources=[];try{assignedResources=JSON.parse(service.resource_ids||"[]").map(Number)}catch(_){}
      if (assignedResources.length) {
        const marks = assignedResources.map(() => "?").join(",");
        const [activeResources] = await conn.execute("SELECT id,name FROM booking_resources WHERE active=1 AND id IN (" + marks + ")", assignedResources);
        const activeIds = new Set(activeResources.map(row => Number(row.id)));
        resourceId = assignedResources.find(id => activeIds.has(id)) || null;resourceName=activeResources.find(row=>Number(row.id)===Number(resourceId))?.name||null;
        if (!resourceId) { await conn.rollback(); return sendError(res,400,"The company assigned to this service is no longer available. Please contact us."); }
      }
      const durationMinutes = Number(service.duration_minutes);
      const earliest = Date.now() + Number(service.min_notice_hours || 0) * 3600000;
      const latest = Date.now() + Number(service.max_advance_days || 365) * 86400000;
      const addDays = (date, days) => new Date(Date.parse(date + "T00:00:00Z") + days * 86400000).toISOString().slice(0,10);
      const durationDays = service.booking_mode === "daily" ? Math.max(1,Math.ceil(durationMinutes / 1440)) : 1;
      const occurrences = dates.map(date => {
        const startsAt = new Date(dateTimes.get(date) || (date + "T" + (service.booking_mode === "daily" ? "00:00" : time) + ":00Z"));
        return { date, endDate: addDays(date,durationDays), time: service.booking_mode === "daily" ? "00:00" : time, startsAt };
      });
      if (occurrences.some(item => !Number.isFinite(item.startsAt.getTime()) || item.startsAt.getTime() < earliest || item.startsAt.getTime() > latest)) { await conn.rollback(); return sendError(res, 400, "Choose dates within this service’s booking window and notice period."); }
      const weekdays = String(service.available_weekdays || "0,1,2,3,4,5,6").split(",").map(Number);
      if (occurrences.some(item => !weekdays.includes(new Date(item.date + "T12:00:00Z").getUTCDay()))) { await conn.rollback(); return sendError(res, 400, "One or more selected dates are outside this service’s available days."); }
      if (service.booking_mode !== "daily" && service.start_time && service.end_time) {
        const open = String(service.start_time).slice(0,5), close = String(service.end_time).slice(0,5);
        if (occurrences.some(item => item.time < open || item.time >= close || (Number(item.time.slice(0,2))*60 + Number(item.time.slice(3))) + durationMinutes > Number(close.slice(0,2))*60 + Number(close.slice(3)))) { await conn.rollback(); return sendError(res, 400, "Choose a time within the service’s working hours."); }
      }
      const lockDates=[...new Set(occurrences.flatMap(item=>Array.from({length:durationDays},(_,index)=>addDays(item.date,index))))];
      // Serialize booking attempts for the same resource/date, while allowing
      // separate studios/companies to accept bookings for that same date.
      const lockScope = resourceId ? "resource-" + resourceId : "service-" + serviceId;
      const locksNeeded = lockDates.map(date => "booking-" + lockScope + ":" + date).sort();
      for (const lockName of locksNeeded) {
        const [lock] = await conn.execute("SELECT GET_LOCK(?,5) AS acquired", [lockName]);
        if (!lock[0] || Number(lock[0].acquired) !== 1) { await conn.rollback(); return sendError(res, 409, "One of those dates is busy. Please try again."); }
        locks.push(lockName);
      }
      let extras = [];
      if (extraIds.length) {
        const marks = extraIds.map(() => "?").join(",");
        const [found] = await conn.execute("SELECT id,name,description,price,sale_price,max_quantity,image_url,price_per_day FROM service_extras WHERE service_id=? AND active=1 AND id IN (" + marks + ")", [serviceId,...extraIds]);
        if (found.length !== extraIds.length) { await conn.rollback(); return sendError(res, 400, "One or more selected extras are no longer available for this service."); }
        for(const extra of found){const selection=extraSelections.find(x=>x.id===Number(extra.id)),max=Math.max(1,Number(extra.max_quantity||1)),quantity=Number(selection?.quantity||1);if(quantity>max){await conn.rollback();return sendError(res,400,"The selected quantity for "+extra.name+" exceeds its maximum of "+max+".");}extras.push({...extra,quantity,unitPrice:extra.sale_price===null||extra.sale_price===undefined?Number(extra.price):Number(extra.sale_price)})}
      }
      const slotMinutes = durationMinutes + Number(service.buffer_minutes||0);
      if(service.booking_mode!=="daily"&&service.start_time&&service.end_time){const close=String(service.end_time).slice(0,5),closeMinutes=Number(close.slice(0,2))*60+Number(close.slice(3));if(occurrences.some(item=>Number(item.time.slice(0,2))*60+Number(item.time.slice(3))+slotMinutes>closeMinutes)){await conn.rollback();return sendError(res,400,"The service or buffer extends beyond the service closing time.");}}
      const [existing] = await conn.execute("SELECT b.starts_at,b.service_id,b.resource_id,DATE_FORMAT(b.starts_at,'%Y-%m-%d') AS legacy_date,DATE_FORMAT(b.starts_at,'%H:%i') AS legacy_time,b.booking_dates_json,s.duration_minutes,s.booking_mode,s.buffer_minutes FROM bookings b JOIN services s ON s.id=b.service_id WHERE b.status IN ('requested','confirmed')");
      const conflicts = occurrences.some(candidate => existing.some(row => {
        let saved; try { saved = row.booking_dates_json ? JSON.parse(row.booking_dates_json) : null; } catch (_) {}
        const sameService=Number(row.service_id)===serviceId;
        const sameResource=Boolean(resourceId&&row.resource_id&&Number(resourceId)===Number(row.resource_id));
        if(!sameService&&!sameResource)return false;
        const slots = Array.isArray(saved) && saved.length ? saved : [{date:row.legacy_date,time:row.legacy_time}];
        return slots.some(slot => {
          const rowDays = row.booking_mode === "daily" ? Math.max(1,Math.ceil(Number(row.duration_minutes||1440)/1440)) : 1;
          const slotEnd = slot.endDate || addDays(slot.date,rowDays);
          if (service.booking_mode === "daily" || row.booking_mode === "daily") return candidate.date < slotEnd && candidate.endDate > slot.date;
          if (slot.date !== candidate.date) return false;
          const currentStart = candidate.startsAt.getTime();
          const bookedStart = slot.startsAt ? new Date(slot.startsAt).getTime() : new Date(slot.date + "T" + (slot.time || "00:00") + ":00Z").getTime();
          const bookedDuration = Number(row.duration_minutes||60) + Number(row.buffer_minutes||0);
          return currentStart < bookedStart + bookedDuration*60000 && currentStart + slotMinutes*60000 > bookedStart;
        });
      }));
      if (conflicts) { await conn.rollback(); return sendError(res, 409, "One or more selected dates or times are already booked."); }
      const bookingSubtotal = occurrences.reduce((sum, occurrence,index) => sum + Number(service.price || 0) + extras.reduce((extraSum, extra) => extraSum + Number(extra.unitPrice||0) * Number(extra.quantity||1) * (Number(extra.price_per_day) ? durationDays : (index === 0 ? 1 : 0)), 0), 0);
      let bookingDiscount=0,coupon=null,couponCode=cleanText(body.couponCode,80).toUpperCase();
      if(couponCode){
        const [[couponSetting]]=await conn.execute("SELECT setting_value FROM store_settings WHERE setting_key='coupon_enabled' LIMIT 1");if(couponSetting?.setting_value==="0"){await conn.rollback();return sendError(res,400,"Coupons are not available at checkout.")}
        const [[foundCoupon]]=await conn.execute("SELECT * FROM coupons WHERE code=? AND active=1 LIMIT 1 FOR UPDATE",[couponCode]);
        if(!foundCoupon){await conn.rollback();return sendError(res,400,"That coupon is no longer valid.")}
        coupon=foundCoupon;
        if(!couponAllowsContext(coupon,"bookings")){await conn.rollback();return sendError(res,400,"This coupon is not valid for bookings.")}
        if(coupon.expires_at&&new Date(coupon.expires_at).getTime()<Date.now()){await conn.rollback();return sendError(res,400,"That coupon has expired.")}
        if(coupon.usage_limit!==null&&Number(coupon.used_count)>=Number(coupon.usage_limit)){await conn.rollback();return sendError(res,400,"That coupon has reached its usage limit.")}
        if(bookingSubtotal<Number(coupon.minimum_amount||0)){await conn.rollback();return sendError(res,400,"Your booking does not meet this coupon’s minimum spend.")}
        const allowedServices=couponIds(coupon.service_ids_json);
        if(allowedServices.length&&!allowedServices.includes(serviceId)){await conn.rollback();return sendError(res,400,"That coupon does not apply to this service.")}
        bookingDiscount=Math.min(bookingSubtotal,Math.round((coupon.discount_type==="percent"?bookingSubtotal*Number(coupon.amount)/100:Number(coupon.amount))*100)/100);
      }
      const bookingTotal=Math.max(0,bookingSubtotal-bookingDiscount);
      const bookingDates = occurrences.map(item => ({date:item.date,endDate:item.endDate,time:item.time,startsAt:item.startsAt.toISOString()}));
      const first = occurrences[0].startsAt.toISOString().slice(0,19).replace("T"," ");
      const [result] = await conn.execute("INSERT INTO bookings (user_id,service_id,starts_at,notes,booking_dates_json,booking_extras_json,total_price,resource_id,customer_full_name,customer_phone,customer_address,customer_city,customer_postal_code,coupon_code,discount_total) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", [session.user.id,serviceId,first,notes,JSON.stringify(bookingDates),JSON.stringify(extras.map(x=>({id:x.id,name:x.name,price:Number(x.price),salePrice:x.sale_price===null?null:Number(x.sale_price),unitPrice:Number(x.unitPrice),quantity:Number(x.quantity),maxQuantity:Number(x.max_quantity),imageUrl:x.image_url||null,durationMinutes:0,pricePerDay:Boolean(Number(x.price_per_day))}))),bookingTotal.toFixed(2),resourceId,fullName,phone,address,city,postalCode,coupon?.code||null,bookingDiscount.toFixed(2)]);
      if(coupon){await conn.execute("INSERT INTO coupon_usage (coupon_id,user_id,order_id,booking_id) VALUES (?,?,NULL,?)",[coupon.id,session.user.id,result.insertId]);await conn.execute("UPDATE coupons SET used_count=used_count+1 WHERE id=?",[coupon.id]);}
      await conn.execute("UPDATE app_users SET name=?,phone=?,address=?,city=?,postal_code=? WHERE id=? AND role='customer'", [fullName,phone,address,city,postalCode,session.user.id]);
      await conn.commit();
const serviceSubtotal=Number((Number(service.price||0)*occurrences.length).toFixed(2)),extrasTotal=Number((bookingTotal-serviceSubtotal).toFixed(2));const bookingEvent={bookingId:Number(result.insertId),status:"requested",createdAt:new Date().toISOString(),currency:"INR",customer:{fullName,email,phone,address,city,postalCode},service:{serviceId:Number(service.id),name:service.name,bookingMode:service.booking_mode,durationMinutes:Number(service.duration_minutes),bufferMinutes:Number(service.buffer_minutes||0),unitPrice:Number(Number(service.price||0).toFixed(2))},provider:{resourceId:resourceId?Number(resourceId):null,name:resourceName},bookingDates:bookingDates.map(slot=>{const daily=service.booking_mode==="daily",endClock=slot.time&&/^\\d{2}:\\d{2}$/.test(slot.time)?(()=>{const parts=slot.time.split(":").map(Number),total=parts[0]*60+parts[1]+durationMinutes;return String(Math.floor(total/60)%24).padStart(2,"0")+":"+String(total%60).padStart(2,"0")})():null,lastDate=daily&&slot.endDate?new Date(Date.parse(slot.endDate+"T00:00:00Z")-86400000).toISOString().slice(0,10):slot.date;return {date:slot.date,endDate:slot.endDate||null,lastDate,time:slot.time,endTime:daily?null:endClock,startsAt:slot.startsAt,endsAt:daily?null:new Date(Date.parse(slot.startsAt)+durationMinutes*60000).toISOString(),durationMinutes:daily?null:durationMinutes,durationDays:daily?durationDays:null,bufferMinutes:daily?0:Number(service.buffer_minutes||0)}}),startsAt:bookingDates.map(slot=>slot.startsAt),extras:extras.map(extra=>{const quantity=Number(extra.quantity||1),unitPrice=Number(extra.unitPrice||0),pricePerDay=Boolean(Number(extra.price_per_day)),lineTotal=unitPrice*quantity*(pricePerDay?durationDays*occurrences.length:1);return {extraId:Number(extra.id),name:extra.name,quantity,unitPrice:Number(unitPrice.toFixed(2)),pricePerDay,lineTotal:Number(lineTotal.toFixed(2))}}),notes,total:Number(bookingTotal.toFixed(2)),subtotal:Number((serviceSubtotal+extrasTotal).toFixed(2)),serviceSubtotal,extrasSubtotal:extrasTotal};bookingEvent.summary=formatBookingWebhookSummary(bookingEvent);enqueueWebhookEvent("booking.created",bookingEvent).catch(error=>console.error("Booking webhook enqueue failed:",error.message));
      // The booking is committed; release its availability locks before email
      // and calendar integrations so slow external services do not hold slots.
      for (const lockName of locks) { try { await conn.execute("SELECT RELEASE_LOCK(?)", [lockName]); } catch (_) {} }
      locks = [];
      let emailSent = false;
      if (process.env.SMTP_PASS) {
        const bookingItems=[{name:service.name,description:"Service · "+bookingDates.length+" date"+(bookingDates.length===1?"":"s"),quantity:bookingDates.length,amount:receiptMoney(serviceSubtotal)},...extras.map(extra=>({name:extra.name,description:(Number(extra.price_per_day)?"Per day":"Per booking")+(extra.quantity>1?" · quantity "+extra.quantity:""),quantity:extra.quantity,amount:receiptMoney(Number(extra.unitPrice||0)*Number(extra.quantity||1)*(Number(extra.price_per_day)?durationDays*occurrences.length:1))}))];
        const scheduleDetails=bookingDates.map(slot=>["Event date · "+receiptDate(slot.date),service.booking_mode==="daily"?"Full day · "+durationDays+" day"+(durationDays===1?"":"s"):(slot.time||time)]);
        const bookingEmailHtml=receiptEmailHtml(originFor(req),{eyebrow:"BOOKING REQUEST RECEIVED",title:"Your booking request is in",intro:"We received your request. It is awaiting confirmation from the LuMekH team; payment will be arranged separately.",reference:"Booking #"+result.insertId,details:[["Customer",fullName],["Email",email],["Mobile",phone],["Provider",resourceName||"LuMekH"],["Address",address],["City / PIN",[city,postalCode].filter(Boolean).join(" · ")],...scheduleDetails,["Notes",notes],["Coupon",coupon?.code||""]],items:bookingItems,totals:[["Service",receiptMoney(serviceSubtotal)],["Extras",receiptMoney(extras.reduce((sum,extra)=>sum+Number(extra.unitPrice||0)*Number(extra.quantity||1)*(Number(extra.price_per_day)?durationDays*occurrences.length:1),0))],...(bookingDiscount?[["Discount","−"+receiptMoney(bookingDiscount)]]:[]),["Estimated total",receiptMoney(bookingTotal)]],note:"This is a booking request, not a confirmed appointment. We will contact you to confirm availability and next steps."});
        try { emailSent = await sendMail(email,"LuMekH™ booking request received · #"+result.insertId,bookingEmailHtml); }
        catch (mailError) { console.error("Booking receipt email failed:", mailError.message); }
        await sendAdminActivityEmail("New LuMekH booking · #"+result.insertId,bookingEmailHtml);
      }
      const calendarSynced = await syncGoogleBooking(resourceId, result.insertId, service, bookingDates, extras, {name:fullName,phone,email});
      return sendJson(res, 201, { message: "Booking request saved for " + bookingDates.length + (bookingDates.length === 1 ? " date." : " dates.") + (emailSent ? " A confirmation email was sent." : ""), bookingId: result.insertId, subtotal:bookingSubtotal,discount:bookingDiscount,totalPrice: bookingTotal, emailSent, calendarSynced });
    } catch (error) {
      await conn.rollback();
      throw error;
    } finally {
      for (const lockName of locks) { try { await conn.execute("SELECT RELEASE_LOCK(?)", [lockName]); } catch (_) {} }
      conn.release();
    }
  }

  const cancelBookingMatch = route.match(new RegExp("^/api/bookings/([0-9]+)/cancel$"));
  if (req.method === "POST" && cancelBookingMatch) {
    const session=await requireSession(req,res);if(!session)return;
    if(session.user.role!=="customer")return sendError(res,403,"Only customer accounts can cancel their own bookings.");
    const [settingsRows]=await dbPool.query("SELECT setting_key,setting_value FROM booking_settings");
    const settings=Object.fromEntries(settingsRows.map(row=>[row.setting_key,row.setting_value]));
    if(settings.customer_can_cancel==="0")return sendError(res,403,"Online booking cancellation is disabled. Contact us for help.");
    const id=Number(cancelBookingMatch[1]),[[booking]]=await dbPool.execute("SELECT b.id,b.status,b.starts_at,s.name AS service_name FROM bookings b LEFT JOIN services s ON s.id=b.service_id WHERE b.id=? AND b.user_id=? LIMIT 1",[id,session.user.id]);
    if(!booking)return sendError(res,404,"Booking not found.");
    if(!["requested","confirmed"].includes(booking.status))return sendError(res,409,"This booking can no longer be cancelled online.");
    const notice=Number(settings.cancellation_notice_hours||24)*3600000;
    if(new Date(booking.starts_at).getTime()-Date.now()<notice)return sendError(res,400,"This booking is inside the cancellation notice window. Contact us for help.");
    await dbPool.execute("UPDATE bookings SET status='cancelled' WHERE id=? AND user_id=?",[id,session.user.id]);
    const cancellationHtml=receiptEmailHtml(publicOrigin,{eyebrow:"BOOKING UPDATE",title:"Your booking was cancelled",intro:"Your booking has been cancelled as requested.",reference:"Booking #"+id,details:[["Service",booking.service_name||"LuMekH service"],["Date",String(booking.starts_at||"").slice(0,10)],["Status","Cancelled"]],note:"If this cancellation was unexpected, contact our team."});
    const emailSent=await sendCustomerNotificationEmail(session.user.email,"LuMekH™ booking cancelled · #"+id,cancellationHtml);
    buildWebhookTestData("booking.created",id).then(data=>{delete data.test;data.updatedAt=new Date().toISOString();data.changes=[{field:"status",from:booking.status,to:"cancelled"}];data.summary=formatBookingWebhookSummary(data);return enqueueWebhookEvent("booking.updated",data)}).catch(error=>console.error("Booking update webhook enqueue failed:",error.message));
    return sendJson(res,200,{message:"Booking cancelled."+(emailSent?" A confirmation email was sent.":""),emailSent});
  }

  if (req.method === "POST" && route === "/api/orders") {
    const session = await requireSession(req, res);
    if (!session) return;
    const body = await readJson(req);
    const items = Array.isArray(body.items) ? body.items.slice(0, 30) : [];
    const fullName = cleanText(body.fullName, 160) || session.user.name;
    const phone = cleanText(body.phone, 40);
    const email = cleanText(body.email, 254).toLowerCase();
    const address = cleanText(body.address, 500);
    const city = cleanText(body.city, 120) || "";
    const postalCode = cleanText(body.postalCode, 24);
    if (!validEmail(email) || email !== String(session.user.email || "").toLowerCase()) return sendError(res, 400, "Enter the email address linked to your customer account.");
    if (!items.length) return sendError(res, 400, "Add at least one item to your basket.");
    const conn = await dbPool.getConnection();
    try {
      await conn.beginTransaction();
      let total = 0;
      const lines = [];
      let requiresShipping = false;
      for (const item of items) {
        const productId = Number(item.productId);
        const quantity = Number(item.quantity);
        if (!Number.isInteger(productId) || productId < 1 || !Number.isInteger(quantity) || quantity < 1 || quantity > 25) { await conn.rollback(); return sendError(res, 400, "One of the basket items is not valid."); }
        const [found] = await conn.execute("SELECT id,name,price,sale_price,stock,image_url,sku,product_type FROM products WHERE id=? AND active=1 LIMIT 1 FOR UPDATE", [productId]);
        if (!found.length) { await conn.rollback(); return sendError(res, 409, "A product in your basket is no longer available."); }
        const product = found[0], type = product.product_type || "simple";
        let variant = null;
        if (type === "variable") {
          const variantId = Number(item.variantId);
          if (!Number.isInteger(variantId) || variantId < 1) { await conn.rollback(); return sendError(res, 400, "Choose a variation for " + product.name + "."); }
          const [variants] = await conn.execute("SELECT id,name,sku,price,sale_price,image_url,stock FROM product_variants WHERE id=? AND product_id=? AND active=1 LIMIT 1 FOR UPDATE", [variantId,productId]);
          if (!variants.length) { await conn.rollback(); return sendError(res, 409, "That product option is no longer available."); }
          variant = variants[0];
        }
        const unitPrice = variant ? Number(variant.sale_price !== null ? variant.sale_price : variant.price) : Number(product.sale_price !== null ? product.sale_price : product.price);
        const stock = variant && variant.stock !== null ? variant.stock : product.stock;
        if (stock !== null && Number(stock) < quantity) { await conn.rollback(); return sendError(res, 409, product.name + (variant ? " · " + variant.name : "") + " has limited stock. Update your basket and try again."); }
        if (type !== "digital") requiresShipping = true;
        total += unitPrice * quantity;
        lines.push({id:product.id,name:product.name,displayName:product.name+(variant?" · "+variant.name:""),price:unitPrice,quantity,stock,type,variantId:variant?variant.id:null,sku:variant?variant.sku:product.sku,imageUrl:variant?.image_url||product.image_url});
      }
      if (!fullName || !phone || !address || !postalCode) { await conn.rollback(); return sendError(res, 400, "Complete your full name, mobile number, address, and PIN code."); }
      const subtotal=total,couponCode=cleanText(body.couponCode,80).toUpperCase();let discount=0,coupon=null;
      if(couponCode){const [[couponSetting]]=await conn.execute("SELECT setting_value FROM store_settings WHERE setting_key='coupon_enabled' LIMIT 1");if(couponSetting?.setting_value==="0"){await conn.rollback();return sendError(res,400,"Coupons are not available at checkout.")}const [[foundCoupon]]=await conn.execute("SELECT * FROM coupons WHERE code=? AND active=1 LIMIT 1 FOR UPDATE",[couponCode]);if(!foundCoupon){await conn.rollback();return sendError(res,400,"That coupon is no longer valid.")}coupon=foundCoupon;if(!couponAllowsContext(coupon,"products")){await conn.rollback();return sendError(res,400,"This coupon is not valid for products.")}if(coupon.expires_at&&new Date(coupon.expires_at).getTime()<Date.now()){await conn.rollback();return sendError(res,400,"That coupon has expired.")}if(coupon.usage_limit!==null&&Number(coupon.used_count)>=Number(coupon.usage_limit)){await conn.rollback();return sendError(res,400,"That coupon has reached its usage limit.")}if(subtotal<Number(coupon.minimum_amount||0)){await conn.rollback();return sendError(res,400,"Your basket does not meet this coupon’s minimum spend.")}const eligible=lines.filter(line=>!couponIds(coupon.product_ids_json).length||couponIds(coupon.product_ids_json).includes(Number(line.id))).reduce((sum,line)=>sum+line.price*line.quantity,0);if(eligible<=0){await conn.rollback();return sendError(res,400,"That coupon does not apply to the products in your basket.")}discount=Math.min(eligible,Math.round((coupon.discount_type==="percent"?eligible*Number(coupon.amount)/100:Number(coupon.amount))*100)/100);total=Math.max(0,subtotal-discount)}
      const [order] = await conn.execute("INSERT INTO orders (user_id,total,full_name,phone,address,city,postal_code,subtotal,discount_total,coupon_code) VALUES (?,?,?,?,?,?,?,?,?,?)", [session.user.id,total,fullName,phone,address,city,postalCode,subtotal,discount,coupon?.code||null]);
      if(coupon){await conn.execute("INSERT INTO coupon_usage (coupon_id,user_id,order_id,booking_id) VALUES (?,?,?,NULL)",[coupon.id,session.user.id,order.insertId]);await conn.execute("UPDATE coupons SET used_count=used_count+1 WHERE id=?",[coupon.id]);}
      await conn.execute("UPDATE app_users SET name=?,phone=?,address=?,city=?,postal_code=? WHERE id=? AND role='customer'", [fullName,phone,address,city,postalCode,session.user.id]);
      for (const line of lines) {
        const lineTotal = line.price * line.quantity;
        await conn.execute("INSERT INTO order_items (order_id,product_id,product_name,quantity,unit_price,variant_id,sku,image_url,line_total) VALUES (?,?,?,?,?,?,?,?,?)", [order.insertId,line.id,line.displayName,line.quantity,line.price,line.variantId,line.sku,line.imageUrl,lineTotal]);
        if (line.stock !== null) {
          if (line.variantId) await conn.execute("UPDATE product_variants SET stock=stock-? WHERE id=? AND stock IS NOT NULL",[line.quantity,line.variantId]);
          else await conn.execute("UPDATE products SET stock=stock-? WHERE id=? AND stock IS NOT NULL",[line.quantity,line.id]);
        }
      }
      await conn.commit();
const orderEvent={orderId:Number(order.insertId),status:"new",createdAt:new Date().toISOString(),currency:"INR",customer:{fullName,email,phone,address,city,postalCode},items:lines.map(line=>({productId:Number(line.id),variantId:line.variantId?Number(line.variantId):null,name:line.displayName,sku:line.sku||null,imageUrl:line.imageUrl||null,productType:line.type,quantity:Number(line.quantity),unitPrice:Number(line.price.toFixed(2)),lineTotal:Number((line.price*line.quantity).toFixed(2))})),subtotal:Number(total.toFixed(2)),shippingTotal:0,taxTotal:0,total:Number(total.toFixed(2))};orderEvent.summary=formatOrderWebhookSummary(orderEvent);enqueueWebhookEvent("order.created",orderEvent).catch(error=>console.error("Order webhook enqueue failed:",error.message));
      let emailSent = false;
      if (process.env.SMTP_PASS) {
        const orderEmailHtml=receiptEmailHtml(originFor(req),{eyebrow:"ORDER REQUEST RECEIVED",title:"Your order request is in",intro:"We received your order request. Our team will contact you to confirm the next steps; payment will be arranged separately.",reference:"Order #"+order.insertId,details:[["Customer",fullName],["Email",email],["Mobile",phone],["Delivery address",address],["City / PIN",[city,postalCode].filter(Boolean).join(" · ")],["Coupon",coupon?.code||""]],items:lines.map(line=>({name:line.displayName,description:line.sku?"SKU · "+line.sku:"",quantity:line.quantity,amount:receiptMoney(line.price*line.quantity)})),totals:[["Subtotal",receiptMoney(subtotal)],...(discount?[["Discount","−"+receiptMoney(discount)]]:[]),["Order total",receiptMoney(total)]],note:"Your products are prepared after an order is received. Shipping timing and charges depend on your delivery location and courier partner."});
        try { emailSent = await sendMail(email,"LuMekH™ order received · #"+order.insertId,orderEmailHtml); }
        catch (mailError) { console.error("Order receipt email failed:", mailError.message); }
        await sendAdminActivityEmail("New LuMekH order · #"+order.insertId,orderEmailHtml);
      }
      return sendJson(res,201,{message:"Order request saved. Payment will be confirmed separately.",orderId:order.insertId,total,emailSent});
    } catch (error) {
      await conn.rollback();
      throw error;
    } finally { conn.release(); }
  }

  if (req.method === "PUT" && route === "/api/account/profile") {
    const session = await requireSession(req, res, ["customer"]);
    if (!session) return;
    const body = await readJson(req);
    const name = cleanText(body.name, 120);
    const phone = cleanText(body.phone, 40);
    const address = cleanText(body.address, 500);
    const city = cleanText(body.city, 120);
    const postalCode = cleanText(body.postalCode, 24);
    if (!name) return sendError(res, 400, "Enter your full name.");
    const [[previousProfile]]=await dbPool.execute("SELECT id,name,email,phone,address,city,postal_code,email_verified,created_at FROM app_users WHERE id=? AND role='customer' LIMIT 1",[session.user.id]);
    if(!previousProfile)return sendError(res,404,"Customer account not found.");
    await dbPool.execute("UPDATE app_users SET name=?,phone=?,address=?,city=?,postal_code=? WHERE id=? AND role='customer'", [name,phone,address,city,postalCode,session.user.id]);
    const changedFields=[["name",previousProfile.name,name],["phone",previousProfile.phone,phone],["address",previousProfile.address,address],["city",previousProfile.city,city],["postalCode",previousProfile.postal_code,postalCode]].filter(([field,from,to])=>String(from||"")!==String(to||"")).map(([field])=>field);
    if(changedFields.length){const customerEvent={customerId:Number(previousProfile.id),status:"updated",registeredAt:new Date(previousProfile.created_at).toISOString(),updatedAt:new Date().toISOString(),changedFields,customer:{fullName:name,email:previousProfile.email,phone,address,city,postalCode,emailVerified:Boolean(previousProfile.email_verified)}};customerEvent.summary=formatCustomerWebhookSummary(customerEvent);enqueueWebhookEvent("customer.updated",customerEvent).catch(error=>console.error("Customer update webhook enqueue failed:",error.message))}
    return sendJson(res, 200, { message: "Your profile has been saved.", user: { ...session.user, name, phone, address, city, postalCode } });
  }

  if (req.method === "GET" && route === "/api/account") {
    const session = await getSession(req);
    if (!session) return sendError(res, 401, "Please sign in to view your account.");
    if (!dbReady) return sendError(res, 503, "Your account data is being prepared.");
    const [[profile]] = await dbPool.execute("SELECT id,name,email,role,email_verified AS emailVerified,phone,address,city,postal_code AS postalCode FROM app_users WHERE id=? LIMIT 1", [session.user.id]);
    const [orders] = await dbPool.execute("SELECT id,total,status,payment_method,payment_status,created_at FROM orders WHERE user_id=? ORDER BY created_at DESC LIMIT 100", [session.user.id]);
    const [bookings] = await dbPool.execute("SELECT b.id,b.starts_at,b.booking_dates_json,b.booking_extras_json,b.total_price,b.status,b.payment_method,b.payment_status,b.notes,s.name AS service_name,s.duration_minutes,s.booking_mode,r.name AS resource_name,r.resource_type FROM bookings b JOIN services s ON s.id=b.service_id LEFT JOIN booking_resources r ON r.id=b.resource_id WHERE b.user_id=? ORDER BY b.starts_at DESC LIMIT 100", [session.user.id]);
    const [downloads] = await dbPool.execute("SELECT o.id AS order_id,p.id AS product_id,p.name AS product_name FROM orders o JOIN order_items oi ON oi.order_id=o.id JOIN products p ON p.id=oi.product_id WHERE o.user_id=? AND p.product_type='digital' AND (o.status='completed' OR o.payment_status='paid') ORDER BY o.created_at DESC", [session.user.id]);
    return sendJson(res, 200, { user: profile || session.user, orders, bookings, downloads });
  }

  if (route.startsWith("/api/admin/")) {
    const session = await getSession(req);
    if (!session) return sendError(res, 401, "Please sign in.");
    if (session.user.role !== "admin") return sendError(res, 403, "CRM Admin access is required.");
    if (!dbReady) return sendError(res, 503, "CRM data is being prepared.");
    if (req.method !== "GET" && !safeEqual(String(req.headers["x-csrf-token"] || ""), session.csrfToken)) return sendError(res, 403, "Please refresh the page and try again.");

    if (req.method === "GET" && route === "/api/admin/integrations") {
      const [[keyCounts]]=await dbPool.execute("SELECT COUNT(*) AS total,SUM(active=1) AS active FROM mcp_api_keys");
      const [keys]=await dbPool.execute("SELECT id,name,active,last_used_at,created_at FROM mcp_api_keys ORDER BY created_at DESC LIMIT 100");
      const [endpoints]=await dbPool.execute("SELECT e.id,e.name,e.endpoint_url,e.events_json,e.active,e.created_at,(SELECT d.status FROM webhook_deliveries d WHERE d.endpoint_id=e.id ORDER BY d.created_at DESC LIMIT 1) AS last_status,(SELECT d.created_at FROM webhook_deliveries d WHERE d.endpoint_id=e.id ORDER BY d.created_at DESC LIMIT 1) AS last_delivery_at, (SELECT d.response_status FROM webhook_deliveries d WHERE d.endpoint_id=e.id ORDER BY d.created_at DESC LIMIT 1) AS last_response_status,(SELECT d.attempts FROM webhook_deliveries d WHERE d.endpoint_id=e.id ORDER BY d.created_at DESC LIMIT 1) AS last_attempts FROM webhook_endpoints e ORDER BY e.created_at DESC LIMIT 100");
      for(const endpoint of endpoints){try{endpoint.events=JSON.parse(endpoint.events_json||"[]")}catch(_){endpoint.events=[]}delete endpoint.events_json;endpoint.url=endpoint.endpoint_url;delete endpoint.endpoint_url}
      const [deliveries]=await dbPool.execute("SELECT d.id,d.endpoint_id,e.name AS endpoint_name,d.event_type,d.status,d.attempts,d.response_status,d.created_at,d.delivered_at FROM webhook_deliveries d JOIN webhook_endpoints e ON e.id=d.endpoint_id ORDER BY d.created_at DESC LIMIT 100");
      return sendJson(res,200,{mcp:{endpoint:"/mcp",keys,activeKeys:Number(keyCounts.active||0),totalKeys:Number(keyCounts.total||0)},webhooks:{supportedEvents:WEBHOOK_EVENTS,endpoints,deliveries}});
    }
    if(req.method==="POST"&&route==="/api/admin/integrations/mcp-keys"){
      const body=await readJson(req),name=cleanText(body.name,100);
      if(name.length<2)return sendError(res,400,"Enter a name for this MCP connection.");
      const [[counts]]=await dbPool.execute("SELECT SUM(active=1) AS active FROM mcp_api_keys");
      if(Number(counts.active||0)>=10)return sendError(res,409,"Revoke an unused MCP key before creating another.");
      const key=createApiKey();await dbPool.execute("INSERT INTO mcp_api_keys (name,token_hash) VALUES (?,?)",[name,hashApiKey(key)]);
      return sendJson(res,201,{message:"MCP API key created. Copy it now; it will not be shown again.",key,endpoint:"/mcp"});
    }
    const mcpKeyMatch=route.match(/^\/api\/admin\/integrations\/mcp-keys\/(\d+)$/);
    if(req.method==="DELETE"&&mcpKeyMatch){const [result]=await dbPool.execute("UPDATE mcp_api_keys SET active=0 WHERE id=? AND active=1",[Number(mcpKeyMatch[1])]);return result.affectedRows?sendJson(res,200,{message:"MCP key revoked."}):sendError(res,404,"That active MCP key was not found.")}
    if(req.method==="POST"&&route==="/api/admin/integrations/webhooks"){
      const body=await readJson(req),name=cleanText(body.name,100),url=cleanText(body.url,2048);
      if(name.length<2)return sendError(res,400,"Enter a name for this webhook.");
      let events;try{events=validateWebhookEvents(body.events)}catch(error){return sendError(res,400,error.message)}
      try{await verifyWebhookDestination(url)}catch(error){return sendError(res,400,error.message)}
      const [[counts]]=await dbPool.execute("SELECT COUNT(*) AS total FROM webhook_endpoints");
      if(Number(counts.total)>=20)return sendError(res,409,"The webhook endpoint limit has been reached.");
      const secret="whsec_"+randomBytes(32).toString("base64url");
      const [result]=await dbPool.execute("INSERT INTO webhook_endpoints (name,endpoint_url,events_json,secret_enc) VALUES (?,?,?,?)",[name,new URL(url).toString(),JSON.stringify(events),encryptGoogleToken(secret)]);
      return sendJson(res,201,{message:"Webhook added. Copy the signing secret now; it will not be shown again.",webhook:{id:result.insertId,name,url:new URL(url).toString(),events,active:true},secret});
    }
    if(req.method==="GET"&&route==="/api/admin/integrations/webhooks/records"){
      const eventType=String(url.searchParams.get("eventType")||"");
      if(!WEBHOOK_EVENTS.includes(eventType))return sendError(res,400,"Choose a supported webhook event.");
      let records=[];
      if(eventType==="order.created"){
        const [rows]=await dbPool.execute("SELECT o.id,o.status,o.full_name,o.created_at,o.total,u.name AS account_name FROM orders o JOIN app_users u ON u.id=o.user_id ORDER BY o.created_at DESC LIMIT 100");
        records=rows.map(row=>({id:Number(row.id),label:"#"+row.id+" · "+(row.full_name||row.account_name||"Customer")+" · "+row.status+" · "+new Date(row.created_at).toLocaleDateString("en-IN",{timeZone:"Asia/Kolkata"})+" · "+webhookMoney(row.total)}));
      }else if(eventType==="booking.created"){
        const [rows]=await dbPool.execute("SELECT b.id,b.status,b.customer_full_name,b.starts_at,b.total_price,COALESCE(NULLIF(s.name,''),'Service') AS service_name,COALESCE(NULLIF(b.customer_full_name,''),u.name) AS account_name FROM bookings b JOIN app_users u ON u.id=b.user_id JOIN services s ON s.id=b.service_id ORDER BY b.created_at DESC LIMIT 100");
        records=rows.map(row=>({id:Number(row.id),label:"#"+row.id+" · "+row.service_name+" · "+(row.customer_full_name||row.account_name||"Customer")+" · "+row.status+" · "+new Date(row.starts_at).toLocaleDateString("en-IN",{timeZone:"Asia/Kolkata"})+" · "+webhookMoney(row.total_price)}));
      }else{
        const [rows]=await dbPool.execute("SELECT id,name,email,created_at FROM app_users WHERE role='customer' AND is_deleted=0 AND email_verified=1 ORDER BY created_at DESC LIMIT 100");
        records=rows.map(row=>({id:Number(row.id),label:(row.name||"Customer")+" · "+row.email+" · registered "+new Date(row.created_at).toLocaleDateString("en-IN",{timeZone:"Asia/Kolkata"})}));
      }
      return sendJson(res,200,{eventType,records});
    }
    const webhookRoute=route.match(/^\/api\/admin\/integrations\/webhooks\/(\d+)(?:\/(rotate|test))?$/);
    if(webhookRoute&&req.method==="DELETE"&&!webhookRoute[2]){const [result]=await dbPool.execute("DELETE FROM webhook_endpoints WHERE id=?",[Number(webhookRoute[1])]);return result.affectedRows?sendJson(res,200,{message:"Webhook deleted. Its delivery history was also removed."}):sendError(res,404,"Webhook endpoint not found.");}
    if(webhookRoute&&webhookRoute[2]==="test"&&req.method==="POST"){
      const body=await readJson(req),eventType=String(body.eventType||""),recordId=Number(body.recordId);
      if(!WEBHOOK_EVENTS.includes(eventType))return sendError(res,400,"Choose an existing order, booking, or customer to test.");
      const [[endpoint]]=await dbPool.execute("SELECT id,name,endpoint_url,secret_enc,events_json FROM webhook_endpoints WHERE id=? AND active=1 LIMIT 1",[Number(webhookRoute[1])]);
      if(!endpoint)return sendError(res,404,"Enable this webhook before sending a test.");
      let subscribedEvents=[];try{subscribedEvents=JSON.parse(endpoint.events_json||"[]")}catch(_){}
      if(!isWebhookEventSubscribed(subscribedEvents,eventType))return sendError(res,400,"This endpoint is not subscribed to "+eventType+". Edit it to enable this event first.");
      let data;try{data=await buildWebhookTestData(eventType,recordId)}catch(error){return sendError(res,Number(error.statusCode)||500,error.message||"Could not load that existing record.")}
      const payload={id:randomBytes(16).toString("hex"),type:eventType,createdAt:new Date().toISOString(),test:true,data},[result]=await dbPool.execute("INSERT INTO webhook_deliveries (endpoint_id,event_type,payload_json,status,attempts,next_attempt_at) VALUES (?,?,?,'delivering',1,UTC_TIMESTAMP())",[endpoint.id,eventType,JSON.stringify(payload)]),deliveryId=result.insertId;
      try{
        const status=await postWebhook(endpoint.endpoint_url,decryptGoogleToken(endpoint.secret_enc),eventType,String(deliveryId),payload);
        if(status<200||status>=300){await dbPool.execute("UPDATE webhook_deliveries SET status='failed',response_status=? WHERE id=?",[status,deliveryId]);return sendError(res,502,"Test delivery failed: endpoint returned HTTP "+status+". Check n8n is listening on this exact Test URL.")}
        await dbPool.execute("UPDATE webhook_deliveries SET status='delivered',response_status=?,delivered_at=UTC_TIMESTAMP() WHERE id=?",[status,deliveryId]);
        return sendJson(res,200,{message:"Test sent using existing "+eventType.replace(".created","").replace("customer.registered","customer")+" #"+recordId+" (HTTP "+status+"). Check n8n output.",deliveryId,responseStatus:status,eventType,recordId});
      }catch(error){
        const status=Number(error.statusCode)||null;await dbPool.execute("UPDATE webhook_deliveries SET status='failed',response_status=? WHERE id=?",[status,deliveryId]);const detail=status?"HTTP "+status:String(error.message||"Network error");return sendError(res,502,"Test delivery failed: "+detail+". Check the endpoint URL and n8n listener.");
      }
    }
    if(webhookRoute&&req.method==="PATCH"&&!webhookRoute[2]){
      const body=await readJson(req),endpointId=Number(webhookRoute[1]);
      if(typeof body.active==="boolean"){
        const [result]=await dbPool.execute("UPDATE webhook_endpoints SET active=? WHERE id=?",[body.active?1:0,endpointId]);
        return result.affectedRows?sendJson(res,200,{message:body.active?"Webhook enabled.":"Webhook paused."}):sendError(res,404,"Webhook endpoint not found.");
      }
      const name=cleanText(body.name,100),destination=cleanText(body.url,2048);
      if(name.length<2)return sendError(res,400,"Enter a name for this webhook.");
      let events;try{events=validateWebhookEvents(body.events)}catch(error){return sendError(res,400,error.message)}
      let normalizedUrl;try{await verifyWebhookDestination(destination);normalizedUrl=new URL(destination).toString()}catch(error){return sendError(res,400,error.message)}
      const [[existing]]=await dbPool.execute("SELECT id FROM webhook_endpoints WHERE id=? LIMIT 1",[endpointId]);
      if(!existing)return sendError(res,404,"Webhook endpoint not found.");
      await dbPool.execute("UPDATE webhook_endpoints SET name=?,endpoint_url=?,events_json=? WHERE id=?",[name,normalizedUrl,JSON.stringify(events),endpointId]);
      return sendJson(res,200,{message:"Webhook endpoint updated.",webhook:{id:endpointId,name,url:normalizedUrl,events}});
    }
    if(webhookRoute&&req.method==="POST"&&webhookRoute[2]){
      const secret="whsec_"+randomBytes(32).toString("base64url"),[result]=await dbPool.execute("UPDATE webhook_endpoints SET secret_enc=? WHERE id=?",[encryptGoogleToken(secret),Number(webhookRoute[1])]);
      return result.affectedRows?sendJson(res,200,{message:"Signing secret rotated. Copy the new secret now; the previous secret is invalid.",secret}):sendError(res,404,"Webhook endpoint not found.");
    }
    const retryDelivery=route.match(/^\/api\/admin\/integrations\/deliveries\/(\d+)\/retry$/);
    if(req.method==="POST"&&retryDelivery){const [result]=await dbPool.execute("UPDATE webhook_deliveries SET status='pending',attempts=0,response_status=NULL,next_attempt_at=UTC_TIMESTAMP() WHERE id=? AND status='failed'",[Number(retryDelivery[1])]);if(!result.affectedRows)return sendError(res,409,"Only failed deliveries can be retried.");processWebhookQueue().catch(error=>console.error("Webhook retry failed:",error.message));return sendJson(res,202,{message:"Webhook delivery queued for retry."})}
    if (req.method === "GET" && route === "/api/admin/coupons") {
      const [rows] = await dbPool.query("SELECT id,code,discount_type,amount,minimum_amount,usage_limit,used_count,expires_at,active,applies_to,product_ids_json,service_ids_json,created_at FROM coupons ORDER BY created_at DESC,id DESC");
      return sendJson(res,200,{coupons:rows.map(row=>({...row,productIds:couponIds(row.product_ids_json),serviceIds:couponIds(row.service_ids_json)}))});
    }
    if ((req.method === "POST" && route === "/api/admin/coupons") || (req.method === "PATCH" && /^\/api\/admin\/coupons\/\d+$/.test(route))) {
      let input;try{input=normalizeCouponInput(await readJson(req))}catch(error){return sendError(res,error.status||400,error.message||"Enter valid coupon details.")}
      if(input.productIds.length){const [[found]]=await dbPool.execute("SELECT COUNT(*) AS total FROM products WHERE id IN ("+input.productIds.map(()=>"?").join(",")+")",input.productIds);if(Number(found.total)!==input.productIds.length)return sendError(res,400,"One or more selected products do not exist.")}
      if(input.serviceIds.length){const [[found]]=await dbPool.execute("SELECT COUNT(*) AS total FROM services WHERE id IN ("+input.serviceIds.map(()=>"?").join(",")+")",input.serviceIds);if(Number(found.total)!==input.serviceIds.length)return sendError(res,400,"One or more selected services do not exist.")}
      const values=[input.code,input.discountType,input.amount,input.minimumAmount,input.usageLimit,input.expiresAt,input.active?1:0,input.appliesTo,input.productIds.length?JSON.stringify(input.productIds):null,input.serviceIds.length?JSON.stringify(input.serviceIds):null];
      try{
        if(req.method==="POST"){
          const [result]=await dbPool.execute("INSERT INTO coupons (code,discount_type,amount,minimum_amount,usage_limit,expires_at,active,applies_to,product_ids_json,service_ids_json) VALUES (?,?,?,?,?,?,?,?,?,?)",values);
          return sendJson(res,201,{message:"Coupon created.",couponId:result.insertId});
        }
        const id=Number(route.split("/").pop()),[[existing]]=await dbPool.execute("SELECT id FROM coupons WHERE id=? LIMIT 1",[id]);if(!existing)return sendError(res,404,"Coupon not found.");
        await dbPool.execute("UPDATE coupons SET code=?,discount_type=?,amount=?,minimum_amount=?,usage_limit=?,expires_at=?,active=?,applies_to=?,product_ids_json=?,service_ids_json=? WHERE id=?",[...values,id]);
        return sendJson(res,200,{message:"Coupon updated.",couponId:id});
      }catch(error){if(error.code==="ER_DUP_ENTRY")return sendError(res,409,"That coupon code already exists.");throw error}
    }
    const couponRoute=route.match(/^\/api\/admin\/coupons\/(\d+)$/);
    if(req.method==="DELETE"&&couponRoute){const id=Number(couponRoute[1]),conn=await dbPool.getConnection();try{await conn.beginTransaction();const [[coupon]]=await conn.execute("SELECT id FROM coupons WHERE id=? FOR UPDATE",[id]);if(!coupon){await conn.rollback();return sendError(res,404,"Coupon not found.")}await conn.execute("DELETE FROM coupon_usage WHERE coupon_id=?",[id]);await conn.execute("DELETE FROM coupons WHERE id=?",[id]);await conn.commit();return sendJson(res,200,{message:"Coupon deleted."})}catch(error){await conn.rollback();throw error}finally{conn.release()}}

    if (req.method === "GET" && route === "/api/admin/summary") {
      const [rows] = await dbPool.query("SELECT (SELECT COUNT(*) FROM app_users WHERE role='customer' AND is_deleted=0) AS customers,(SELECT COUNT(*) FROM products WHERE active=1) AS products,(SELECT COUNT(*) FROM services WHERE active=1) AS services,(SELECT COUNT(*) FROM bookings WHERE status='requested') AS pending_bookings,(SELECT COUNT(*) FROM orders WHERE status='new') AS new_orders");
      return sendJson(res, 200, rows[0]);
    }
    if (req.method === "GET" && route === "/api/admin/customers") {
      const q = "%" + cleanText(url.searchParams.get("q"), 80) + "%";
      const [rows] = await dbPool.execute("SELECT id,name,email,phone,created_at,email_verified FROM app_users WHERE role='customer' AND is_deleted=0 AND (name LIKE ? OR email LIKE ?) ORDER BY created_at DESC LIMIT 200", [q, q]);
      return sendJson(res, 200, { customers: rows });
    }
    const customerAssignmentMatch = route.match(/^\/api\/admin\/customers\/(\d+)\/assignments$/);
    if (req.method === "POST" && customerAssignmentMatch) {
      const customerId = Number(customerAssignmentMatch[1]);
      const body = await readJson(req);
      const type = cleanText(body.type, 20);
      const [[customer]] = await dbPool.execute(
        "SELECT id,name,email,phone,address,city,postal_code FROM app_users WHERE id=? AND role='customer' AND is_deleted=0 LIMIT 1",
        [customerId]
      );
      if (!customer) return sendError(res, 404, "Customer not found.");

      if (type === "product") {
        const productId = Number(body.productId);
        const quantity = Number(body.quantity || 1);
        if (!Number.isInteger(productId) || productId < 1 || !Number.isInteger(quantity) || quantity < 1 || quantity > 25) {
          return sendError(res, 400, "Choose a product and a quantity from 1 to 25.");
        }
        const conn = await dbPool.getConnection();
        try {
          await conn.beginTransaction();
          const [[product]] = await conn.execute(
            "SELECT id,name,price,sale_price,stock,image_url,sku,product_type FROM products WHERE id=? AND active=1 LIMIT 1 FOR UPDATE",
            [productId]
          );
          if (!product) { await conn.rollback(); return sendError(res, 404, "That product is unavailable."); }
          let variant = null;
          if ((product.product_type || "simple") === "variable") {
            const variantId = Number(body.variantId);
            if (!Number.isInteger(variantId) || variantId < 1) { await conn.rollback(); return sendError(res, 400, "Choose a product option."); }
            const [[foundVariant]] = await conn.execute(
              "SELECT id,name,sku,price,sale_price,image_url,stock FROM product_variants WHERE id=? AND product_id=? AND active=1 LIMIT 1 FOR UPDATE",
              [variantId, productId]
            );
            if (!foundVariant) { await conn.rollback(); return sendError(res, 409, "That product option is unavailable."); }
            variant = foundVariant;
          }
          const unitPrice = Number(variant ? (variant.sale_price ?? variant.price) : (product.sale_price ?? product.price));
          const stock = variant && variant.stock !== null ? variant.stock : product.stock;
          if (stock !== null && Number(stock) < quantity) { await conn.rollback(); return sendError(res, 409, "There is not enough stock for that quantity."); }
          const total = Number((unitPrice * quantity).toFixed(2));
          const name = product.name + (variant ? " · " + variant.name : "");
          const note = cleanText(body.note, 1000) || "Assigned by admin. Local payment; no online payment collected.";
          const [order] = await conn.execute(
            "INSERT INTO orders (user_id,total,full_name,phone,address,city,postal_code,subtotal,discount_total,shipping_total,tax_total,payment_method,payment_status,fulfillment_status,shipping_method,customer_note) VALUES (?,?,?,?,?,?,?, ?,0,0,0,'local','pending','unfulfilled','manual',?)",
            [customer.id,total,customer.name,customer.phone||"",customer.address||"",customer.city||"",customer.postal_code||"",total,note]
          );
          await conn.execute(
            "INSERT INTO order_items (order_id,product_id,product_name,quantity,unit_price,variant_id,sku,image_url,line_total) VALUES (?,?,?,?,?,?,?,?,?)",
            [order.insertId,product.id,name,quantity,unitPrice,variant?.id||null,variant?.sku||product.sku||null,variant?.image_url||product.image_url||null,total]
          );
          if (stock !== null) {
            if (variant && variant.stock !== null) await conn.execute("UPDATE product_variants SET stock=stock-? WHERE id=? AND stock IS NOT NULL",[quantity,variant.id]);
            else await conn.execute("UPDATE products SET stock=stock-? WHERE id=? AND stock IS NOT NULL",[quantity,product.id]);
          }
          await conn.commit();
          const emailHtml=receiptEmailHtml(publicOrigin,{eyebrow:"PRODUCT ASSIGNED",title:"An order was added for you",intro:"The LuMekH team assigned this product to your customer account.",reference:"Order #"+order.insertId,details:[["Customer",customer.name],["Payment","Local payment · no online payment"]],items:[{name,quantity,amount:receiptMoney(total)}],totals:[["Order total",receiptMoney(total)]],note:"No online payment was collected. Payment will be arranged locally with LuMekH."});
          const emailSent=await sendCustomerNotificationEmail(customer.email,"LuMekH™ product assigned · #"+order.insertId,emailHtml);
          return sendJson(res,201,{message:"Product assigned. Local payment is pending; no online payment was taken."+(emailSent?" Customer email sent.":" Customer email could not be sent; check SMTP settings."),type:"product",recordId:Number(order.insertId),total,emailSent});
        } catch (error) { await conn.rollback(); throw error; }
        finally { conn.release(); }
      }

      if (type === "service") {
        const serviceId = Number(body.serviceId);
        const date = cleanText(body.date,10);
        const requestedTime = cleanText(body.time,5);
        if (!Number.isInteger(serviceId) || serviceId < 1 || !/^\d{4}-\d{2}-\d{2}$/.test(date) || !/^([01]\d|2[0-3]):[0-5]\d$/.test(requestedTime)) {
          return sendError(res,400,"Choose a service, date, and valid time.");
        }
        const parsedDate = new Date(date+"T00:00:00Z");
        if (!Number.isFinite(parsedDate.getTime()) || parsedDate.toISOString().slice(0,10)!==date) return sendError(res,400,"Enter a valid booking date.");
        const [[service]] = await dbPool.execute(
          "SELECT id,name,duration_minutes,price,booking_mode,resource_ids FROM services WHERE id=? LIMIT 1",
          [serviceId]
        );
        if (!service) return sendError(res,404,"Service not found.");
        const [settingRows] = await dbPool.query("SELECT setting_key,setting_value FROM booking_settings");
        const settings = Object.fromEntries(settingRows.map(row=>[row.setting_key,row.setting_value]));
        const timezone = settings.timezone || "Asia/Kolkata";
        const [year,month,day] = date.split("-").map(Number);
        const [hour,minute] = (service.booking_mode==="daily"?"00:00":requestedTime).split(":").map(Number);
        const targetUtc = Date.UTC(year,month-1,day,hour,minute);
        let instant = targetUtc;
        try {
          for (let i=0;i<4;i++) {
            const parts = new Intl.DateTimeFormat("en-GB",{timeZone:timezone,year:"numeric",month:"2-digit",day:"2-digit",hour:"2-digit",minute:"2-digit",hourCycle:"h23"}).formatToParts(new Date(instant));
            const value = Object.fromEntries(parts.map(part=>[part.type,part.value]));
            const represented = Date.UTC(Number(value.year),Number(value.month)-1,Number(value.day),Number(value.hour),Number(value.minute));
            instant += targetUtc-represented;
          }
        } catch (_) { return sendError(res,400,"The booking time zone is invalid."); }
        const startsAt = new Date(instant);
        const durationDays = service.booking_mode==="daily" ? Math.max(1,Math.ceil(Number(service.duration_minutes||1440)/1440)) : 1;
        const endDate = new Date(Date.UTC(year,month-1,day+durationDays)).toISOString().slice(0,10);
        const resourceIds = (()=>{try{return JSON.parse(service.resource_ids||"[]").map(Number).filter(Number.isInteger)}catch(_){return[]}})();
        let resourceId = null;
        if (resourceIds.length) {
          const marks = resourceIds.map(()=>"?").join(",");
          const [resources] = await dbPool.execute("SELECT id FROM booking_resources WHERE active=1 AND id IN ("+marks+")",resourceIds);
          resourceId = resourceIds.find(id=>resources.some(resource=>Number(resource.id)===id))||null;
        }
        const notes = cleanText(body.note,1000) || "Assigned by admin. Local payment; no online payment collected.";
        const connection = await dbPool.getConnection();
        try {
          await connection.beginTransaction();
          const [result] = await connection.execute(
            "INSERT INTO bookings (user_id,service_id,starts_at,status,notes,booking_dates_json,booking_extras_json,total_price,resource_id,customer_full_name,customer_phone,customer_address,customer_city,customer_postal_code,coupon_code,discount_total,payment_method,payment_status) VALUES (?,?,?,'confirmed',?,?,'[]',?, ?,?,?,?,?,?,NULL,0,'local','pending')",
            [customer.id,service.id,startsAt.toISOString().slice(0,19).replace("T"," "),notes,JSON.stringify([{date,endDate,time:service.booking_mode==="daily"?"00:00":requestedTime,startsAt:startsAt.toISOString()}]),Number(service.price||0),resourceId,customer.name,customer.phone||"",customer.address||"",customer.city||"",customer.postal_code||""]
          );
          await connection.commit();
          const emailHtml=receiptEmailHtml(publicOrigin,{eyebrow:"SERVICE BOOKING",title:"Your booking is confirmed",intro:"The LuMekH team scheduled this service for you.",reference:"Booking #"+result.insertId,details:[["Service",service.name],["Date",date],["Time",service.booking_mode==="daily"?"All day":requestedTime],["Status","Confirmed"],["Payment","Local payment · no online payment"]],totals:[["Booking total",receiptMoney(Number(service.price||0))]],note:"No online payment was collected. Payment will be arranged locally with LuMekH."});
          const emailSent=await sendCustomerNotificationEmail(customer.email,"LuMekH™ service booking confirmed · #"+result.insertId,emailHtml);
          return sendJson(res,201,{message:"Service assigned and booking confirmed. Local payment is pending."+(emailSent?" Customer email sent.":" Customer email could not be sent; check SMTP settings."),type:"service",recordId:Number(result.insertId),total:Number(service.price||0),emailSent});
        } catch (error) { await connection.rollback(); throw error; }
        finally { connection.release(); }
      }
      return sendError(res,400,"Choose a product or service to assign.");
    }

    const customerMatch = route.match(/^\/api\/admin\/customers\/(\d+)$/);
    if (customerMatch && req.method === "PATCH") {
      const id = Number(customerMatch[1]);
      const body = await readJson(req);
      const hasEmail = Object.prototype.hasOwnProperty.call(body, "email");
      const hasPhone = Object.prototype.hasOwnProperty.call(body, "phone");
      if (!hasEmail && !hasPhone) return sendError(res, 400, "Provide an email address or mobile number to update.");
      const email = hasEmail ? cleanText(body.email, 254).toLowerCase() : "";
      const phone = hasPhone ? cleanText(body.phone, 40) : "";
      if (hasEmail && !validEmail(email)) return sendError(res, 400, "Enter a valid customer email address.");
      if (hasPhone && !validPhone(phone)) return sendError(res, 400, "Enter a valid mobile number with 10 to 15 digits.");
      const [[customer]] = await dbPool.execute("SELECT id,name,email,phone,address,city,postal_code,email_verified,created_at FROM app_users WHERE id=? AND role='customer' AND is_deleted=0 LIMIT 1", [id]);
      if (!customer) return sendError(res, 404, "Customer not found.");
      if (hasEmail) {
        const [[duplicate]] = await dbPool.execute("SELECT id FROM app_users WHERE email=? AND id<>? LIMIT 1", [email, id]);
        if (duplicate) return sendError(res, 409, "That email is already used by another account.");
      }
      const updates = [];
      const values = [];
      if (hasEmail) { updates.push("email=?", "email_verified=1"); values.push(email); }
      if (hasPhone) { updates.push("phone=?"); values.push(phone); }
      values.push(id);
      const conn = await dbPool.getConnection();
      try {
        await conn.beginTransaction();
        await conn.execute("UPDATE app_users SET " + updates.join(",") + " WHERE id=? AND role='customer' AND is_deleted=0", values);
        if (hasEmail) {
          await conn.execute("DELETE FROM app_sessions WHERE user_id=?", [id]);
          await conn.execute("DELETE FROM email_tokens WHERE user_id=?", [id]);
        }
        await conn.commit();
      } catch (error) { await conn.rollback(); if (error.code === "ER_DUP_ENTRY") return sendError(res, 409, "That email is already used by another account."); throw error; }
      finally { conn.release(); }
      const [[updatedCustomer]]=await dbPool.execute("SELECT id,name,email,phone,address,city,postal_code,email_verified,created_at FROM app_users WHERE id=? AND role='customer' AND is_deleted=0 LIMIT 1",[id]);
      const changedFields=[...(hasEmail&&customer.email!==email?["email"]:[]),...(hasPhone&&String(customer.phone||"")!==phone?["phone"]:[])];
      if(updatedCustomer&&changedFields.length){const customerEvent={customerId:Number(id),status:"updated",registeredAt:new Date(customer.created_at).toISOString(),updatedAt:new Date().toISOString(),changedFields,customer:{fullName:updatedCustomer.name,email:updatedCustomer.email,phone:updatedCustomer.phone||"",address:updatedCustomer.address||"",city:updatedCustomer.city||"",postalCode:updatedCustomer.postal_code||"",emailVerified:Boolean(updatedCustomer.email_verified)}};customerEvent.summary=formatCustomerWebhookSummary(customerEvent);enqueueWebhookEvent("customer.updated",customerEvent).catch(error=>console.error("Customer update webhook enqueue failed:",error.message))}
      return sendJson(res, 200, { message: hasEmail ? "Customer email updated. Their existing orders and bookings remain linked to this account." : "Customer mobile number updated." });
    }
    if (customerMatch && req.method === "DELETE") {
      const id = Number(customerMatch[1]);
      const conn = await dbPool.getConnection();
      try {
        await conn.beginTransaction();
        const [[customer]] = await conn.execute("SELECT id FROM app_users WHERE id=? AND role='customer' AND is_deleted=0 FOR UPDATE", [id]);
        if (!customer) { await conn.rollback(); return sendError(res, 404, "Customer not found."); }
        const deletedEmail = "deleted+" + id + "@deleted.invalid";
        const passwordHash = await hashPassword(randomBytes(48).toString("base64url"));
        await conn.execute("UPDATE app_users SET name='Deleted customer',email=?,password_hash=?,email_verified=0,phone='',address='',city='',postal_code='',is_deleted=1 WHERE id=? AND role='customer'", [deletedEmail, passwordHash, id]);
        await conn.execute("DELETE FROM app_sessions WHERE user_id=?", [id]);
        await conn.execute("DELETE FROM email_tokens WHERE user_id=?", [id]);
        await conn.execute("DELETE FROM customer_addresses WHERE user_id=?", [id]);
        await conn.execute("DELETE FROM wishlists WHERE user_id=?", [id]);
        await conn.commit();
      } catch (error) { await conn.rollback(); throw error; }
      finally { conn.release(); }
      return sendJson(res, 200, { message: "Customer account deleted. Historical orders and bookings were retained." });
    }
    const uploadMatch = route.match(/^\/api\/admin\/media$/);
    if (req.method === "GET" && route === "/api/admin/media") {
      const [assets] = await dbPool.query("SELECT id,file_name,mime_type,file_size,is_private,created_at FROM media_assets ORDER BY created_at DESC,id DESC LIMIT 500");
      const refs = [];
      for (const [label,table,column] of [["Product cover","products","image_url"],["Product gallery","product_images","image_url"],["Product variation","product_variants","image_url"],["Service image","service_images","image_url"],["Service extra","service_extras","image_url"],["Booking resource","booking_resources","image_url"]]) {
        const [rows] = await dbPool.query("SELECT `"+column+"` AS url FROM `"+table+"` WHERE `"+column+"` IS NOT NULL AND `"+column+"` LIKE '%/api/media/%'");
        for (const row of rows) { const match=String(row.url).match(/\/api\/media\/(\d+)/); if(match) refs.push({id:Number(match[1]),label}); }
      }
      const [extraRows] = await dbPool.query("SELECT image_url,images_json FROM service_extras");
      for (const row of extraRows) for (const value of [row.image_url,row.images_json]) { const matches=String(value||"").matchAll(/\/api\/media\/(\d+)/g); for(const match of matches) refs.push({id:Number(match[1]),label:"Service extra"}); }
      const [downloads] = await dbPool.query("SELECT download_media_id AS id FROM products WHERE download_media_id IS NOT NULL");
      for (const row of downloads) refs.push({id:Number(row.id),label:"Product download"});
      const used = new Map(); for(const ref of refs){if(!used.has(ref.id))used.set(ref.id,new Set());used.get(ref.id).add(ref.label);}
      return sendJson(res,200,{media:assets.map(asset=>({...asset,url:asset.is_private?null:"/api/media/"+asset.id,usedBy:[...(used.get(Number(asset.id))||[])]}))});
    }
    const mediaItemMatch=route.match(/^\/api\/admin\/media\/(\d+)$/);
    if(req.method==="DELETE"&&mediaItemMatch){
      const id=Number(mediaItemMatch[1]);
      const [[asset]]=await dbPool.execute("SELECT id FROM media_assets WHERE id=? LIMIT 1",[id]);
      if(!asset)return sendError(res,404,"Image not found.");
      const patterns=[["products","image_url"],["product_images","image_url"],["product_variants","image_url"],["service_images","image_url"],["service_extras","image_url"],["booking_resources","image_url"]];
      for(const [table,column] of patterns){const [[found]]=await dbPool.execute("SELECT COUNT(*) AS total FROM `"+table+"` WHERE `"+column+"` REGEXP ?",["/api/media/[^0-9]*"+id+"([^0-9]|$)"]);if(Number(found.total))return sendError(res,409,"This image is in use. Remove it from its listing before deleting it.");}
      const [[extraFound]]=await dbPool.execute("SELECT COUNT(*) AS total FROM service_extras WHERE image_url REGEXP ? OR images_json REGEXP ?",["/api/media/[^0-9]*"+id+"([^0-9]|$)","/api/media/[^0-9]*"+id+"([^0-9]|$)"]);
      const [[downloadFound]]=await dbPool.execute("SELECT COUNT(*) AS total FROM products WHERE download_media_id=?",[id]);
      if(Number(extraFound.total)||Number(downloadFound.total))return sendError(res,409,"This file is in use. Remove it from its listing before deleting it.");
      await dbPool.execute("DELETE FROM media_assets WHERE id=?",[id]);return sendJson(res,200,{message:"Unused image deleted."});
    }
    if (req.method === "POST" && uploadMatch) {
      const requestedKind=url.searchParams.get("kind");
      const kind = requestedKind === "download" ? "download" : requestedKind === "pdf" ? "pdf" : "image";
      const limit = kind === "image" ? 8_000_000 : 15_000_000;
      const data = await readRaw(req,limit);
      if (!data.length) return sendError(res,400,"Choose a file to upload.");
      let fileName = "upload";
      try { fileName = decodeURIComponent(String(req.headers["x-file-name"] || "upload")); } catch (_) {}
      fileName = path.basename(fileName).replace(/[\\"\r\n]/g,"_").slice(0,255) || "upload";
      let mimeType = "application/octet-stream";
      if (kind === "image") {
        const header = data.subarray(0,12);
        if (header[0]===0xff&&header[1]===0xd8&&header[2]===0xff) mimeType="image/jpeg";
        else if (header.subarray(0,8).equals(Buffer.from([137,80,78,71,13,10,26,10]))) mimeType="image/png";
        else if (header.toString("ascii",0,4)==="RIFF"&&header.toString("ascii",8,12)==="WEBP") mimeType="image/webp";
        else if (header.toString("ascii",0,3)==="GIF") mimeType="image/gif";
        else return sendError(res,415,"Use a JPG, PNG, WebP, or GIF image.");
      } else if(kind === "pdf") {
        if(data.subarray(0,5).toString("ascii")!=="%PDF-")return sendError(res,415,"Choose a valid PDF document.");
        mimeType="application/pdf";
      }
      const [saved] = await dbPool.execute("INSERT INTO media_assets (file_name,mime_type,file_size,is_private,data) VALUES (?,?,?,?,?)",[fileName,mimeType,data.length,kind!=="image"?1:0,data]);
      return sendJson(res,201,{media:{id:saved.insertId,fileName,url:kind==="image"?"/api/media/"+saved.insertId:null,private:kind!=="image"}});
    }
    if (req.method === "GET" && route === "/api/admin/categories") {
      const [categories] = await dbPool.query("SELECT c.id,c.name,c.slug,c.description,c.active,COUNT(p.id) AS product_count FROM product_categories c LEFT JOIN products p ON p.category_id=c.id GROUP BY c.id ORDER BY c.sort_order,c.name");
      return sendJson(res,200,{categories});
    }
    if (req.method === "POST" && route === "/api/admin/categories") {
      const body=await readJson(req), name=cleanText(body.name,120), description=cleanText(body.description,1000);
      if(name.length<2)return sendError(res,400,"Enter a category name.");
      const slug=name.toLowerCase().normalize("NFKD").replace(/[\\u0300-\\u036f]/g,"").replace(/[^a-z0-9]+/g,"-").replace(/^-|-$/g,"").slice(0,140)||"category";
      const [result]=await dbPool.execute("INSERT INTO product_categories (name,slug,description) VALUES (?,?,?)",[name,slug+"-"+randomBytes(3).toString("hex"),description]);
      return sendJson(res,201,{id:result.insertId,message:"Category added."});
    }
    if (req.method === "GET" && route === "/api/admin/products") {
      const [rows] = await dbPool.query("SELECT p.id,p.name,p.short_description,p.description,p.price,p.sale_price,p.stock,p.image_url,p.sku,p.active,p.featured,p.product_type,p.category_id,p.download_media_id,p.created_at,c.name AS category_name,(SELECT COUNT(*) FROM product_variants v WHERE v.product_id=p.id AND v.active=1) AS variant_count,(SELECT COUNT(*) FROM product_images i WHERE i.product_id=p.id) AS image_count FROM products p LEFT JOIN product_categories c ON c.id=p.category_id ORDER BY p.created_at DESC LIMIT 300");
      return sendJson(res,200,{products:rows});
    }
    const productDetailMatch=route.match(/^\/api\/admin\/products\/(\d+)$/);
    if(req.method==="GET"&&productDetailMatch){
      const id=Number(productDetailMatch[1]);
      const [[product]]=await dbPool.execute("SELECT id,name,short_description,description,price,sale_price,stock,image_url,sku,active,featured,product_type,category_id,weight_grams,download_media_id FROM products WHERE id=? LIMIT 1",[id]);
      if(!product)return sendError(res,404,"Product not found.");
      const [images]=await dbPool.execute("SELECT id,image_url,alt_text FROM product_images WHERE product_id=? ORDER BY sort_order,id",[id]);
      const [variants]=await dbPool.execute("SELECT id,sku,name,attributes_json,price,sale_price,image_url,stock FROM product_variants WHERE product_id=? ORDER BY id",[id]);
      return sendJson(res,200,{product,images,variants});
    }
    const productRoute = route.match(/^\/api\/admin\/products(?:\/(\d+))?$/);
    if(req.method==="DELETE"&&productRoute&&productRoute[1]){
      const id=Number(productRoute[1]),conn=await dbPool.getConnection();
      try{
        await conn.beginTransaction();
        const [found]=await conn.execute("SELECT id FROM products WHERE id=? LIMIT 1",[id]);
        if(!found.length){await conn.rollback();return sendError(res,404,"Product not found.");}
        // Orders store item names and prices as snapshots, so removing this catalog entry keeps old order history intact.
        await conn.execute("DELETE FROM stock_logs WHERE product_id=?",[id]);
        await conn.execute("DELETE FROM products WHERE id=?",[id]);
        await conn.commit();
        return sendJson(res,200,{message:"Product deleted. Existing order history is preserved."});
      }catch(error){await conn.rollback();throw error;}finally{conn.release();}
    }
    if ((req.method==="POST"&&route==="/api/admin/products") || (req.method==="PATCH"&&productRoute&&productRoute[1])) {
      const body=await readJson(req);
      const id=productRoute&&productRoute[1]?Number(productRoute[1]):0;
      const name=cleanText(body.name,160), shortDescription=cleanText(body.shortDescription,500), description=cleanText(body.description,10000);
      const price=Number(body.price), salePrice=body.salePrice===""||body.salePrice===null||body.salePrice===undefined?null:Number(body.salePrice);
      const stock=body.stock===""||body.stock===null||body.stock===undefined?null:Number(body.stock);
      const sku=cleanText(body.sku,64)||null, productType=["simple","variable","digital"].includes(body.productType)?body.productType:"simple";
      const categoryId=Number(body.categoryId)||null, featured=body.featured?1:0;
      const weight=body.weightGrams===""||body.weightGrams===null||body.weightGrams===undefined?null:Number(body.weightGrams);
      const downloadId=productType==="digital"?Number(body.downloadMediaId)||null:null;
      if(name.length<2||!Number.isFinite(price)||price<0||(salePrice!==null&&(!Number.isFinite(salePrice)||salePrice<0||salePrice>price))||(stock!==null&&(!Number.isInteger(stock)||stock<0))||(weight!==null&&(!Number.isInteger(weight)||weight<0)))return sendError(res,400,"Check the name, prices, stock, and weight.");
      if(productType==="variable"&&(!Array.isArray(body.variants)||!body.variants.length))return sendError(res,400,"Add at least one variation to a variable product.");
      if(productType==="digital"&&!downloadId)return sendError(res,400,"Upload a digital product file.");
      if(downloadId){const [[file]]=await dbPool.execute("SELECT id FROM media_assets WHERE id=? AND is_private=1 LIMIT 1",[downloadId]);if(!file)return sendError(res,400,"Upload the download file again.");}
      const images=Array.isArray(body.images)?body.images.slice(0,12):[];
      const variants=Array.isArray(body.variants)?body.variants.slice(0,100):[];
      const imageUrl=images.length?cleanText(typeof images[0]==="string"?images[0]:images[0].url,1000):cleanText(body.imageUrl,1000);
      const conn=await dbPool.getConnection();
      try{
        await conn.beginTransaction();
        let productId=id;
        if(id){
          const [found]=await conn.execute("SELECT id FROM products WHERE id=? LIMIT 1",[id]);
          if(!found.length){await conn.rollback();return sendError(res,404,"Product not found.");}
          await conn.execute("UPDATE products SET name=?,short_description=?,description=?,price=?,sale_price=?,stock=?,image_url=?,sku=?,product_type=?,category_id=?,featured=?,is_virtual=?,weight_grams=?,download_media_id=? WHERE id=?",[name,shortDescription,description,price,salePrice,stock,imageUrl||null,sku,productType,categoryId,featured,productType==="digital"?1:0,weight,downloadId,id]);
        }else{
          const [result]=await conn.execute("INSERT INTO products (name,short_description,description,price,sale_price,stock,image_url,sku,product_type,category_id,featured,is_virtual,weight_grams,download_media_id) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",[name,shortDescription,description,price,salePrice,stock,imageUrl||null,sku,productType,categoryId,featured,productType==="digital"?1:0,weight,downloadId]);
          productId=result.insertId;
        }
        await conn.execute("DELETE FROM product_images WHERE product_id=?",[productId]);
        for(const [index,image] of images.entries()){
          const url=cleanText(typeof image==="string"?image:image.url,1000), alt=cleanText(typeof image==="string"?"":image.alt,180);
          if(url)await conn.execute("INSERT INTO product_images (product_id,image_url,alt_text,sort_order) VALUES (?,?,?,?)",[productId,url,alt,index]);
        }
        if(productType==="variable"){
          const [existingVariants]=await conn.execute("SELECT id FROM product_variants WHERE product_id=? AND active=1 FOR UPDATE",[productId]);
          const existingIds=new Set(existingVariants.map(row=>String(row.id))),retainedIds=new Set();
          for(const v of variants){
            const variantName=cleanText(v.name,160),variantSku=cleanText(v.sku,64)||null,attrs=typeof v.attributes==="object"&&v.attributes?v.attributes:{Options:cleanText(v.attributes,300)};
            const variantPrice=v.price===""||v.price===null||v.price===undefined?null:Number(v.price),variantSale=v.salePrice===""||v.salePrice===null||v.salePrice===undefined?null:Number(v.salePrice),variantStock=v.stock===""||v.stock===null||v.stock===undefined?null:Number(v.stock),variantImage=cleanText(v.imageUrl,1000)||null;
            const variantId=v.id===""||v.id===null||v.id===undefined?null:Number(v.id);
            if(!variantName||variantPrice===null||!Number.isFinite(variantPrice)||variantPrice<0||(variantSale!==null&&(!Number.isFinite(variantSale)||variantSale<0||variantSale>variantPrice))||((variantStock!==null)&&(!Number.isInteger(variantStock)||variantStock<0)))throw Object.assign(new Error("Check each variation name, regular and sale price, and stock."),{status:400});
            if(variantId!==null&&(!Number.isSafeInteger(variantId)||variantId<1||!existingIds.has(String(variantId))||retainedIds.has(String(variantId))))throw Object.assign(new Error("A variation no longer matches this product. Reload and try again."),{status:400});
            if(variantId!==null){
              retainedIds.add(String(variantId));
              await conn.execute("UPDATE product_variants SET sku=?,name=?,attributes_json=?,price=?,sale_price=?,image_url=?,stock=? WHERE id=? AND product_id=? AND active=1",[variantSku,variantName,JSON.stringify(attrs),variantPrice,variantSale,variantImage,variantStock,variantId,productId]);
            }else{
              await conn.execute("INSERT INTO product_variants (product_id,sku,name,attributes_json,price,sale_price,image_url,stock) VALUES (?,?,?,?,?,?,?,?)",[productId,variantSku,variantName,JSON.stringify(attrs),variantPrice,variantSale,variantImage,variantStock]);
            }
          }
          const removedIds=[...existingIds].filter(variantId=>!retainedIds.has(variantId));
          if(removedIds.length)await conn.execute("DELETE FROM product_variants WHERE product_id=? AND active=1 AND id IN ("+removedIds.map(()=>"?").join(",")+")",[productId,...removedIds]);
        }else{
          await conn.execute("DELETE FROM product_variants WHERE product_id=?",[productId]);
        }
        await conn.commit();
        return sendJson(res,id?200:201,{id:productId,message:id?"Product updated.":"Product added."});
      }catch(error){await conn.rollback();throw error;}finally{conn.release();}
    }
    if (req.method==="PATCH"&&/^\/api\/admin\/products\/\d+\/visibility$/.test(route)) {
      const id=Number(route.split("/")[4]),body=await readJson(req);
      if(typeof body.active!=="boolean")return sendError(res,400,"Choose whether this product should be visible.");
      await dbPool.execute("UPDATE products SET active=? WHERE id=?",[body.active?1:0,id]);
      return sendJson(res,200,{message:body.active?"Product published.":"Product hidden."});
    }
    if (req.method === "GET" && route === "/api/admin/resources") {
      const [rows]=await dbPool.query("SELECT id,resource_type,name,email,location,timezone,image_url,calendar_email,google_calendar_id,(google_refresh_token_enc IS NOT NULL) AS calendar_connected,active FROM booking_resources ORDER BY resource_type,name");
      return sendJson(res,200,{resources:rows,googleCalendarConfigured:Boolean(process.env.GOOGLE_CLIENT_ID&&process.env.GOOGLE_CLIENT_SECRET)});
    }
    if (req.method === "POST" && route === "/api/admin/resources") {
      const body=await readJson(req),type=body.type==="studio"?"studio":"agent",name=cleanText(body.name,160),email=cleanText(body.email,254),location=cleanText(body.location,500),timezone=cleanText(body.timezone,80)||"Asia/Kolkata",imageUrl=cleanText(body.imageUrl,1000);
      if(name.length<2||(email&&!validEmail(email))||(imageUrl&&!/^https:\/\//i.test(imageUrl)&&!/^\/api\/media\/\d+$/.test(imageUrl)))return sendError(res,400,"Enter a company or studio name, a valid optional email, and a valid image.");
      const [result]=await dbPool.execute("INSERT INTO booking_resources (resource_type,name,email,location,timezone,image_url) VALUES (?,?,?,?,?,?)",[type,name,email,location,timezone,imageUrl||null]);
      return sendJson(res,201,{id:result.insertId,message:type==="agent"?"Company added.":"Studio added."});
    }
    const resourceMatch=route.match(new RegExp("^/api/admin/resources/([0-9]+)$"));
    if(req.method==="PATCH"&&resourceMatch) {
      const body=await readJson(req),id=Number(resourceMatch[1]);
      if(typeof body.active==="boolean"){await dbPool.execute("UPDATE booking_resources SET active=? WHERE id=?",[body.active?1:0,id]);return sendJson(res,200,{message:"Resource visibility updated."});}
      const type=body.type==="studio"?"studio":"agent",name=cleanText(body.name,160),email=cleanText(body.email,254),location=cleanText(body.location,500),timezone=cleanText(body.timezone,80)||"Asia/Kolkata",imageUrl=cleanText(body.imageUrl,1000);
      if(name.length<2||(email&&!validEmail(email))||(imageUrl&&!/^https:\/\//i.test(imageUrl)&&!/^\/api\/media\/\d+$/.test(imageUrl)))return sendError(res,400,"Enter a company or studio name, a valid optional email, and a valid image.");
      const [result]=await dbPool.execute("UPDATE booking_resources SET resource_type=?,name=?,email=?,location=?,timezone=?,image_url=? WHERE id=?",[type,name,email,location,timezone,imageUrl||null,id]);
      if(!result.affectedRows)return sendError(res,404,"That company or studio was not found.");
      return sendJson(res,200,{message:"Company or studio updated."});
    }
    if(req.method==="DELETE"&&resourceMatch){
      const id=Number(resourceMatch[1]),conn=await dbPool.getConnection();try{await conn.beginTransaction();const [[resource]]=await conn.execute("SELECT id FROM booking_resources WHERE id=? LIMIT 1",[id]);if(!resource){await conn.rollback();return sendError(res,404,"That company or studio was not found.");}const [services]=await conn.query("SELECT id,resource_ids FROM services WHERE resource_ids IS NOT NULL");for(const service of services){let ids=[];try{ids=JSON.parse(service.resource_ids||"[]").map(Number)}catch(_){}const next=ids.filter(x=>x!==id);if(next.length!==ids.length)await conn.execute("UPDATE services SET resource_ids=? WHERE id=?",[JSON.stringify(next),service.id]);}await conn.execute("UPDATE booking_resources SET active=0 WHERE id=?",[id]);await conn.commit();return sendJson(res,200,{message:"Company or studio removed from active services."});}catch(error){await conn.rollback();throw error}finally{conn.release()}
    }
    const calendarConnect=route.match(/^\/api\/admin\/resources\/(\d+)\/calendar\/connect$/);
    if(req.method==="GET"&&calendarConnect){
      if(!process.env.GOOGLE_CLIENT_ID||!process.env.GOOGLE_CLIENT_SECRET)return sendError(res,503,"Google Calendar connection is not configured yet. Add Google OAuth credentials in Hostinger first.");
      const id=Number(calendarConnect[1]),[[resource]]=await dbPool.execute("SELECT id FROM booking_resources WHERE id=? AND resource_type='agent' LIMIT 1",[id]);if(!resource)return sendError(res,404,"That company was not found.");
      const state=randomBytes(32).toString("hex");await dbPool.execute("INSERT INTO google_calendar_oauth_states (state_hash,resource_id,user_id,expires_at) VALUES (?,?,?,DATE_ADD(UTC_TIMESTAMP(),INTERVAL 10 MINUTE))",[hashToken(state),id,session.user.id]);
      const redirectUri=originFor(req)+"/api/google-calendar/callback",params=new URLSearchParams({client_id:process.env.GOOGLE_CLIENT_ID,redirect_uri:redirectUri,response_type:"code",scope:"openid email https://www.googleapis.com/auth/calendar.events https://www.googleapis.com/auth/calendar.calendarlist.readonly",access_type:"offline",prompt:"consent",state,include_granted_scopes:"true"});res.writeHead(302,{Location:"https://accounts.google.com/o/oauth2/v2/auth?"+params.toString(),"Cache-Control":"no-store"});return res.end();
    }
    if(req.method==="POST"&&calendarConnect){
      const body=await readJson(req);if(body.action!=="disconnect")return sendError(res,400,"Choose a calendar action.");await dbPool.execute("UPDATE booking_resources SET google_refresh_token_enc=NULL,calendar_email='' WHERE id=?",[Number(calendarConnect[1])]);return sendJson(res,200,{message:"Company calendar disconnected."});
    }
    const calendarResource=route.match(/^\/api\/admin\/resources\/(\d+)\/calendar\/(list|select)$/);
    if(calendarResource){const id=Number(calendarResource[1]),[[resource]]=await dbPool.execute("SELECT id,google_calendar_id,google_refresh_token_enc FROM booking_resources WHERE id=? AND resource_type='agent' LIMIT 1",[id]);if(!resource)return sendError(res,404,"That company was not found.");if(!resource.google_refresh_token_enc)return sendError(res,409,"Connect this company to Google Calendar first.");if(req.method==="GET"&&calendarResource[2]==="list"){try{return sendJson(res,200,{calendars:await googleCalendars(resource),selectedCalendarId:resource.google_calendar_id||"primary"})}catch(error){return sendError(res,502,error.message)}}if(req.method==="POST"&&calendarResource[2]==="select"){const body=await readJson(req),calendarId=cleanText(body.calendarId,500);if(!calendarId)return sendError(res,400,"Choose a Google Calendar.");try{const calendars=await googleCalendars(resource),selected=calendars.find(item=>item.id===calendarId);if(!selected)return sendError(res,400,"That calendar is not available to this Google account.");if(!["owner","writer"].includes(selected.accessRole))return sendError(res,403,"This Google account can view that calendar but cannot add bookings to it.");await dbPool.execute("UPDATE booking_resources SET google_calendar_id=? WHERE id=?",[selected.id,id]);return sendJson(res,200,{message:"Company calendar saved.",calendarId:selected.id,calendarName:selected.summary})}catch(error){return sendError(res,502,error.message)}}}
    if (req.method === "GET" && route === "/api/admin/service-categories") {
      const [rows] = await dbPool.query("SELECT id,name,description,active FROM service_categories ORDER BY name");
      return sendJson(res,200,{categories:rows});
    }
    if (req.method === "POST" && route === "/api/admin/service-categories") {
      const body=await readJson(req),name=cleanText(body.name,120),description=cleanText(body.description,1000);
      if(name.length<2)return sendError(res,400,"Enter a category name.");
      try { const [result]=await dbPool.execute("INSERT INTO service_categories (name,description) VALUES (?,?)",[name,description]);return sendJson(res,201,{id:result.insertId,message:"Category added."}); }
      catch(error) { if(error.code==="ER_DUP_ENTRY")return sendError(res,409,"That service category already exists.");throw error; }
    }
    const serviceCategoryMatch=route.match(/^\/api\/admin\/service-categories\/(\d+)$/);
    if(serviceCategoryMatch && req.method==="PATCH"){
      const id=Number(serviceCategoryMatch[1]),body=await readJson(req),name=cleanText(body.name,120),description=cleanText(body.description,1000);
      if(name.length<2)return sendError(res,400,"Enter a category name.");
      const [[found]]=await dbPool.execute("SELECT id FROM service_categories WHERE id=?",[id]);
      if(!found)return sendError(res,404,"Category not found.");
      try{await dbPool.execute("UPDATE service_categories SET name=?,description=? WHERE id=?",[name,description,id]);return sendJson(res,200,{message:"Category updated."});}
      catch(error){if(error.code==="ER_DUP_ENTRY")return sendError(res,409,"That service category already exists.");throw error;}
    }
    if(serviceCategoryMatch && req.method==="DELETE"){
      const id=Number(serviceCategoryMatch[1]);
      const [result]=await dbPool.execute("DELETE FROM service_categories WHERE id=? AND NOT EXISTS (SELECT 1 FROM services WHERE category_id=?)",[id,id]);
      if(!result.affectedRows){const [[found]]=await dbPool.execute("SELECT id FROM service_categories WHERE id=?",[id]);return sendError(res,found?409:404,found?"This category is used by a service. Change the service category before deleting it.":"Category not found.");}
      return sendJson(res,200,{message:"Category deleted."});
    }
    if (req.method === "GET" && route === "/api/admin/service-extras") {
      const [rows]=await dbPool.query("SELECT e.id,e.service_id,e.name,e.description,e.price,e.sale_price,e.max_quantity,e.image_url,e.images_json,0 AS duration_minutes,e.price_per_day,e.active,s.name AS service_name FROM service_extras e JOIN services s ON s.id=e.service_id ORDER BY s.name,e.name");
      for (const extra of rows) { try { extra.images=JSON.parse(extra.images_json||"[]"); } catch (_) { extra.images=[]; } if (!extra.images.length&&extra.image_url) extra.images=[extra.image_url]; delete extra.images_json; }
      return sendJson(res,200,{extras:rows});
    }
    if (req.method === "POST" && route === "/api/admin/service-extras") {
      const body=await readJson(req),serviceId=Number(body.serviceId),name=cleanText(body.name,160),description=cleanText(body.description,1000),price=Number(body.price),salePrice=body.salePrice===""||body.salePrice===null||body.salePrice===undefined?null:Number(body.salePrice),maxQuantity=Number(body.maxQuantity||1),images=Array.isArray(body.images)?body.images.map(x=>cleanText(x,1000)).filter(Boolean).slice(0,8):[cleanText(body.imageUrl,1000)].filter(Boolean),imageUrl=images[0]||"";
      if(!Number.isInteger(serviceId)||serviceId<1||name.length<2||!Number.isFinite(price)||price<0||(salePrice!==null&&(!Number.isFinite(salePrice)||salePrice<0||salePrice>price))||!Number.isInteger(maxQuantity)||maxQuantity<1||maxQuantity>100||images.some(x=>!/^https:\/\//i.test(x)&&!/^\/api\/media\/\d+$/.test(x)))return sendError(res,400,"Enter a service, name, valid MRP, sale price at or below MRP, maximum quantity (1–100), and up to 8 valid images.");
      const [result]=await dbPool.execute("INSERT INTO service_extras (service_id,name,description,price,sale_price,max_quantity,image_url,images_json,duration_minutes,price_per_day) SELECT ?,?,?,?,?,?,?,?,0,? FROM services WHERE id=? AND active=1",[serviceId,name,description,price,salePrice,maxQuantity,imageUrl||null,JSON.stringify(images),body.pricePerDay?1:0,serviceId]);
      if(!result.affectedRows)return sendError(res,404,"Choose an active service for this extra.");
      return sendJson(res,201,{id:result.insertId,message:"Extra added to service."});
    }
    const extraMatch=route.match(new RegExp("^\/api\/admin\/service-extras\/([0-9]+)$"));
    if(req.method==="PATCH"&&extraMatch) {
      const id=Number(extraMatch[1]),body=await readJson(req);if(typeof body.active==="boolean"){await dbPool.execute("UPDATE service_extras SET active=? WHERE id=?",[body.active?1:0,id]);return sendJson(res,200,{message:"Extra visibility updated."});}
      const serviceId=Number(body.serviceId),name=cleanText(body.name,160),description=cleanText(body.description,1000),price=Number(body.price),salePrice=body.salePrice===""||body.salePrice===null||body.salePrice===undefined?null:Number(body.salePrice),maxQuantity=Number(body.maxQuantity||1),images=Array.isArray(body.images)?body.images.map(x=>cleanText(x,1000)).filter(Boolean).slice(0,8):[cleanText(body.imageUrl,1000)].filter(Boolean),imageUrl=images[0]||"";
      if(!Number.isInteger(serviceId)||serviceId<1||name.length<2||!Number.isFinite(price)||price<0||(salePrice!==null&&(!Number.isFinite(salePrice)||salePrice<0||salePrice>price))||!Number.isInteger(maxQuantity)||maxQuantity<1||maxQuantity>100||images.some(x=>!/^https:\/\//i.test(x)&&!/^\/api\/media\/\d+$/.test(x)))return sendError(res,400,"Enter a service, name, valid MRP, sale price at or below MRP, maximum quantity (1–100), and up to 8 valid images.");
      const [result]=await dbPool.execute("UPDATE service_extras SET service_id=?,name=?,description=?,price=?,sale_price=?,max_quantity=?,image_url=?,images_json=?,duration_minutes=0,price_per_day=? WHERE id=? AND EXISTS (SELECT id FROM services WHERE id=? AND active=1)",[serviceId,name,description,price,salePrice,maxQuantity,imageUrl||null,JSON.stringify(images),body.pricePerDay?1:0,id,serviceId]);
      if(!result.affectedRows)return sendError(res,404,"Choose an active service and a valid extra.");
      return sendJson(res,200,{message:"Extra updated."});
    }
    if (req.method === "GET" && route === "/api/admin/booking-settings") {
      const [rows]=await dbPool.query("SELECT setting_key,setting_value FROM booking_settings");
      const settings=Object.fromEntries(rows.map(row=>[row.setting_key,row.setting_value]));
      return sendJson(res,200,{settings:{timezone:settings.timezone||"Asia/Kolkata",slotIntervalMinutes:Number(settings.slot_interval_minutes||30),cancellationNoticeHours:Number(settings.cancellation_notice_hours||24),customerCanCancel:settings.customer_can_cancel!=="0",googleCalendarConnected:settings.google_calendar_connected==="1"}});
    }
    if (req.method === "PUT" && route === "/api/admin/booking-settings") {
      const body=await readJson(req),timezone=cleanText(body.timezone,80),interval=Number(body.slotIntervalMinutes),notice=Number(body.cancellationNoticeHours);
      if(!timezone||!Number.isInteger(interval)||interval<5||interval>240||!Number.isInteger(notice)||notice<0||notice>720||typeof body.customerCanCancel!=="boolean")return sendError(res,400,"Check the timezone, slot interval, and cancellation settings.");
      for(const [key,value] of [["timezone",timezone],["slot_interval_minutes",String(interval)],["cancellation_notice_hours",String(notice)],["customer_can_cancel",body.customerCanCancel?"1":"0"]]) await dbPool.execute("INSERT INTO booking_settings (setting_key,setting_value) VALUES (?,?) ON DUPLICATE KEY UPDATE setting_value=VALUES(setting_value)",[key,value]);
      return sendJson(res,200,{message:"Booking settings saved."});
    }
    if (req.method === "GET" && route === "/api/admin/services") {
      const [rows] = await dbPool.query("SELECT s.id,s.name,s.description,s.duration_minutes,s.price,s.active,s.category_id,s.booking_mode,s.buffer_minutes,s.available_weekdays,s.start_time,s.end_time,s.min_notice_hours,s.max_advance_days,s.resource_ids,c.name AS category_name FROM services s LEFT JOIN service_categories c ON c.id=s.category_id ORDER BY s.created_at DESC LIMIT 200");
      const [extras]=await dbPool.query("SELECT id,service_id,name,description,price,duration_minutes,price_per_day,active FROM service_extras ORDER BY service_id,name");
      const [serviceImages]=await dbPool.query("SELECT service_id,image_url FROM service_images ORDER BY service_id,sort_order,id");
      for(const row of rows){row.extras=extras.filter(extra=>Number(extra.service_id)===Number(row.id));row.images=serviceImages.filter(image=>Number(image.service_id)===Number(row.id)).map(image=>image.image_url);try{row.resourceIds=JSON.parse(row.resource_ids||"[]")}catch(_){row.resourceIds=[]}}
      return sendJson(res, 200, { services: rows });
    }
    const serviceEdit=route.match(new RegExp("^/api/admin/services/([0-9]+)$"));
    if(req.method==="DELETE"&&serviceEdit){
      const id=Number(serviceEdit[1]);
      const [[found]]=await dbPool.execute("SELECT id FROM services WHERE id=? LIMIT 1",[id]);
      if(!found)return sendError(res,404,"Service not found.");
      const [[usage]]=await dbPool.execute("SELECT COUNT(*) AS booking_count FROM bookings WHERE service_id=?",[id]);
      if(Number(usage.booking_count)>0)return sendError(res,409,"This service has booking history. Hide it instead to preserve those bookings.");
      try{await dbPool.execute("DELETE FROM services WHERE id=?",[id]);}
      catch(error){if(error.code==="ER_ROW_IS_REFERENCED_2")return sendError(res,409,"This service has booking history. Hide it instead to preserve those bookings.");throw error;}
      return sendJson(res,200,{message:"Service deleted."});
    }
    if ((req.method==="POST" && route === "/api/admin/services") || (req.method==="PATCH" && serviceEdit)) {
      const body=await readJson(req),id=serviceEdit?Number(serviceEdit[1]):null;
      if(id&&typeof body.active==="boolean"&&!body.name){await dbPool.execute("UPDATE services SET active=? WHERE id=?",[body.active?1:0,id]);return sendJson(res,200,{message:body.active?"Service shown.":"Service hidden."});}
      const name=cleanText(body.name,160),description=cleanText(body.description,3000),mode=body.bookingMode==="daily"?"daily":"hourly",images=Array.isArray(body.images)?[...new Set(body.images.map(x=>cleanText(x,1000)).filter(x=>/^\/api\/media\/[0-9]+$/.test(x)))].slice(0,8):[];
      const duration=Number(body.durationMinutes),price=Number(body.price),categoryId=Number(body.categoryId)||null;
      const resourceIds=Array.isArray(body.resourceIds)?[...new Set(body.resourceIds.map(Number).filter(x=>Number.isInteger(x)&&x>0))]:[];
      const buffer=Number(body.bufferMinutes||0),weekdays=Array.isArray(body.availableWeekdays)?[...new Set(body.availableWeekdays.map(Number).filter(x=>Number.isInteger(x)&&x>=0&&x<=6))]:[0,1,2,3,4,5,6];
      const open=String(body.startTime||""),close=String(body.endTime||""),minNotice=Number(body.minNoticeHours||0),maxAdvance=Number(body.maxAdvanceDays||365);
      if(name.length<2||!Number.isInteger(duration)||duration<(mode==="daily"?1:5)||duration>(mode==="daily"?45:720)||!Number.isFinite(price)||price<0||!Number.isInteger(buffer)||buffer<0||buffer>720||!weekdays.length||!Number.isInteger(minNotice)||minNotice<0||minNotice>720||!Number.isInteger(maxAdvance)||maxAdvance<1||maxAdvance>730||((open||close)&&(!/^([01][0-9]|2[0-3]):[0-5][0-9]$/.test(open)||!/^([01][0-9]|2[0-3]):[0-5][0-9]$/.test(close)||open>=close)))return sendError(res,400,"Check the service details, duration, price, weekdays, and availability hours.");
      if(categoryId){const [[found]]=await dbPool.execute("SELECT id FROM service_categories WHERE id=? AND active=1",[categoryId]);if(!found)return sendError(res,400,"Choose an available category.");}
      if(resourceIds.length){const marks=resourceIds.map(()=>"?").join(",");const [found]=await dbPool.execute("SELECT id FROM booking_resources WHERE active=1 AND id IN ("+marks+")",resourceIds);if(found.length!==resourceIds.length)return sendError(res,400,"Choose available agents or studios.");}
      const minutes=mode==="daily"?1440*duration:duration;
      if(id){await dbPool.execute("UPDATE services SET name=?,description=?,duration_minutes=?,price=?,category_id=?,booking_mode=?,buffer_minutes=?,available_weekdays=?,start_time=?,end_time=?,min_notice_hours=?,max_advance_days=?,resource_ids=? WHERE id=?",[name,description,minutes,price,categoryId,mode,buffer,weekdays.join(","),open||null,close||null,minNotice,maxAdvance,JSON.stringify(resourceIds),id]);await dbPool.execute("DELETE FROM service_images WHERE service_id=?",[id]);for(let i=0;i<images.length;i++)await dbPool.execute("INSERT INTO service_images (service_id,image_url,sort_order) VALUES (?,?,?)",[id,images[i],i]);return sendJson(res,200,{message:"Service updated."});}
      const [result]=await dbPool.execute("INSERT INTO services (name,description,duration_minutes,price,category_id,booking_mode,buffer_minutes,available_weekdays,start_time,end_time,min_notice_hours,max_advance_days,resource_ids) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",[name,description,minutes,price,categoryId,mode,buffer,weekdays.join(","),open||null,close||null,minNotice,maxAdvance,JSON.stringify(resourceIds)]);for(let i=0;i<images.length;i++)await dbPool.execute("INSERT INTO service_images (service_id,image_url,sort_order) VALUES (?,?,?)",[result.insertId,images[i],i]);
      return sendJson(res,201,{id:result.insertId,message:"Service added."});
    }
    if (req.method === "GET" && route === "/api/admin/bookings") {
      const [rows] = await dbPool.query("SELECT b.id,b.starts_at,b.booking_dates_json,b.booking_extras_json,b.total_price,b.status,b.notes,b.created_at,b.customer_full_name,b.customer_phone,b.customer_address,b.customer_postal_code,COALESCE(NULLIF(b.customer_full_name,''),u.name) AS customer_name,u.email AS customer_email,s.name AS service_name,s.duration_minutes,s.booking_mode,s.price,r.name AS resource_name,r.resource_type FROM bookings b JOIN app_users u ON u.id=b.user_id JOIN services s ON s.id=b.service_id LEFT JOIN booking_resources r ON r.id=b.resource_id ORDER BY b.starts_at DESC LIMIT 300");
      return sendJson(res, 200, { bookings: rows });
    }
    const bookingDetailRoute=route.match(/^\/api\/admin\/bookings\/(\d+)(\/pdf)?$/);
    if(req.method==="GET"&&bookingDetailRoute){
      const id=Number(bookingDetailRoute[1]);
      const [[booking]]=await dbPool.execute("SELECT b.id,b.starts_at,b.booking_dates_json,b.booking_extras_json,b.total_price,b.status,b.notes,b.created_at,b.customer_full_name,b.customer_phone,b.customer_address,b.customer_city,b.customer_postal_code,COALESCE(NULLIF(b.customer_full_name,''),u.name) AS customer_name,u.email AS customer_email,s.name AS service_name,s.duration_minutes,s.booking_mode,s.price,r.name AS resource_name FROM bookings b JOIN app_users u ON u.id=b.user_id JOIN services s ON s.id=b.service_id LEFT JOIN booking_resources r ON r.id=b.resource_id WHERE b.id=? LIMIT 1",[id]);
      if(!booking)return sendError(res,404,"Booking not found.");
      let dates=[],extras=[];try{dates=JSON.parse(booking.booking_dates_json||"[]")}catch(_){}try{extras=JSON.parse(booking.booking_extras_json||"[]")}catch(_){}
      if(!bookingDetailRoute[2])return sendJson(res,200,{booking,dates:Array.isArray(dates)?dates:[],extras:Array.isArray(extras)?extras:[]});
      const dateLabel=value=>{const date=value instanceof Date?value:(typeof value==="string"?value:(value?.startsAt||value?.date||""));if(!date)return"";const parsed=date instanceof Date?date:new Date(date);return Number.isNaN(parsed.getTime())?String(date):parsed.toLocaleString("en-IN",{timeZone:"Asia/Kolkata",dateStyle:"medium",...(String(date).includes("T")||date instanceof Date?{timeStyle:"short"}:{})})};
      const dateList=Array.isArray(dates)?dates.map(dateLabel).filter(Boolean):[];if(!dateList.length)dateList.push(dateLabel(booking.starts_at));
      const bookingCount=Math.max(1,dateList.length),bookingTotal=Number(booking.total_price||0);
      const extraItems=extras.map(extra=>{const unitPrice=Number(extra.unitPrice??extra.price??0),quantity=Math.max(1,Number(extra.quantity||1)),units=extra.pricePerDay?bookingCount:1;return{name:extra.name||"Service extra",quantity:quantity*units,price:unitPrice,total:unitPrice*quantity*units}});
      const extrasTotal=extraItems.reduce((sum,item)=>sum+item.total,0),serviceLineTotal=Math.max(0,bookingTotal-extrasTotal);
      const items=[{name:booking.service_name,quantity:bookingCount,price:bookingCount?serviceLineTotal/bookingCount:serviceLineTotal,total:serviceLineTotal},...extraItems];
      const address=[booking.customer_address,booking.customer_city,booking.customer_postal_code].filter(Boolean).join(", ")||"—";
      const pdf=brandedInvoicePdf({title:"Booking invoice",number:id,date:dateLabel(booking.created_at),status:booking.status,customer:booking.customer_name,email:booking.customer_email,phone:booking.customer_phone,address,service:booking.service_name,provider:booking.resource_name,dates:dateList,items,total:booking.total_price,notes:booking.notes});
      res.writeHead(200,{"Content-Type":"application/pdf","Content-Disposition":"attachment; filename=\"LuMekH-booking-"+id+".pdf\"","Content-Length":pdf.length});res.end(pdf);return;
    }
    const deleteBookingMatch=route.match(/^\/api\/admin\/bookings\/(\d+)$/);
    if(req.method==="DELETE"&&deleteBookingMatch){
      const id=Number(deleteBookingMatch[1]),conn=await dbPool.getConnection();let resetBookingNumbers=false;
      try{await conn.beginTransaction();const [[booking]]=await conn.execute("SELECT id,status FROM bookings WHERE id=? FOR UPDATE",[id]);if(!booking){await conn.rollback();return sendError(res,404,"Booking not found.")}if(booking.status!=="cancelled"){await conn.rollback();return sendError(res,409,"Only archived (cancelled) bookings can be deleted.")}await conn.execute("DELETE FROM google_calendar_events WHERE booking_id=?",[id]);await conn.execute("DELETE FROM coupon_usage WHERE booking_id=?",[id]);await conn.execute("DELETE FROM bookings WHERE id=?",[id]);const [[remaining]]=await conn.query("SELECT COUNT(*) AS total FROM bookings");resetBookingNumbers=Number(remaining.total)===0;await conn.commit()}catch(error){await conn.rollback();throw error}finally{conn.release()}
      if(resetBookingNumbers){try{await dbPool.query("ALTER TABLE bookings AUTO_INCREMENT = 1")}catch(error){console.error("Could not reset booking numbering after archive cleanup:",error.message)}}
      return sendJson(res,200,{message:resetBookingNumbers?"Archived booking deleted. The next booking number will start at #1.":"Archived booking deleted."});
    }
    const orderDetailRoute=route.match(/^\/api\/admin\/orders\/(\d+)(\/pdf)?$/);
    if(req.method==="GET"&&orderDetailRoute){
      const id=Number(orderDetailRoute[1]);
      const [[order]]=await dbPool.execute("SELECT o.id,o.total,o.status,o.full_name,o.phone,o.address,o.city,o.postal_code,o.created_at,u.name AS account_name,u.email AS customer_email FROM orders o JOIN app_users u ON u.id=o.user_id WHERE o.id=? LIMIT 1",[id]);
      if(!order)return sendError(res,404,"Order not found.");
      const [items]=await dbPool.execute("SELECT product_id,product_name,quantity,unit_price,(quantity*unit_price) AS line_total FROM order_items WHERE order_id=? ORDER BY id",[id]);
      if(!orderDetailRoute[2])return sendJson(res,200,{order,items});
      const address=[order.address,order.city,order.postal_code].filter(Boolean).join(", ")||"—";
      const pdf=brandedInvoicePdf({title:"Order invoice",number:id,date:new Date(order.created_at).toLocaleString("en-IN",{timeZone:"Asia/Kolkata"}),status:order.status,customer:order.full_name,email:order.customer_email,phone:order.phone,address,service:"Store purchase",items:items.map(item=>({name:item.product_name,quantity:item.quantity,price:Number(item.unit_price),total:Number(item.line_total)})),total:order.total});
      res.writeHead(200,{"Content-Type":"application/pdf","Content-Disposition":"attachment; filename=\"LuMekH-order-"+id+".pdf\"","Content-Length":pdf.length});res.end(pdf);return;
    }
    const deleteOrderMatch = route.match(/^\/api\/admin\/orders\/(\d+)$/);
    if (req.method === "DELETE" && deleteOrderMatch) {
      const id = Number(deleteOrderMatch[1]);
      const conn = await dbPool.getConnection();
      let resetOrderNumbers = false;
      try {
        await conn.beginTransaction();
        const [[order]] = await conn.execute("SELECT id,status FROM orders WHERE id=? FOR UPDATE", [id]);
        if (!order) {
          await conn.rollback();
          return sendError(res, 404, "Order not found.");
        }
        if (order.status !== "cancelled") {
          await conn.rollback();
          return sendError(res, 409, "Only archived (cancelled) orders can be deleted.");
        }
        await conn.execute("DELETE FROM coupon_usage WHERE order_id=?", [id]);
        await conn.execute("DELETE FROM orders WHERE id=?", [id]);
        const [[remaining]] = await conn.query("SELECT COUNT(*) AS total FROM orders");
        resetOrderNumbers = Number(remaining.total) === 0;
        await conn.commit();
      } catch (error) {
        await conn.rollback();
        throw error;
      } finally {
        conn.release();
      }
      if (resetOrderNumbers) {
        try {
          await dbPool.query("ALTER TABLE orders AUTO_INCREMENT = 1");
        } catch (error) {
          console.error("Could not reset order numbering after archive cleanup:", error.message);
        }
      }
      return sendJson(res, 200, { message: resetOrderNumbers ? "Archived order deleted. The next order will start at #1." : "Archived order deleted." });
    }
    if (req.method === "GET" && route === "/api/admin/orders") {
      const [rows] = await dbPool.query("SELECT o.id,o.total,o.status,o.payment_method,o.payment_status,o.full_name,o.phone,o.address,o.city,o.postal_code,o.created_at,u.email AS customer_email FROM orders o JOIN app_users u ON u.id=o.user_id ORDER BY o.created_at DESC LIMIT 300");
      return sendJson(res, 200, { orders: rows });
    }
    const statusMatch = route.match(/^\/api\/admin\/(bookings|orders)\/(\d+)$/);
    if (req.method === "PATCH" && statusMatch) {
      const body = await readJson(req);
      const table = statusMatch[1],id=Number(statusMatch[2]);
      const allowed = table === "bookings" ? ["requested","confirmed","cancelled","completed"] : ["new","processing","completed","cancelled"];
      if (!allowed.includes(body.status)) return sendError(res, 400, "That status is not available.");
      const [[previous]]=await dbPool.execute("SELECT status FROM "+table+" WHERE id=? LIMIT 1",[id]);
      if(!previous)return sendError(res,404,table==="bookings"?"Booking not found.":"Order not found.");
      await dbPool.execute("UPDATE " + table + " SET status=? WHERE id=?", [body.status,id]);
      let customerEmailSent=false;
      if(previous.status!==body.status){
        const isBooking=table==="bookings";
        const [[record]]=isBooking
          ? await dbPool.execute("SELECT b.id,b.status,b.starts_at,b.total_price,b.customer_full_name,u.email,s.name AS service_name FROM bookings b LEFT JOIN app_users u ON u.id=b.user_id LEFT JOIN services s ON s.id=b.service_id WHERE b.id=? LIMIT 1",[id])
          : await dbPool.execute("SELECT o.id,o.status,o.total,o.full_name,u.email FROM orders o LEFT JOIN app_users u ON u.id=o.user_id WHERE o.id=? LIMIT 1",[id]);
        if(record){
          const title=isBooking?"Booking status updated":"Order status updated";
          const ref=(isBooking?"Booking #":"Order #")+id;
          const emailHtml=receiptEmailHtml(publicOrigin,{eyebrow:"ACCOUNT UPDATE",title,intro:"Your "+(isBooking?"booking":"order")+" status changed from "+previous.status+" to "+body.status+".",reference:ref,details:isBooking?[["Service",record.service_name||"LuMekH service"],["Date",String(record.starts_at||"").slice(0,10)],["Status",body.status],["Total",receiptMoney(record.total_price)]]:[["Status",body.status],["Order total",receiptMoney(record.total)]],note:"This update is for your LuMekH account. For help, contact our team."});
          customerEmailSent=await sendCustomerNotificationEmail(record.email,"LuMekH™ "+(isBooking?"booking":"order")+" update · #"+id,emailHtml);
        }
        const eventType=isBooking?"booking.updated":"order.updated",baseType=isBooking?"booking.created":"order.created";
        buildWebhookTestData(baseType,id).then(data=>{delete data.test;data.updatedAt=new Date().toISOString();data.changes=[{field:"status",from:previous.status,to:body.status}];data.summary=isBooking?formatBookingWebhookSummary(data):formatOrderWebhookSummary(data);return enqueueWebhookEvent(eventType,data)}).catch(error=>console.error((isBooking?"Booking":"Order")+" update webhook enqueue failed:",error.message));
      }
      return sendJson(res,200,{message:"Status updated."+(customerEmailSent?" Customer emailed.":"") ,emailSent:customerEmailSent});
    }
    const activeMatch = route.match(/^\/api\/admin\/(products|services)\/(\d+)$/);
    if (req.method === "PATCH" && activeMatch) {
      const body = await readJson(req);
      if (typeof body.active !== "boolean") return sendError(res, 400, "Choose whether this item should be visible.");
      await dbPool.execute("UPDATE " + activeMatch[1] + " SET active=? WHERE id=?", [body.active ? 1 : 0, Number(activeMatch[2])]);
      return sendJson(res, 200, { message: body.active ? "Item shown." : "Item hidden." });
    }
    return sendError(res, 404, "CRM route not found.");
  }
  return sendError(res, 404, "API route not found.");
}

const cleanPageRoutes = Object.freeze({
  "/home": { file: "index.html", path: "/Home" },
  "/services": { file: "appointments.html", path: "/Services" },
  "/store": { file: "store.html", path: "/Store" },
  "/my-account": { file: "account.html", path: "/My-Account" },
  "/checkout": { file: "checkout.html", path: "/Checkout" },
  "/login": { file: "login.html", path: "/Login" },
  "/register": { file: "register.html", path: "/Register" },
  "/forgot-password": { file: "forgot-password.html", path: "/Forgot-Password" },
  "/reset-password": { file: "reset-password.html", path: "/Reset-Password" },
  "/verify": { file: "verify.html", path: "/Verify" },
  "/verify-email": { file: "verify.html", path: "/Verify" },
  "/policies": { file: "policies.html", path: "/Policies" },
  "/admin/crm": { file: "admin/crm.html", path: "/Admin/CRM" },
  "/admin/integrations": { file: "admin/integrations.html", path: "/Admin/Integrations" },
  "/admin/products": { file: "admin/products.html", path: "/Admin/Products" },
  "/admin/media": { file: "admin/media.html", path: "/Admin/Media" },
  "/admin/pdfs": { file: "admin/pdfs.html", path: "/Admin/PDFs" },
  "/admin/services": { file: "admin/services.html", path: "/Admin/Services" },
  "/admin/coupons": { file: "admin/coupons.html", path: "/Admin/Coupons" },
  "/admin/bookings": { file: "admin/bookings.html", path: "/Admin/Bookings" },
  "/lmh-admin": { file: "admin/login.html", path: "/lmh-admin" }
});
const legacyPageRoutes = Object.freeze({
  "/": "/Home",
  "/index.html": "/Home",
  "/appointments.html": "/Services",
  "/store.html": "/Store",
  "/account.html": "/My-Account",
  "/checkout.html": "/Checkout",
  "/login.html": "/Login",
  "/register.html": "/Register",
  "/forgot-password.html": "/Forgot-Password",
  "/reset-password.html": "/Reset-Password",
  "/verify.html": "/Verify",
  "/privacy-policy": "/Policies#privacy",
  "/privacy-policy.html": "/Policies#privacy",
  "/booking-policy": "/Policies#bookings",
  "/booking-policy.html": "/Policies#bookings",
  "/product-policy": "/Policies#product-orders",
  "/product-policy.html": "/Policies#product-orders",
  "/account-deletion": "/Policies#deletion",
  "/account-deletion.html": "/Policies#deletion",
  "/admin/crm.html": "/Admin/CRM",
  "/admin/integrations.html": "/Admin/Integrations",
  "/admin/products.html": "/Admin/Products",
  "/admin/media.html": "/Admin/Media",
  "/admin/pdfs.html": "/Admin/PDFs",
  "/admin/services.html": "/Admin/Services",
  "/admin/bookings.html": "/Admin/Bookings",
  "/admin/login": "/lmh-admin",
  "/admin/login.html": "/lmh-admin"
});
async function serveStatic(res, pathname, search = "") {
  let decoded;
  try { decoded = decodeURIComponent(pathname); } catch (_) { res.writeHead(400); res.end("Bad request"); return; }
  const normalized = decoded.length > 1 ? decoded.replace(/\/+$/, "") : decoded;
  const lookup = normalized.toLowerCase();
  const legacy = legacyPageRoutes[lookup];
  if (legacy) {
    res.writeHead(301, { Location: legacy + search, "Cache-Control": "public, max-age=86400" });
    res.end();
    return;
  }
  const cleanPage = cleanPageRoutes[lookup];
  if (cleanPage && decoded !== cleanPage.path) {
    res.writeHead(301, { Location: cleanPage.path + search, "Cache-Control": "public, max-age=86400" });
    res.end();
    return;
  }
  const requested = cleanPage ? cleanPage.file : normalized.replace(/^\/+/, "");
  const filePath = path.resolve(publicDir, requested);
  if (!filePath.startsWith(publicDir + path.sep)) { res.writeHead(403); res.end("Forbidden"); return; }
  fs.readFile(filePath, (error, data) => {
    if (error) {
      res.writeHead(error.code === "ENOENT" ? 404 : 500, { "Content-Type": "text/plain; charset=utf-8" });
      res.end(error.code === "ENOENT" ? "Page not found." : "Could not load this page.");
      return;
    }
    const staticExt = path.extname(filePath).toLowerCase();
    const cacheHeaders = [".html", ".css", ".js"].includes(staticExt) ? { "Cache-Control": "no-cache" } : {};
    res.writeHead(200, { "Content-Type": mimeTypes[staticExt] || "application/octet-stream", ...cacheHeaders, "X-Content-Type-Options": "nosniff", "Referrer-Policy": "strict-origin-when-cross-origin", "X-Frame-Options": "DENY" });
    res.end(data);
  });
}

const server = http.createServer(async (req, res) => {
  for (const [name, value] of Object.entries(SECURITY_HEADERS)) res.setHeader(name, value);
  try {
    const url = new URL(req.url, "http://localhost");
    if (url.pathname === "/mcp") return await handleMcpRequest(req, res);
    if (url.pathname.startsWith("/api/")) return await api(req, res, url);
    if (req.method !== "GET" && req.method !== "HEAD") { res.writeHead(405, { Allow: "GET, HEAD" }); res.end("Method not allowed."); return; }
    const routePath = url.pathname.replace(/\/+$/, "").toLowerCase() || "/";
    const wantsAdmin = routePath === "/lmh-admin" || routePath.startsWith("/admin/");
    const wantsCustomer = ["/my-account", "/checkout", "/login", "/register", "/verify"].includes(routePath);
    if (wantsAdmin || wantsCustomer) {
      const current = await getSession(req);
      const roleSwitch = current && ((wantsAdmin && current.user.role === "customer") || (wantsCustomer && current.user.role === "admin"));
      if (roleSwitch) {
        const token = parseCookies(req.headers.cookie).sid;
        await dbPool.execute("DELETE FROM app_sessions WHERE token_hash=?", [hashToken(token)]);
        res.setHeader("Set-Cookie", "sid=; HttpOnly; Secure; SameSite=Lax; Path=/; Max-Age=0");
        if (wantsAdmin && routePath !== "/lmh-admin") {
          res.writeHead(302, { Location: "/lmh-admin", "Cache-Control": "no-store" });
          res.end();
          return;
        }
      }
    }
    return serveStatic(res, url.pathname, url.search);
  } catch (error) {
    console.error("Request failed:", error.message);
    if (!res.headersSent) sendError(res, error.status || 500, error.status ? error.message : "Something went wrong. Please try again.");
    else res.end();
  }
});
server.listen(Number(process.env.PORT || 3000), "0.0.0.0", () => {
  console.log("LuMekH is listening on port " + (process.env.PORT || 3000));
  if (dbConfigured) initializeDatabase();
});
process.on("SIGTERM", async () => {
  server.close();
  if (dbPool) await dbPool.end().catch(() => {});
  process.exit(0);
});
