// خدمة بسيطة عشان المتصفح يقبل تثبيت اللعبة كتطبيق
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));
self.addEventListener('fetch', () => {});
