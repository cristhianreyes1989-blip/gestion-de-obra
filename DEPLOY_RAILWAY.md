# Gestión de Obra en Railway

Esta rama se creó específicamente para publicar en Railway sin modificar ni redeplegar el servicio de Render.

1. Conectar el proyecto Railway al repositorio privado de GitHub y elegir la rama `deploy/railway`.
2. Usar el Dockerfile de esta rama, sin sobrescribir el comando de inicio.
3. Crear y conectar un volumen persistente al servicio, con ruta de montaje `/data`.
4. Generar el dominio público HTTPS en Settings > Networking > Public Networking.
5. Configurar la variable privada `OBRA_ADMIN_PASSWORD` (12 a 128 caracteres). No colocar contraseñas en Git.
6. Configurar el healthcheck HTTP en `/ingresar`. Railway provee el puerto, el dominio y la ruta del volumen.
7. Verificar el inicio y crear un registro de prueba; reiniciar una vez y confirmar que sigue disponible antes de usar datos reales.

La aplicación exige un montaje real del volumen; no arranca si falta o si no tiene permisos de escritura. Las cinco bases SQLite se almacenan en dicho volumen. La copia en Render no se elimina: los registros existentes necesitan migración o respaldo por separado, y no se garantiza recuperar los registros que Render ya haya borrado.

El espacio disponible dependerá del plan y del volumen. Evitar datos reales hasta verificar el montaje, la persistencia y el presupuesto de uso.
