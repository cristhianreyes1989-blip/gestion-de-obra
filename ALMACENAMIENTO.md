# Migración a almacenamiento externo (sin cambiar el plan de Render)

Esta rama no está desplegada. No desplegar sobre la instancia gratuita hasta
agotar la recuperación de registros aún existentes y configurar el almacenamiento.

La aplicación usa el cliente oficial de libSQL para conectar las cinco bases
remotas independientes de Turso directamente. No usa la copia local efímera
como respaldo silencioso si la conexión remota falla. Las fotos originales
procesadas, los PDF persistidos y los datos de usuarios permanecen en sus
respectivas bases. Las claves se configuran únicamente en el entorno del
servidor, nunca en GitHub.

## Pasos de configuración

1. En un proyecto privado de Turso, crear cinco bases de datos libSQL (motor
   predeterminado) para usuarios, concreto, equipos, obra y acero, en una
   región cercana a la instancia de Render. Si existen copias recuperables de
   las bases SQLite originales, importar cada una en su base correspondiente
   antes de iniciar el aplicativo. No importar una base vacía encima de datos
   existentes.
2. En la configuración de entorno de Render, guardar
   `OBRA_STORAGE_MODE=turso`, y cinco parejas variables de conexión:

   | Base de datos | URL | Token |
   | --- | --- | --- |
   | Usuarios | OBRA_TURSO_USUARIOS_URL | OBRA_TURSO_USUARIOS_TOKEN |
   | Concreto | OBRA_TURSO_CONCRETO_URL | OBRA_TURSO_CONCRETO_TOKEN |
   | Equipos | OBRA_TURSO_EQUIPOS_URL | OBRA_TURSO_EQUIPOS_TOKEN |
   | Obra | OBRA_TURSO_OBRA_URL | OBRA_TURSO_OBRA_TOKEN |
   | Acero | OBRA_TURSO_ACERO_URL | OBRA_TURSO_ACERO_TOKEN |

   No compartir tokens en conversaciones, archivos, registros o el repositorio.
   Conservar las variables actuales de autenticación y origen.
3. Cambiar el comando de compilación de Render a
   `pip install -r requirements.txt && python -m py_compile app.py obra_storage.py`.
   El comando de inicio permanece `python app.py`.
4. Ejecutar las pruebas locales y luego verificar los cinco accesos remotos,
   los permisos, los registros recuperados y una creación de prueba antes de
   poner el aplicativo en uso. Confirmar que una segunda instancia puede leer
   los datos guardados por la primera. No confundir la prueba local con la
   verificación de la infraestructura real.
5. Publicar una vez verificado el almacenamiento. Mantener copias protegidas
   fuera de la infraestructura de producción y vigilar las cuotas gratuitas.

## Pruebas

```sh
pip install -r requirements.txt
python -m unittest test_timestamp test_storage
node test_photo.js
```

La prueba de almacenamiento usa temporalmente el mismo controlador libSQL
sobre archivos de prueba; no verifica red, credenciales o límites reales de Turso.
