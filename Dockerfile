FROM python:3.14-slim
WORKDIR /app
ENV PYTHONUNBUFFERED=1 PYTHONDONTWRITEBYTECODE=1
COPY app.py start_railway.py ./
RUN python -m py_compile app.py start_railway.py
EXPOSE 8080
CMD ["python", "start_railway.py"]
