# Reproducible environment for the formal checks and the companion notebook.
#   docker build -t spacetime-molecules .
#   docker run --rm -v "$PWD":/work -w /work spacetime-molecules ./verify.sh
FROM ubuntu:24.04
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      coq curl ca-certificates git python3 python3-pip python3-venv && rm -rf /var/lib/apt/lists/*
# Lean 4 (core only); grind needs >= 4.22
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
 && sh /tmp/elan-init.sh -y --default-toolchain leanprover/lean4:v4.24.0
ENV PATH="/root/.elan/bin:${PATH}"
RUN pip3 install --break-system-packages numpy scipy sympy matplotlib nbformat nbconvert ipykernel
