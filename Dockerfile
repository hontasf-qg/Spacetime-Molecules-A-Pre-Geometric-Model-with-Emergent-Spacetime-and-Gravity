# Reproducible environment for the formal checks: Coq 8.18 and Lean 4.33.0.
# Build and run:  docker build -t molecular-wdw-verify . && docker run --rm molecular-wdw-verify
FROM coqorg/coq:8.18
USER root
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates git && rm -rf /var/lib/apt/lists/*
USER coq
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.0
ENV PATH="/home/coq/.elan/bin:${PATH}"
WORKDIR /home/coq/work
COPY --chown=coq:coq MolecularWDW.lean MolecularWDW.v verify.sh ./
CMD ["bash", "verify.sh"]
