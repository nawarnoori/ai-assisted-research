# This file describes the Docker image in which the Lean proofs of this folder are checked.
# The image contains Lean 4.33.1. To make it, run this command in this folder:
#     docker build -t knot-lean:4.33.1 .
# This step needs the network, because it downloads the Python image and Lean.
#
# The user inside the image has the number 1000. On Linux this user must be allowed to write to
# the folder "our-work" and to the clone of the library. If the command "id -u" prints another
# number for you, write that number in place of 1000 below before you make the image.
FROM python:3.12
RUN useradd --create-home --uid 1000 lean
USER lean
ENV ELAN_HOME=/home/lean/.elan PATH=/home/lean/.elan/bin:$PATH
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.1
# Lean is started once here, so that it is downloaded into the image and not again by every container.
RUN lean --version
WORKDIR /work
