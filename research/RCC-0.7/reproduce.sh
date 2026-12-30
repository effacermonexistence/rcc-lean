set -eu
export LEAN_PATH=.
bash check.sh
python negative.py
python examples.py
python verify.py
