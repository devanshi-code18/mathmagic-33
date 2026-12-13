#!/bin/sh
# Render the explainer (cards from video_cards.json) and encode browser-playable VP9 WebM, limited (tv) range.
# Needs: python3 -m pip install --user matplotlib numpy imageio-ffmpeg
cd "$(dirname "$0")" && rm -rf video_frames && python3 video3.py render 16 || exit 1
FF=$(python3 -c "import imageio_ffmpeg; print(imageio_ffmpeg.get_ffmpeg_exe())")
"$FF" -y -hide_banner -loglevel error -framerate 30 -i video_frames/%05d.png -vf scale=out_range=tv,format=yuv420p \
  -c:v libvpx-vp9 -b:v 0 -crf 32 -row-mt 1 -deadline good -cpu-used 2 -color_range tv -an out/mm33_explainer.webm && echo out/mm33_explainer.webm
