"""Build the one-page paper with a local Lean attachment, or check it."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from pypdf.generic import (ArrayObject, DecodedStreamObject, DictionaryObject,
                           NameObject as N, NumberObject, RectangleObject,
                           TextStringObject as Str)

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "ToRecognizeOne.lean"
PAPER = HERE / "To-Recognize-One.pdf"
STAMP = "a4f4d6ea86c909a5b7f7b7e800c8db6cd31746a596c940c9a9580898087f4b36"
URLS = {"https://doi.org/10.5281/zenodo.25613490",
        "https://doi.org/10.4213/im9579e",
        "https://arxiv.org/pdf/2612.29842v1#page=7"}


def check(test, message):
    if not test:
        raise ValueError(message)


def attach(tex_pdf, target):
    import pdfplumber
    with pdfplumber.open(tex_pdf) as doc:
        page, = doc.pages
        box, = page.search(SOURCE.name, regex=False, return_chars=False)
        x, y, xx, yy = (box["x0"], page.height - box["bottom"],
                        box["x1"], page.height - box["top"])
    writer = PdfWriter(clone_from=tex_pdf)
    file = writer.add_attachment(SOURCE.name, SOURCE.read_bytes())
    file.description = Str("Lean 4.19.0 proof")
    file.subtype = N("/text/plain")
    file.size = NumberObject(SOURCE.stat().st_size)
    # Keep the typeset filename visible instead of drawing a paperclip over it.
    blank = DecodedStreamObject()
    blank.set_data(b"q Q")
    blank.update({N("/Type"): N("/XObject"), N("/Subtype"): N("/Form"),
                  N("/BBox"): RectangleObject([0, 0, xx - x, yy - y]),
                  N("/Resources"): DictionaryObject()})
    annotation = DictionaryObject({
        N("/Type"): N("/Annot"), N("/Subtype"): N("/FileAttachment"),
        N("/Contents"): Str(SOURCE.name), N("/F"): NumberObject(4),
        N("/Rect"): RectangleObject([x, y, xx, yy]),
        N("/FS"): file.pdf_object.indirect_reference,
        N("/AP"): DictionaryObject({N("/N"): writer._add_object(blank)})})
    writer.pages[0].setdefault(N("/Annots"), ArrayObject()).append(
        writer._add_object(annotation))
    writer.write(target)


def validate(path):
    data = SOURCE.read_bytes()
    check(sha256(data).hexdigest() == STAMP, "Lean source differs from the checked version")
    pdf = PdfReader(path)
    check(len(pdf.pages) == 1, "Expected one page")
    check(pdf.metadata.author == "Marek Španěl", "Author differs")
    check(pdf.metadata.title == "To recognize one, we must count to two.", "Title differs")
    check(set(pdf.attachments) == {SOURCE.name}, "Attachment names differ")
    check(pdf.attachments[SOURCE.name] == [data], "PDF proof differs")
    annotations = [a.get_object() for a in pdf.pages[0]["/Annots"]]
    link, = [a for a in annotations if a["/Subtype"] == "/FileAttachment"]
    check(link["/FS"]["/EF"]["/F"].get_data() == data, "Proof annotation differs")
    check({a["/A"]["/URI"] for a in annotations if "/A" in a} == URLS, "Links differ")
    print("One page, three links, matching proof", sha256(data).hexdigest())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="rebuild with Tectonic")
    parser.add_argument("--tectonic", default="tectonic")
    parser.add_argument("--cached", action="store_true")
    args = parser.parse_args()
    if args.build:
        with TemporaryDirectory(dir=HERE) as work:
            command = [args.tectonic, "--untrusted", "-o", work]
            if args.cached:
                command.append("--only-cached")
            subprocess.run(command + [str(PAPER.with_suffix(".tex"))], check=True)
            built = Path(work) / "attached.pdf"
            attach(Path(work) / PAPER.name, built)
            validate(built)
            built.replace(PAPER)
    else:
        validate(PAPER)
