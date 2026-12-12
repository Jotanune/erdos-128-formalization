import Projection.Anchor
import Projection.Saved

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def baseD : Array ℕ := bundleData% "data/projection/rootD.bin" 99 1897
def pivotD (i d : ℕ) := (baseD[i]?.getD 0 >>> (88*(pos d 8)))%2^88
def scanD := inspect 8 Host.Plain.book8 h9 frame810 pivotD readD
def traceD := Witnessed 8 Host.Plain.book8 h9 frame810 pivotD readD

def baseF : Array ℕ := bundleData% "data/projection/rootF.bin" 396 1897
def pivotF (i d : ℕ) := (baseF[i]?.getD 0 >>> (88*(pairIndex 9 (pos d 7) (pos d 8))))%2^88
def scanF := inspect 7 Host.Plain.book7 h9 frame711 pivotF readF
def traceF := Witnessed 7 Host.Plain.book7 h9 frame711 pivotF readF

def baseM : Array ℕ := bundleData% "data/projection/rootM.bin" 495 12172
def pivotM (i d : ℕ) := (baseM[i]?.getD 0 >>> (88*(pairIndex 10 (pos d 8) (pos d 9))))%2^88
def scanM := inspect 8 Host.Plain.book8 h10 frame811 pivotM readM
def traceM := Witnessed 8 Host.Plain.book8 h10 frame811 pivotM readM

end L128.Bound23.Price.Projection
