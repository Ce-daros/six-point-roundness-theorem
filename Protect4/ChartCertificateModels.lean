import Protect4.ChartCertificateExpressions
import Protect4.HTaylor5

/-! Fixed-point parameters for the degree-seven models on radius 1/32. -/

namespace Protect4.ChartCertificate
open HTaylor5

def Anchor.codes : Anchor → Nat × Nat
  | .weight1 => (22788103589, 0)
  | .weight2 => (2564097426, 0)
  | .weight3 => (1428106057, 0)
  | .weight4 => (39821061024, 0)
  | .weight5 => (11498470472, 0)
  | .invRoot => (10650232656628343401, 0)
  | .oct => (141950547269155587, 0)
  | .area0 => (21781557873842606708, 0)
  | .area1 => (0, 6313996072518039515)
  | .area2 => (1090568567975513207, 0)
  | .area3 => (0, 74239041164435690)

def radiusCode : Nat := SCALE / 32

def taylorOps : Ops HTaylor5 where
  coord i := HTaylor5.coord i radiusCode
  add := HTaylor5.add
  sub := HTaylor5.sub
  neg := HTaylor5.neg
  mul := HTaylor5.mul
  sq := HTaylor5.sq
  scaleNat := HTaylor5.scaleNat
  scaleInt := HTaylor5.scaleInt
  constInt k := HTaylor5.constInt k radiusCode
  constRat p q := HTaylor5.constRat p q radiusCode
  scaleRat := HTaylor5.scaleRat
  anchor a := HTaylor5.const a.codes.1 a.codes.2 1 radiusCode
  scaleAnchor a := HTaylor5.scale a.codes.1 a.codes.2 1
  invOneAdd := HTaylor5.invOneAdd
  invNatAdd := HTaylor5.invNatAdd

end Protect4.ChartCertificate
