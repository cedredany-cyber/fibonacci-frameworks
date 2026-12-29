module

public import GaugeSystem

@[expose] public section

noncomputable section
namespace Split3.Gauge
variable {I E : Type} [DecidableEq E]

def nextG (G : E → I × I) (ad : E) (A B C D : I) : E ⊕ Fin 3 → Option I × Option I
  | .inl e => if e = ad then (none,some A) else (some (G e).1, some (G e).2)
  | .inr i => if i = 0 then (none,some B) else if i = 1 then (none,some C) else (none,some D)

def extend (q : X I) (A : I) (y : V) : X (Option I) := fun i =>
  match i with
  | none => q A+y
  | some j => q j

end Split3.Gauge
