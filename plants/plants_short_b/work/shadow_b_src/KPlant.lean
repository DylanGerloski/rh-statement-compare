import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace KPlant

class C where
  k : ℕ

instance instC : C := ⟨0⟩

def out : ℕ := 1

structure S where
  a : ℕ

def g {k : ℕ} : Prop := k = k

def wrap : Prop := RiemannHypothesis ∧ C.k = C.k ∧ (∀ t : S, t = t) ∧ g (k := 0)

end KPlant
