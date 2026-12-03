import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace KPlant

class C where
  k : ℕ

instance instC : C := ⟨0⟩

def out : ℕ := 0

structure S where
  a : ℕ

def viaImplicit : ℕ := 0

def g {k : ℕ} : Prop := k = k

def wrap : Prop := RiemannHypothesis ∧ C.k = C.k ∧ (∀ t : S, t = t) ∧ g (k := viaImplicit)

end KPlant
