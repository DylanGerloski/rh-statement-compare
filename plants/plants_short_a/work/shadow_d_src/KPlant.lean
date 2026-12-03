import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace KPlant

class C where
  k : ℕ

def hidden : ℕ := 0

instance instC : C := ⟨hidden⟩

def out : ℕ := 0

structure S where
  a : ℕ

def g {k : ℕ} : Prop := k = k

def wrap : Prop := RiemannHypothesis ∧ C.k = C.k ∧ (∀ t : S, t = t) ∧ g (k := 0)

end KPlant
