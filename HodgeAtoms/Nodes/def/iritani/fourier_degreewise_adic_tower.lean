module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

public noncomputable section

namespace HodgeAtoms

open CategoryTheory Opposite

/-- In weight w, G w is spanned by words with i=0 and the n-th level by the
inverse image of the span of words with i+j≥n. The levels are decreasing in n.
Applied to the weight-w levels, TauCeti.ModuleTower.quotients gives the quotient
tower of G w and TauCeti.ModuleTower.quotientsπ gives the maps from G w onto it. -/
@[blueprint "fourier_degreewise_adic_tower"]
def fourierDegreewiseAdicTower {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (words : ℤ → ℕ → ℕ → Set V) :
    Σ' (G : ℤ → Submodule k V) (J : ∀ w, ℕ → Submodule k (G w)) (hJ : ∀ w, Antitone (J w)),
      ∀ w, Σ' (T : TauCeti.ModuleTower k) (_m : ∀ n, (G w) →ₗ[k] T.obj (op n)),
        T = TauCeti.ModuleTower.quotients (J w) (hJ w) := by
  let G (w : ℤ) := Submodule.span k {x | ∃ j, x ∈ words w 0 j}
  let filt (w : ℤ) (n : ℕ) :=
    (Submodule.span k {x | ∃ i j, n ≤ i+j ∧ x ∈ words w i j}).comap (G w).subtype
  have hanti : ∀ w, Antitone (filt w) :=
    fun w a b h => Submodule.comap_mono
      (Submodule.span_mono fun _ ⟨i,j,le,x⟩ => ⟨i,j,h.trans le,x⟩)
  exact ⟨G, filt, hanti, fun w =>
    ⟨TauCeti.ModuleTower.quotients (filt w) (hanti w),
     TauCeti.ModuleTower.quotientsπ (filt w) (hanti w), rfl⟩⟩

end HodgeAtoms
