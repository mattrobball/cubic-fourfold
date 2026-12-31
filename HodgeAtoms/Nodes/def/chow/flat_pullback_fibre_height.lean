module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

@[expose] public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace HodgeAtoms.Chow

/-- If `f : X ⟶ Y` has pure relative dimension `r` and `x` is a point no other point of its
fibre `f ⁻¹' {f x}` generizes to, then the corresponding point `f.asFiber x` of the `r`-dimensional
scheme-theoretic fibre has height `r`. -/
@[blueprint "flat_pullback_fibre_height"]
theorem height_asFiber_eq_of_maximal {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] (x : X)
    (hx : ∀ x' : X, f x' = f x → x' ⤳ x → x' = x) :
    Order.height (f.asFiber x) = (r : ℕ∞) := by
  have hmax : ∀ p' : f.fiber (f x), p' ⤳ f.asFiber x → p' = f.asFiber x := by
    intro p' hp'
    have hspec : f.fiberι (f x) p' ⤳ x := by
      have h2 : f.fiberι (f x) p' ⤳ f.fiberι (f x) (f.asFiber x) :=
        hp'.map_of_continuousAt
          ((Scheme.Hom.continuous (f.fiberι (f x))).continuousAt)
      rw [f.fiberι_asFiber x] at h2
      exact h2
    have hfx : f (f.fiberι (f x) p') = f x := (f.fiberHomeo (f x) p').property
    have hEq : f.fiberι (f x) p' = x := hx _ hfx hspec
    exact (f.fiberι (f x)).isEmbedding.injective
      (hEq.trans (f.fiberι_asFiber x).symm)
  obtain ⟨Z, hZ, hZsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({f.asFiber x} : Set (f.fiber (f x)))) isIrreducible_singleton.closure
  have hZirr : IsIrreducible Z := hZ.1
  have hZclosed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  have hgen : closure ({hZirr.genericPoint} : Set (f.fiber (f x))) = Z :=
    hZirr.closure_genericPoint hZclosed
  have hpZ : f.asFiber x ∈ Z :=
    hZsub (subset_closure (Set.mem_singleton (f.asFiber x)))
  have hspec : hZirr.genericPoint ⤳ f.asFiber x := by
    rw [specializes_iff_mem_closure, hgen]
    exact hpZ
  have hξ : hZirr.genericPoint = f.asFiber x := hmax _ hspec
  have hclosure_eq : closure ({f.asFiber x} : Set (f.fiber (f x))) = Z := by
    rw [← hξ]
    exact hgen
  have hdimZ : topologicalKrullDim (↥Z) = (r : WithBot ℕ∞) :=
    TauCeti.isPureDimensional_iff.mp
      (TauCeti.AlgebraicGeometry.PureRelativeDimension.isPureDimensional_fiber f (f x)) Z hZ
  have hW : (Order.height (f.asFiber x) : WithBot ℕ∞) = (r : WithBot ℕ∞) := by
    rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, hclosure_eq]
    exact hdimZ
  exact_mod_cast hW

end HodgeAtoms.Chow
