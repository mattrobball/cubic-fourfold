module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_regular_base_change
import Mathlib.Algebra.Category.Ring.Constructions

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- A weakly regular sequence whose initial segments have flat quotients stays weakly regular after
base change. -/
theorem isWeaklyRegular_pushout_of_flatPrefixes {R R' A A' : Type u} [CommRing R] [CommRing R']
    [CommRing A] [CommRing A'] (ρ : R →+* A) (φ : R →+* R') (ρ' : R' →+* A') (χ : A →+* A')
    (sq : IsPushout (CommRingCat.ofHom ρ) (CommRingCat.ofHom φ) (CommRingCat.ofHom χ)
      (CommRingCat.ofHom ρ')) {c : ℕ} (r : Fin c → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hflat : ∀ j ≤ c, ((Ideal.Quotient.mk (Ideal.ofList ((List.ofFn r).take j))).comp ρ).Flat) :
    RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (χ ∘ r)) := by
  let _ : Algebra R A := ρ.toAlgebra
  let _ : Algebra R R' := φ.toAlgebra
  let e := (CommRingCat.isPushout_tensorProduct R R' A).isoIsPushout _ _ sq.flip
  have he : ∀ x : A, e.hom.hom ((1 : R') ⊗ₜ[R] x) = χ x := fun x =>
    ConcreteCategory.congr_hom
      ((CommRingCat.isPushout_tensorProduct R R' A).inr_isoIsPushout_hom _ _ sq.flip) x
  have h2 := isWeaklyRegular_of_tensorProduct_ringEquiv e.commRingCatIsoToRingEquiv
    (List.ofFn r) hreg (fun j hj => hflat j (by simpa using hj))
  rw [List.map_ofFn] at h2
  have h3 : (fun b => e.commRingCatIsoToRingEquiv ((1 : R') ⊗ₜ[R] b)) ∘ r = χ ∘ r :=
    funext fun j => he (r j)
  rwa [h3] at h2

end HodgeAtoms
