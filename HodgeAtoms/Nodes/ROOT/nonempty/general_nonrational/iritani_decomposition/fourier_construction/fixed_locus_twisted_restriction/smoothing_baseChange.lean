module
public import TauCeti.RingTheory.Node.BaseChange
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
open scoped TensorProduct
namespace HodgeAtoms

/-- The coordinate-preserving map of node models is cartesian, including
the specialization of the smoothing parameter to zero. -/
theorem bigJFixed_smoothing_baseChange {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {t : R} {u : S} (h : φ t = u) :
    IsPullback (Spec.algebraMap S (NodeAlgebra S u))
      (Spec.map (CommRingCat.ofHom (NodeAlgebra.mapRingHom φ h)))
      (Spec.map (CommRingCat.ofHom φ)) (Spec.algebraMap R (NodeAlgebra R t)) := by
  subst u
  let := φ.toAlgebra
  let e := NodeAlgebra.baseChange (S := S) t
  apply isPullback_SpecMap_of_isPushout
  refine (CommRingCat.isPushout_tensorProduct R S (NodeAlgebra R t)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso
    (by simp) (by simp) ?_ ?_
  · ext s
    exact e.commutes s
  · ext a
    change e (1 ⊗ₜ[R] a) = _
    rw [show e (1 ⊗ₜ[R] a) = _ from NodeAlgebra.baseChange_tmul t (1 : S) a, one_smul]
    rfl

end HodgeAtoms
