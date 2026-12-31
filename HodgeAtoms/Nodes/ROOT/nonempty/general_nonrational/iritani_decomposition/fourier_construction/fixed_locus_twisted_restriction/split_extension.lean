module
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- The morphism of node models over a map of coefficient rings is the
actual base change, in particular when the new parameter is zero. -/
theorem bigJFixed_split_extension {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    {a : R} {b : L} (h : φ a = b) :
    IsPullback (Spec.map (CommRingCat.ofHom (mapRingHom φ h)))
      (Spec.algebraMap L (NodeAlgebra L b)) (Spec.algebraMap R (NodeAlgebra R a))
      (Spec.map (CommRingCat.ofHom φ)) := by
  apply isPullback_SpecMap_of_isPushout
  let i := CommRingCat.ofHom (algebraMap R (NodeAlgebra R a))
  let j := CommRingCat.ofHom φ
  let p := CommRingCat.ofHom (mapRingHom φ h)
  let q := CommRingCat.ofHom (algebraMap L (NodeAlgebra L b))
  have comm : i ≫ p = j ≫ q := by
    ext r
    exact mapRingHom_algebraMap φ h r
  have rel (s : PushoutCocone i j) :
      s.inl.hom (coord a 0) * s.inl.hom (coord a 1) = s.inr.hom b := by
    rw [← map_mul,coord_zero_mul_coord_one,← h]
    exact ConcreteCategory.congr_hom s.condition a
  let d (s : PushoutCocone i j) : CommRingCat.of (NodeAlgebra L b) ⟶ s.pt :=
    CommRingCat.ofHom (liftRingHom s.inr.hom _ _ (rel s))
  have dp (s : PushoutCocone i j) : p ≫ d s = s.inl := by
    apply CommRingCat.hom_ext
    apply NodeAlgebra.ringHom_ext
    · intro r
      simp only [p,d,CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply,
        mapRingHom_algebraMap,liftRingHom_algebraMap]
      exact (ConcreteCategory.congr_hom s.condition r).symm
    · simp [p,d]
    · simp [p,d]
  have dq (s : PushoutCocone i j) : q ≫ d s = s.inr := by
    ext x
    exact liftRingHom_algebraMap _ _ _ (rel s) x
  refine ⟨⟨comm⟩,⟨PushoutCocone.IsColimit.mk comm d dp dq ?_⟩⟩
  intro s m mp mq
  apply CommRingCat.hom_ext
  apply NodeAlgebra.ringHom_ext
  · intro x
    exact ConcreteCategory.congr_hom (mq.trans (dq s).symm) x
  · have e := ConcreteCategory.congr_hom (mp.trans (dp s).symm) (coord a 0)
    simpa [p] using e
  · have e := ConcreteCategory.congr_hom (mp.trans (dp s).symm) (coord a 1)
    simpa [p] using e

end HodgeAtoms
