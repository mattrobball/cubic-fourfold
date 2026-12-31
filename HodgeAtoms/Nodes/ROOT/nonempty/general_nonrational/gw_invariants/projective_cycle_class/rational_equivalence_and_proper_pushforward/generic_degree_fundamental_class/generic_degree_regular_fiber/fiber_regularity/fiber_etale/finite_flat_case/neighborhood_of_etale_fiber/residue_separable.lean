module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.Separable
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- If the fiber of a morphism locally of finite type over `f x` is formally unramified over the
residue field of `f x`, then the residue field of the local ring at `x` is a separable extension of
the residue field of the local ring at `f x`, through the map induced by the stalk map. -/
@[blueprint "unramified_fiber_residue_separable"]
theorem isSeparable_residueField_of_formallyUnramified_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X)
    (h : FormallyUnramified (f.fiberToSpecResidueField (f x))) :
    letI := (f.stalkMap x).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    Algebra.IsSeparable (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) := by
  set q := f.fiberToSpecResidueField (f x)
  set ι := f.fiberι (f x)
  set φ := Y.fromSpecResidueField (f x)
  have : LocallyOfFiniteType q :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField (f x))))
  have key : ∀ z : f.fiber (f x),
      letI := (f.residueFieldMap (ι z)).hom.toAlgebra
      Algebra.IsSeparable (Y.residueField (f (ι z))) (X.residueField (ι z)) := by
    intro z
    -- the residue field extension of the fiber projection at `z` is separable
    have hd : letI := (q.residueFieldMap z).hom.toAlgebra
        Algebra.IsSeparable ((Spec (Y.residueField (f x))).residueField (q z))
          ((f.fiber (f x)).residueField z) := by
      letI := (q.stalkMap z).hom.toAlgebra
      have := Scheme.Hom.isLocalHom_stalkMap_toAlgebra q z
      have := Scheme.Hom.essFiniteType_stalkMap_toAlgebra q z
      have := Scheme.Hom.formallyUnramified_stalkMap_toAlgebra q z
      letI := (q.residueFieldMap z).hom.toAlgebra
      exact Algebra.IsSeparable.of_equiv_equiv
        (RingEquiv.refl (IsLocalRing.ResidueField
          ((Spec (Y.residueField (f x))).presheaf.stalk (q z))) :
          IsLocalRing.ResidueField ((Spec (Y.residueField (f x))).presheaf.stalk (q z)) ≃+*
            (Spec (Y.residueField (f x))).residueField (q z))
        (RingEquiv.refl (IsLocalRing.ResidueField ((f.fiber (f x)).presheaf.stalk z)) :
          IsLocalRing.ResidueField ((f.fiber (f x)).presheaf.stalk z) ≃+*
            (f.fiber (f x)).residueField z)
        (by
          ext a
          obtain ⟨b, rfl⟩ := (Spec (Y.residueField (f x))).residue_surjective (q z) a
          rfl)
    have h₁ : f (ι z) = φ (q z) := by
      change (ι ≫ f) z = (q ≫ φ) z
      rw [Scheme.Hom.fiber_fac]
    have heq : f.residueFieldMap (ι z) ≫ ι.residueFieldMap z =
        (Y.residueFieldCongr h₁).hom ≫ φ.residueFieldMap (q z) ≫ q.residueFieldMap z := by
      rw [← Scheme.residueFieldMap_comp, Scheme.Hom.residueFieldMap_congr (f.fiber_fac (f x)),
        Scheme.residueFieldMap_comp]
      rfl
    have hφ : Function.Surjective (φ.residueFieldMap (q z)).hom := by
      intro a
      obtain ⟨b, rfl⟩ := (Spec (Y.residueField (f x))).residue_surjective (q z) a
      obtain ⟨c, rfl⟩ := φ.stalkMap_surjective (q z) b
      refine ⟨Y.residue _ c, ?_⟩
      rw [← CommRingCat.comp_apply, Scheme.residue_residueFieldMap, CommRingCat.comp_apply]
    let c := (Y.residueFieldCongr h₁).hom ≫ φ.residueFieldMap (q z)
    have hc : Function.Bijective c.hom := by
      refine ⟨c.hom.injective, ?_⟩
      rw [CommRingCat.hom_comp]
      exact hφ.comp (ConcreteCategory.bijective_of_isIso (Y.residueFieldCongr h₁).hom).2
    letI : Algebra (Y.residueField (f (ι z))) (X.residueField (ι z)) :=
      (f.residueFieldMap (ι z)).hom.toAlgebra
    letI : Algebra (X.residueField (ι z)) ((f.fiber (f x)).residueField z) :=
      (ι.residueFieldMap z).hom.toAlgebra
    letI : Algebra (Y.residueField (f (ι z))) ((f.fiber (f x)).residueField z) :=
      (c ≫ q.residueFieldMap z).hom.toAlgebra
    have : IsScalarTower (Y.residueField (f (ι z))) (X.residueField (ι z))
        ((f.fiber (f x)).residueField z) := by
      refine IsScalarTower.of_algebraMap_eq' ?_
      simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, heq, c, Category.assoc]
    letI := (q.residueFieldMap z).hom.toAlgebra
    have : Algebra.IsSeparable (Y.residueField (f (ι z))) ((f.fiber (f x)).residueField z) := by
      refine Algebra.IsSeparable.of_equiv_equiv (RingEquiv.ofBijective c.hom hc).symm
        (RingEquiv.refl _) ?_
      ext a
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp,
        RingHom.coe_coe, RingEquiv.coe_refl, id_eq]
      congr 1
      exact (RingEquiv.ofBijective c.hom hc).apply_symm_apply a
    exact Algebra.isSeparable_tower_bot_of_isSeparable _ _ ((f.fiber (f x)).residueField z)
  have hx := key (f.asFiber x)
  rw [Scheme.Hom.fiberι_asFiber] at hx
  letI := (f.residueFieldMap x).hom.toAlgebra
  haveI : Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x) := hx
  letI := (f.stalkMap x).hom.toAlgebra
  have := Scheme.Hom.isLocalHom_stalkMap_toAlgebra f x
  exact Algebra.IsSeparable.of_equiv_equiv
    (RingEquiv.refl (Y.residueField (f x)) :
      Y.residueField (f x) ≃+* IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
    (RingEquiv.refl (X.residueField x) :
      X.residueField x ≃+* IsLocalRing.ResidueField (X.presheaf.stalk x))
    (by
      ext a
      obtain ⟨b, rfl⟩ := Y.residue_surjective (f x) a
      rfl)

end HodgeAtoms
