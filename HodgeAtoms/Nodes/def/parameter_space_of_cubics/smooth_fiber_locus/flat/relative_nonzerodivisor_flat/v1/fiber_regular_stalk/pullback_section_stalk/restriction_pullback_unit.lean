module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Restriction, pullback, and the structure-sheaf unit

The comparison is the prescribed composite of Mathlib's restriction/pullback
comparison, composition comparisons, and equality transport.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.restriction_pullback_unit"]
theorem restriction_pullback_unit {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) :
    let i := U.ι
    let j := (g ⁻¹ᵁ U).ι
    let h := g ∣_ U
    let T := fun M : X.Modules ↦
      (restrictFunctorIsoPullback j).app ((pullback g).obj M) ≪≫
        (pullbackComp j g).app M ≪≫
        (pullbackCongr (morphismRestrict_ι g U).symm).app M ≪≫
        ((pullbackComp h i).app M).symm ≪≫
        (pullback h).mapIso ((restrictFunctorIsoPullback i).app M).symm
    (∀ (M N : X.Modules) (f : M ⟶ N),
      (restrictFunctor j).map ((pullback g).map f) ≫ (T N).hom =
        (T M).hom ≫ (pullback h).map ((restrictFunctor i).map f)) ∧
    ((T (SheafOfModules.unit X.ringCatSheaf)).hom ≫
        (pullback h).map (restrictUnitIso i).hom ≫
          ((pullbackPushforwardAdjunction h).homEquiv _ _).symm
          (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) =
      (restrictFunctor j).map (((pullbackPushforwardAdjunction g).homEquiv _ _).symm
          (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)) ≫
        (restrictUnitIso j).hom) := by
  constructor
  · intro M N f
    exact (Functor.isoWhiskerLeft (pullback g)
      (restrictFunctorIsoPullback (g ⁻¹ᵁ U).ι) ≪≫
        pullbackComp (g ⁻¹ᵁ U).ι g ≪≫
        pullbackCongr (morphismRestrict_ι g U).symm ≪≫
        (pullbackComp (g ∣_ U) U.ι).symm ≪≫
        Functor.isoWhiskerRight (restrictFunctorIsoPullback U.ι).symm
          (pullback (g ∣_ U))).hom.naturality f
  · have hrestrict : ∀ {A B : Scheme.{u}} (k : A ⟶ B) [IsOpenImmersion k],
        (restrictFunctorIsoPullback k).hom.app (SheafOfModules.unit B.ringCatSheaf) ≫
          ((pullbackPushforwardAdjunction k).homEquiv _ _).symm
          (SheafOfModules.unitToPushforwardObjUnit k.toRingCatSheafHom) =
        (restrictUnitIso k).hom := by
      intro A B k _
      apply ((restrictAdjunction k).homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_right]
      change (restrictAdjunction k).homEquiv _ _
          (((restrictAdjunction k).leftAdjointUniq
            (pullbackPushforwardAdjunction k)).hom.app _) ≫ _ = _
      rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
      change (pullbackPushforwardAdjunction k).homEquiv _ _
          (((pullbackPushforwardAdjunction k).homEquiv _ _).symm
          (SheafOfModules.unitToPushforwardObjUnit k.toRingCatSheafHom)) = _
      rw [Equiv.apply_symm_apply]
      rw [Adjunction.homEquiv_apply]
      apply AlgebraicGeometry.Scheme.Modules.hom_ext
      intro V
      apply ConcreteCategory.hom_ext
      intro x
      change k.app V x = (k.appIso (k ⁻¹ᵁ V)).hom
        (B.presheaf.map (homOfLE (k.image_preimage_le V)).op x)
      have he := k.app_appIso_inv V
      have he' := congrArg (fun t ↦ t ≫ (k.appIso (k ⁻¹ᵁ V)).hom) he
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at he'
      exact ConcreteCategory.congr_hom he' x
    have hcomp : ∀ {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C),
        (pullbackComp a b).hom.app (SheafOfModules.unit C.ringCatSheaf) ≫
            ((pullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _).symm
          (SheafOfModules.unitToPushforwardObjUnit (a ≫ b).toRingCatSheafHom) =
          (pullback a).map (((pullbackPushforwardAdjunction b).homEquiv _ _).symm
          (SheafOfModules.unitToPushforwardObjUnit b.toRingCatSheafHom)) ≫
            ((pullbackPushforwardAdjunction a).homEquiv _ _).symm
          (SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom) := by
      intro A B C a b
      have hmate (M : C.Modules) (N : A.Modules)
          (m : (pullback a).obj ((pullback b).obj M) ⟶ N) :
          (pullbackPushforwardAdjunction (a ≫ b)).homEquiv M N
              ((pullbackComp a b).inv.app M ≫ m) =
            ((pullbackPushforwardAdjunction b).comp
              (pullbackPushforwardAdjunction a)).homEquiv M N m ≫
                (pushforwardComp a b).hom.app N := by
        rw [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc]
        have hc := unit_conjugateEquiv
          ((pullbackPushforwardAdjunction b).comp (pullbackPushforwardAdjunction a))
          (pullbackPushforwardAdjunction (a ≫ b)) (pullbackComp a b).inv M
        rw [conjugateEquiv_pullbackComp_inv] at hc
        rw [← hc, Category.assoc, ← (pushforwardComp a b).hom.naturality]
        rfl
      apply (cancel_epi ((pullbackComp a b).inv.app
        (SheafOfModules.unit C.ringCatSheaf))).mp
      rw [Iso.inv_hom_id_app_assoc]
      apply ((pullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _).injective
      rw [Equiv.apply_symm_apply, hmate, Adjunction.comp_homEquiv]
      change SheafOfModules.unitToPushforwardObjUnit (a ≫ b).toRingCatSheafHom =
        (pullbackPushforwardAdjunction b).homEquiv _ _
          ((pullbackPushforwardAdjunction a).homEquiv _ _
            ((pullback a).map
              (((pullbackPushforwardAdjunction b).homEquiv _ _).symm
                (SheafOfModules.unitToPushforwardObjUnit b.toRingCatSheafHom)) ≫
              ((pullbackPushforwardAdjunction a).homEquiv _ _).symm
                (SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom))) ≫
          (pushforwardComp a b).hom.app (SheafOfModules.unit A.ringCatSheaf)
      rw [Adjunction.homEquiv_naturality_left,
        Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right,
        Equiv.apply_symm_apply]
      apply AlgebraicGeometry.Scheme.Modules.hom_ext
      intro V
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    have hcongr : ∀ {A B : Scheme.{u}} {a b : A ⟶ B} (hab : a = b),
        (pullbackCongr hab).hom.app (SheafOfModules.unit B.ringCatSheaf) ≫
          ((pullbackPushforwardAdjunction b).homEquiv _ _).symm
            (SheafOfModules.unitToPushforwardObjUnit b.toRingCatSheafHom) =
          ((pullbackPushforwardAdjunction a).homEquiv _ _).symm
            (SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom) := by
      intro A B a b hab
      subst b
      change (𝟙 _) ≫ _ = _
      exact Category.id_comp _
    let i := U.ι
    let j := (g ⁻¹ᵁ U).ι
    let h := g ∣_ U
    let O := fun S : Scheme.{u} ↦ (SheafOfModules.unit S.ringCatSheaf : S.Modules)
    let u : {A B : Scheme.{u}} → (k : A ⟶ B) → (pullback k).obj (O B) ⟶ O A :=
      fun k ↦ ((pullbackPushforwardAdjunction k).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit k.toRingCatSheafHom)
    change ((restrictFunctorIsoPullback j).hom.app ((pullback g).obj (O X)) ≫
        (pullbackComp j g).hom.app (O X) ≫
        (pullbackCongr (morphismRestrict_ι g U).symm).hom.app (O X) ≫
        (pullbackComp h i).inv.app (O X) ≫
        (pullback h).map ((restrictFunctorIsoPullback i).inv.app (O X))) ≫
        (pullback h).map (restrictUnitIso i).hom ≫ u h =
      (restrictFunctor j).map (u g) ≫ (restrictUnitIso j).hom
    repeat' rw [Category.assoc]
    rw [← Functor.map_comp_assoc, ← hrestrict i, Iso.inv_hom_id_app_assoc]
    rw [← hcomp h i, Iso.inv_hom_id_app_assoc, hcongr, hcomp j g]
    rw [← Category.assoc, ← (restrictFunctorIsoPullback j).hom.naturality]
    rw [Category.assoc, hrestrict]

end HodgeAtoms
