module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pushforward_lax_monoidal
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_yoneda_tensor
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pullback_free_yoneda
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.iso_of_iso_on_free_yoneda
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.AlgebraicGeometry.Scheme

@[expose] public section
open CategoryTheory MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false

/-- The oplax monoidal map induced by the pullback-pushforward adjunction sends the unit image
of an elementary tensor to the tensor of the two unit images. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.formula"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.formula»
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (LM : (PresheafOfModules.pushforward
      (Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫
        (Functor.associator _ _ _).hom)).LaxMonoidal)
    (hμ : ∀ (M N : PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
      (U : (Opens X)ᵒᵖ)
      (m : M.obj (op ((Opens.map g.base).obj U.unop)))
      (n : N.obj (op ((Opens.map g.base).obj U.unop))),
      (LM.μ M N).app U (m ⊗ₜ[X.presheaf.obj U] n) =
        m ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj U.unop))] n)
    (P Q : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :
    let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫ (Functor.associator _ _ _).hom
    letI : (PresheafOfModules.pushforward φ).IsRightAdjoint := PresheafOfModules.instIsRightAdjointPushforward _
    let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
      (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
      (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    letI : (PresheafOfModules.pushforward φ).LaxMonoidal := LM
    letI : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
    ∀ (U : Opens X) (s : P.obj (op U)) (t : Q.obj (op U)),
      (Functor.OplaxMonoidal.δ F P Q).app (op ((Opens.map g.base).obj U))
          ((adj.unit.app (P ⊗ Q)).app (op U) (s ⊗ₜ[X.presheaf.obj (op U)] t)) =
        (show ↑((F.obj P).obj (op ((Opens.map g.base).obj U))) from (adj.unit.app P).app (op U) s) ⊗ₜ[
            Y.presheaf.obj (op ((Opens.map g.base).obj U))]
        (show ↑((F.obj Q).obj (op ((Opens.map g.base).obj U))) from (adj.unit.app Q).app (op U) t) := by
  dsimp only
  let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫
    (Functor.associator _ _ _).hom
  let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
    (Y.presheaf ⋙ forget₂ CommRingCat RingCat)
    (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
    (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat)
    (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let oplax := @Adjunction.leftAdjointOplaxMonoidal _ _ _ _ _ _ F
    (PresheafOfModules.pushforward φ) adj LM
  let hmon := @Adjunction.instIsMonoidal_1 _ _ _ _ _ _ F
    (PresheafOfModules.pushforward φ) adj LM
  intro U s t
  letI : CommRing ((X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U)) :=
    inferInstanceAs (CommRing (X.presheaf.obj (op U)))
  let st : (P ⊗ Q).obj (op U) := s ⊗ₜ[X.presheaf.obj (op U)] t
  have h := congrArg
    (fun f => f.app (op U) st)
    (@Adjunction.unit_app_tensor_comp_map_δ _ _ _ _ _ _ F
      (PresheafOfModules.pushforward φ) adj oplax LM hmon P Q)
  simp only [PresheafOfModules.comp_app] at h
  change
    (((adj.unit.app (P ⊗ Q)).app (op U) ≫
        ((PresheafOfModules.pushforward φ).map
          (Functor.OplaxMonoidal.δ F P Q)).app (op U)) st) =
      (((adj.unit.app P ⊗ₘ adj.unit.app Q).app (op U) ≫
        (LM.μ (F.obj P) (F.obj Q)).app (op U)) st) at h
  rw [ModuleCat.comp_apply] at h
  rw [← hμ (F.obj P) (F.obj Q) (op U)
    ((adj.unit.app P).app (op U) s) ((adj.unit.app Q).app (op U) t)]
  change
    (((PresheafOfModules.pushforward φ).map
        (Functor.OplaxMonoidal.δ F P Q)).app (op U))
        (((adj.unit.app (P ⊗ Q)).app (op U)) st) =
      (LM.μ (F.obj P) (F.obj Q)).app (op U)
        (((adj.unit.app P).app (op U) ⊗ₘ (adj.unit.app Q).app (op U)) st) at h
  rw [PresheafOfModules.pushforward_map_app_apply] at h
  have hmap :
      (((adj.unit.app P).app (op U) ⊗ₘ (adj.unit.app Q).app (op U)) st) =
        ((adj.unit.app P).app (op U) s) ⊗ₜ[X.presheaf.obj (op U)]
          ((adj.unit.app Q).app (op U) t) := rfl
  simpa only [hmap, st] using h

/-- The oplax monoidal map is invertible on the free presheaves represented by opens. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_case"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_case»
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (LM : (PresheafOfModules.pushforward
      (Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫
        (Functor.associator _ _ _).hom)).LaxMonoidal)
    (hμ : ∀ (M N : PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
      (U : (Opens X)ᵒᵖ)
      (m : M.obj (op ((Opens.map g.base).obj U.unop)))
      (n : N.obj (op ((Opens.map g.base).obj U.unop))),
      (LM.μ M N).app U (m ⊗ₜ[X.presheaf.obj U] n) =
        m ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj U.unop))] n)
    :
    let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫ (Functor.associator _ _ _).hom
    letI : (PresheafOfModules.pushforward φ).IsRightAdjoint := PresheafOfModules.instIsRightAdjointPushforward _
    let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
      (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
      (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    letI : (PresheafOfModules.pushforward φ).LaxMonoidal := LM
    letI : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
    (U V : Opens X) → IsIso (Functor.OplaxMonoidal.δ F
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U))
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj V))) := by
    dsimp only
    intro U V
    let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫ (Functor.associator _ _ _).hom
    let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
      (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
      (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    let oplax : F.OplaxMonoidal := @Adjunction.leftAdjointOplaxMonoidal _ _ _ _ _ _ F
      (PresheafOfModules.pushforward φ) adj LM
    let hmon : adj.IsMonoidal :=
      @Adjunction.instIsMonoidal_1 _ _ _ _ _ _ F (PresheafOfModules.pushforward φ) adj LM
    let PU : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U)
    let PV : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj V)
    let PW : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj (U ⊓ V))
    obtain ⟨eUV_X, heUV_X⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_yoneda_tensor» _ X.presheaf U V
    obtain ⟨eU, heU⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pullback_free_yoneda» g U
    obtain ⟨eV, heV⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pullback_free_yoneda» g V
    obtain ⟨eUVpull, heUVpull⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pullback_free_yoneda» g (U ⊓ V)
    obtain ⟨eUV_Y, heUV_Y⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_yoneda_tensor» _ Y.presheaf ((Opens.map g.base).obj U) ((Opens.map g.base).obj V)
    let eUp : F.obj PU ≅ (PresheafOfModules.free (Y.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj ((Opens.map g.base).obj U)) := eU
    let eVp : F.obj PV ≅ (PresheafOfModules.free (Y.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj ((Opens.map g.base).obj V)) := eV
    let eWp : F.obj PW ≅ (PresheafOfModules.free (Y.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj ((Opens.map g.base).obj (U ⊓ V))) := eUVpull
    let restIso : F.obj PW ≅ F.obj PU ⊗ F.obj PV :=
      eWp ≪≫ eUV_Y.symm ≪≫ (MonoidalCategory.tensorIso eUp.symm eVp.symm)
    let E : F.obj (PU ⊗ PV) ≅ F.obj PU ⊗ F.obj PV :=
      (F.mapIso eUV_X) ≪≫ restIso
    have hδT : adj.unit.app (PU ⊗ PV) ≫ (PresheafOfModules.pushforward φ).map (oplax.δ PU PV)
        = (adj.unit.app PU ⊗ₘ adj.unit.app PV) ≫ LM.μ (F.obj PU) (F.obj PV) := by
      have h := @Adjunction.unit_app_tensor_comp_map_δ _ _ _ _ _ _ F
        (PresheafOfModules.pushforward φ) adj oplax LM hmon PU PV
      simpa only [PresheafOfModules.comp_app] using h
    have hδeq : oplax.δ PU PV = E.hom := by
      apply (adj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      rw [hδT]
      have hEhom : E.hom = F.map eUV_X.hom ≫ restIso.hom := rfl
      have hGmap : (PresheafOfModules.pushforward φ).map E.hom
          = (PresheafOfModules.pushforward φ).map (F.map eUV_X.hom) ≫ (PresheafOfModules.pushforward φ).map restIso.hom := by
        rw [hEhom, Functor.map_comp]
      have hnat0 := adj.unit.naturality eUV_X.hom
      simp only [Functor.id_map, Functor.comp_map] at hnat0
      have key : eUV_X.inv ≫ ((adj.unit.app PU ⊗ₘ adj.unit.app PV) ≫ LM.μ (F.obj PU) (F.obj PV))
          = adj.unit.app _ ≫ (PresheafOfModules.pushforward φ).map restIso.hom := by
        let hYU : ((Opens.map g.base).obj (U ⊓ V)) ≤ ((Opens.map g.base).obj U) :=
          (inf_le_left : ((Opens.map g.base).obj U ⊓ (Opens.map g.base).obj V) ≤ ((Opens.map g.base).obj U))
        let hYV : ((Opens.map g.base).obj (U ⊓ V)) ≤ ((Opens.map g.base).obj V) :=
          (inf_le_right : ((Opens.map g.base).obj U ⊓ (Opens.map g.base).obj V) ≤ ((Opens.map g.base).obj V))
        let yU : ((F.obj PU).obj (op ((Opens.map g.base).obj (U ⊓ V)))) :=
          (adj.unit.app PU).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_left))
        let yV : ((F.obj PV).obj (op ((Opens.map g.base).obj (U ⊓ V)))) :=
          (adj.unit.app PV).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_right))
        have htopU : eUp.inv.app (op ((Opens.map g.base).obj U)) (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj U)))
            = (adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U)) := by
          have h1 : eUp.inv.app (op ((Opens.map g.base).obj U))
                (eUp.hom.app (op ((Opens.map g.base).obj U)) ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U))))
              = (adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U)) := by
            have hrfl : eUp.inv.app (op ((Opens.map g.base).obj U))
                  (eUp.hom.app (op ((Opens.map g.base).obj U)) ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U))))
                = (eUp.hom ≫ eUp.inv).app (op ((Opens.map g.base).obj U)) ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U))) := rfl
            rw [hrfl, eUp.hom_inv_id]
            rfl
          have heU' : eUp.hom.app (op ((Opens.map g.base).obj U)) ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U)))
              = ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj U)) := heU
          rw [heU'] at h1
          exact h1
        have htopV : eVp.inv.app (op ((Opens.map g.base).obj V)) (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj V)))
            = (adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V)) := by
          have h1 : eVp.inv.app (op ((Opens.map g.base).obj V))
                (eVp.hom.app (op ((Opens.map g.base).obj V)) ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V))))
              = (adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V)) := by
            have hrfl : eVp.inv.app (op ((Opens.map g.base).obj V))
                  (eVp.hom.app (op ((Opens.map g.base).obj V)) ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V))))
                = (eVp.hom ≫ eVp.inv).app (op ((Opens.map g.base).obj V)) ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V))) := rfl
            rw [hrfl, eVp.hom_inv_id]
            rfl
          have heV' : eVp.hom.app (op ((Opens.map g.base).obj V)) ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V)))
              = ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj V)) := heV
          rw [heV'] at h1
          exact h1
        let iXU : (op U : (Opens X)ᵒᵖ) ⟶ op (U ⊓ V) := (homOfLE inf_le_left).op
        let iYU : (op ((Opens.map g.base).obj U) : (Opens Y)ᵒᵖ) ⟶ op ((Opens.map g.base).obj (U ⊓ V)) :=
          (homOfLE hYU).op
        have hnat_eU := PresheafOfModules.naturality_apply eUp.inv iYU (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj U)))
        have hnat_uU := PresheafOfModules.naturality_apply (adj.unit.app PU) iXU (ModuleCat.freeMk (𝟙 U))
        simp only [Functor.id_obj, Functor.comp_obj] at hnat_uU
        have hfreeYU : ((PresheafOfModules.free Y.ringCatSheaf.obj).obj (yoneda.obj ((Opens.map g.base).obj U))).map iYU
              (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj U)))
            = ModuleCat.freeMk (homOfLE hYU) := ModuleCat.freeDesc_apply _ _
        have hfreeXU : PU.map iXU (ModuleCat.freeMk (𝟙 U)) = ModuleCat.freeMk (homOfLE inf_le_left) :=
          ModuleCat.freeDesc_apply _ _
        have hpushU : (F.obj PU).map iYU ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U)))
            = ((PresheafOfModules.pushforward φ).obj (F.obj PU)).map iXU ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U))) := rfl
        have hresU : eUp.inv.app (op ((Opens.map g.base).obj (U ⊓ V)))
              (ModuleCat.freeMk (homOfLE hYU))
            = (adj.unit.app PU).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_left)) := by
          calc eUp.inv.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (homOfLE hYU))
              = eUp.inv.app (op ((Opens.map g.base).obj (U ⊓ V)))
                  ((((PresheafOfModules.free Y.ringCatSheaf.obj).obj (yoneda.obj ((Opens.map g.base).obj U))).map iYU)
                    (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj U)))) :=
                congrArg _ hfreeYU.symm
            _ = (F.obj PU).map iYU (eUp.inv.app (op ((Opens.map g.base).obj U)) (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj U)))) := hnat_eU
            _ = (F.obj PU).map iYU ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U))) :=
                congrArg _ htopU
            _ = ((PresheafOfModules.pushforward φ).obj (F.obj PU)).map iXU ((adj.unit.app PU).app (op U) (ModuleCat.freeMk (𝟙 U))) := hpushU
            _ = (adj.unit.app PU).app (op (U ⊓ V)) (PU.map iXU (ModuleCat.freeMk (𝟙 U))) := hnat_uU.symm
            _ = (adj.unit.app PU).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_left)) :=
                congrArg _ hfreeXU
        let iXV : (op V : (Opens X)ᵒᵖ) ⟶ op (U ⊓ V) := (homOfLE inf_le_right).op
        let iYV : (op ((Opens.map g.base).obj V) : (Opens Y)ᵒᵖ) ⟶ op ((Opens.map g.base).obj (U ⊓ V)) :=
          (homOfLE hYV).op
        have hnat_eV := PresheafOfModules.naturality_apply eVp.inv iYV (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj V)))
        have hnat_uV := PresheafOfModules.naturality_apply (adj.unit.app PV) iXV (ModuleCat.freeMk (𝟙 V))
        simp only [Functor.id_obj, Functor.comp_obj] at hnat_uV
        have hfreeYV : ((PresheafOfModules.free Y.ringCatSheaf.obj).obj (yoneda.obj ((Opens.map g.base).obj V))).map iYV
              (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj V)))
            = ModuleCat.freeMk (homOfLE hYV) := ModuleCat.freeDesc_apply _ _
        have hfreeXV : PV.map iXV (ModuleCat.freeMk (𝟙 V)) = ModuleCat.freeMk (homOfLE inf_le_right) :=
          ModuleCat.freeDesc_apply _ _
        have hpushV : (F.obj PV).map iYV ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V)))
            = ((PresheafOfModules.pushforward φ).obj (F.obj PV)).map iXV ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V))) := rfl
        have hresV : eVp.inv.app (op ((Opens.map g.base).obj (U ⊓ V)))
              (ModuleCat.freeMk (homOfLE hYV))
            = (adj.unit.app PV).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_right)) := by
          calc eVp.inv.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (homOfLE hYV))
              = eVp.inv.app (op ((Opens.map g.base).obj (U ⊓ V)))
                  ((((PresheafOfModules.free Y.ringCatSheaf.obj).obj (yoneda.obj ((Opens.map g.base).obj V))).map iYV)
                    (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj V)))) :=
                congrArg _ hfreeYV.symm
            _ = (F.obj PV).map iYV (eVp.inv.app (op ((Opens.map g.base).obj V)) (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj V)))) := hnat_eV
            _ = (F.obj PV).map iYV ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V))) :=
                congrArg _ htopV
            _ = ((PresheafOfModules.pushforward φ).obj (F.obj PV)).map iXV ((adj.unit.app PV).app (op V) (ModuleCat.freeMk (𝟙 V))) := hpushV
            _ = (adj.unit.app PV).app (op (U ⊓ V)) (PV.map iXV (ModuleCat.freeMk (𝟙 V))) := hnat_uV.symm
            _ = (adj.unit.app PV).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_right)) :=
                congrArg _ hfreeXV
        have hhomX : eUV_X.hom.app (op (U ⊓ V))
              (ModuleCat.freeMk (homOfLE inf_le_left) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ModuleCat.freeMk (homOfLE inf_le_right))
            = ModuleCat.freeMk (𝟙 (U ⊓ V)) := heUV_X (U ⊓ V) le_rfl
        have hinvX : eUV_X.inv.app (op (U ⊓ V)) (ModuleCat.freeMk (𝟙 (U ⊓ V)))
            = (ModuleCat.freeMk (homOfLE inf_le_left) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ModuleCat.freeMk (homOfLE inf_le_right)) := by
          have hcancel : eUV_X.inv.app (op (U ⊓ V)) (eUV_X.hom.app (op (U ⊓ V))
              (ModuleCat.freeMk (homOfLE inf_le_left) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ModuleCat.freeMk (homOfLE inf_le_right)))
              = (ModuleCat.freeMk (homOfLE inf_le_left) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ModuleCat.freeMk (homOfLE inf_le_right)) := by
            have hrfl : eUV_X.inv.app (op (U ⊓ V)) (eUV_X.hom.app (op (U ⊓ V))
                (ModuleCat.freeMk (homOfLE inf_le_left) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ModuleCat.freeMk (homOfLE inf_le_right)))
                = (eUV_X.hom ≫ eUV_X.inv).app (op (U ⊓ V))
                  (ModuleCat.freeMk (homOfLE inf_le_left) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ModuleCat.freeMk (homOfLE inf_le_right)) := rfl
            rw [hrfl, eUV_X.hom_inv_id]
            rfl
          rw [hhomX] at hcancel
          exact hcancel
        have hhomY : eUV_Y.hom.app (op ((Opens.map g.base).obj (U ⊓ V)))
              (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV))
            = ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj (U ⊓ V))) := heUV_Y ((Opens.map g.base).obj (U ⊓ V)) le_rfl
        have hinvY : eUV_Y.inv.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj (U ⊓ V))))
            = (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV)) := by
          have hcancel : eUV_Y.inv.app (op ((Opens.map g.base).obj (U ⊓ V))) (eUV_Y.hom.app (op ((Opens.map g.base).obj (U ⊓ V)))
              (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV)))
              = (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV)) := by
            have hrfl : eUV_Y.inv.app (op ((Opens.map g.base).obj (U ⊓ V))) (eUV_Y.hom.app (op ((Opens.map g.base).obj (U ⊓ V)))
                (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV)))
                = (eUV_Y.hom ≫ eUV_Y.inv).app (op ((Opens.map g.base).obj (U ⊓ V)))
                  (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV)) := rfl
            rw [hrfl, eUV_Y.hom_inv_id]
            rfl
          rw [hhomY] at hcancel
          exact hcancel
        have hepull : eWp.hom.app (op ((Opens.map g.base).obj (U ⊓ V)))
              ((adj.unit.app PW).app (op (U ⊓ V)) (ModuleCat.freeMk (𝟙 (U ⊓ V))))
            = ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj (U ⊓ V))) := heUVpull
        have hinvYsymm : eUV_Y.symm.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (𝟙 ((Opens.map g.base).obj (U ⊓ V))))
            = (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV)) := hinvY
        have hresUsymm : eUp.symm.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (homOfLE hYU))
            = (adj.unit.app PU).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_left)) := hresU
        have hresVsymm : eVp.symm.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (homOfLE hYV))
            = (adj.unit.app PV).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_right)) := hresV
        have hTensorU : ((adj.unit.app PU ⊗ₘ adj.unit.app PV).app (op (U ⊓ V)))
              (ModuleCat.freeMk (homOfLE inf_le_left) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ModuleCat.freeMk (homOfLE inf_le_right))
            = (((adj.unit.app PU).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_left))) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ((adj.unit.app PV).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_right)))) :=
          ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _
        have hmuX : (LM.μ (F.obj PU) (F.obj PV)).app (op (U ⊓ V))
              (((adj.unit.app PU).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_left))) ⊗ₜ[X.presheaf.obj (op (U ⊓ V))] ((adj.unit.app PV).app (op (U ⊓ V)) (ModuleCat.freeMk (homOfLE inf_le_right))))
            = (yU ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] yV) :=
          hμ _ _ _ _ _
        have hTensorY : (MonoidalCategory.tensorIso eUp.symm eVp.symm).hom.app (op ((Opens.map g.base).obj (U ⊓ V)))
              (ModuleCat.freeMk (homOfLE hYU) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] ModuleCat.freeMk (homOfLE hYV))
            = ((eUp.symm.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (homOfLE hYU))) ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] (eVp.symm.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) (ModuleCat.freeMk (homOfLE hYV)))) :=
          ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _
        have hL : ((eUV_X.inv ≫ ((adj.unit.app PU ⊗ₘ adj.unit.app PV) ≫ LM.μ (F.obj PU) (F.obj PV))).app (op (U ⊓ V))) (ModuleCat.freeMk (𝟙 (U ⊓ V)))
            = (yU ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] yV) := by
          have hunfold : ((eUV_X.inv ≫ ((adj.unit.app PU ⊗ₘ adj.unit.app PV) ≫ LM.μ (F.obj PU) (F.obj PV))).app (op (U ⊓ V))) (ModuleCat.freeMk (𝟙 (U ⊓ V)))
              = (LM.μ (F.obj PU) (F.obj PV)).app (op (U ⊓ V)) (((adj.unit.app PU ⊗ₘ adj.unit.app PV).app (op (U ⊓ V))) (eUV_X.inv.app (op (U ⊓ V)) (ModuleCat.freeMk (𝟙 (U ⊓ V))))) := rfl
          rw [hunfold, hinvX, hTensorU, hmuX]
        have hR : ((adj.unit.app PW ≫ (PresheafOfModules.pushforward φ).map restIso.hom).app (op (U ⊓ V))) (ModuleCat.freeMk (𝟙 (U ⊓ V)))
            = (yU ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj (U ⊓ V)))] yV) := by
          have hunfoldR : ((adj.unit.app PW ≫ (PresheafOfModules.pushforward φ).map restIso.hom).app (op (U ⊓ V))) (ModuleCat.freeMk (𝟙 (U ⊓ V)))
              = restIso.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) ((adj.unit.app PW).app (op (U ⊓ V)) (ModuleCat.freeMk (𝟙 (U ⊓ V)))) := rfl
          have hexpand : restIso.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) ((adj.unit.app PW).app (op (U ⊓ V)) (ModuleCat.freeMk (𝟙 (U ⊓ V))))
              = (MonoidalCategory.tensorIso eUp.symm eVp.symm).hom.app (op ((Opens.map g.base).obj (U ⊓ V))) (eUV_Y.symm.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) (eWp.hom.app (op ((Opens.map g.base).obj (U ⊓ V))) ((adj.unit.app PW).app (op (U ⊓ V)) (ModuleCat.freeMk (𝟙 (U ⊓ V)))))) := rfl
          rw [hunfoldR, hexpand, hepull, hinvYsymm, hTensorY, hresUsymm, hresVsymm]
        have hgen : ((eUV_X.inv ≫ ((adj.unit.app PU ⊗ₘ adj.unit.app PV) ≫ LM.μ (F.obj PU) (F.obj PV))).app (op (U ⊓ V))) (ModuleCat.freeMk (𝟙 (U ⊓ V)))
            = ((adj.unit.app PW ≫ (PresheafOfModules.pushforward φ).map restIso.hom).app (op (U ⊓ V))) (ModuleCat.freeMk (𝟙 (U ⊓ V))) :=
          hL.trans hR.symm
        have hfe : PresheafOfModules.freeYonedaEquiv (eUV_X.inv ≫ ((adj.unit.app PU ⊗ₘ adj.unit.app PV) ≫ LM.μ (F.obj PU) (F.obj PV)))
            = PresheafOfModules.freeYonedaEquiv (adj.unit.app PW ≫ (PresheafOfModules.pushforward φ).map restIso.hom) := hgen
        exact PresheafOfModules.freeYonedaEquiv.injective hfe
      have hstep : (adj.unit.app PU ⊗ₘ adj.unit.app PV) ≫ LM.μ (F.obj PU) (F.obj PV)
          = eUV_X.hom ≫ (adj.unit.app _ ≫ (PresheafOfModules.pushforward φ).map restIso.hom) := by
        have h := congrArg (fun f => eUV_X.hom ≫ f) key
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Functor.id_obj] at h ⊢
        exact h
      rw [hstep, hGmap]
      simp only [← Category.assoc]
      exact congrArg (fun f => f ≫ (PresheafOfModules.pushforward φ).map restIso.hom) hnat0
    show IsIso (oplax.δ PU PV)
    rw [hδeq]
    infer_instance

/-- If the oplax monoidal map is invertible on pairs of free Yoneda generators, then it is
invertible on every pair of presheaves of modules, by two applications of the colimit criterion. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.generator_extension"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.generator_extension»
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (LM : (PresheafOfModules.pushforward
      (Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫
        (Functor.associator _ _ _).hom)).LaxMonoidal) :
    let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫ (Functor.associator _ _ _).hom
    letI : (PresheafOfModules.pushforward φ).IsRightAdjoint := PresheafOfModules.instIsRightAdjointPushforward _
    let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
      (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
      (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    letI : (PresheafOfModules.pushforward φ).LaxMonoidal := LM
    letI : F.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
    ∀ (_hfree : ∀ U V : Opens X, IsIso (Functor.OplaxMonoidal.δ F
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U))
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj V)))),
    ∀ P Q : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat),
      IsIso (Functor.OplaxMonoidal.δ F P Q) := by
  dsimp only
  intro _hfree P Q
  let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫
    (Functor.associator _ _ _).hom
  let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
    (Y.presheaf ⋙ forget₂ CommRingCat RingCat)
    (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
    (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat)
    (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let oplax : F.OplaxMonoidal :=
    @Adjunction.leftAdjointOplaxMonoidal _ _ _ _ _ _ F
      (PresheafOfModules.pushforward φ) adj LM
  have hF : Limits.PreservesColimitsOfSize.{u, u} F :=
    adj.leftAdjoint_preservesColimits
  have hQfree (U : Opens X) : ∀ Q : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat),
      IsIso (oplax.δ
        ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U)) Q) := by
    intro Q
    let P₀ : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U)
    let H₁ := MonoidalCategory.tensorLeft P₀ ⋙ F
    let H₂ := F ⋙ MonoidalCategory.tensorLeft (F.obj P₀)
    let α : H₁ ⟶ H₂ := {
      app := fun Q => oplax.δ P₀ Q
      naturality := by
        intro Q Q' f
        change H₁.map f ≫ oplax.δ P₀ Q' =
          oplax.δ P₀ Q ≫ H₂.map f
        exact (oplax.δ_natural_right P₀ f).symm
    }
    have hH₁ : Limits.PreservesColimitsOfSize.{u, u} H₁ :=
      @Limits.comp_preservesColimits _ _ _ _ _ _
        (MonoidalCategory.tensorLeft P₀) F inferInstance hF
    have hH₂ : Limits.PreservesColimitsOfSize.{u, u} H₂ :=
      @Limits.comp_preservesColimits _ _ _ _ _ _
        F (MonoidalCategory.tensorLeft (F.obj P₀)) hF inferInstance
    have hα : ∀ V : Opens X, IsIso (α.app
        ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj V))) := by
      intro V
      simpa only [α, P₀, oplax] using _hfree U V
    have hIsoα : IsIso α :=
      @«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.iso_of_iso_on_free_yoneda»
        _ _ (X.presheaf ⋙ forget₂ CommRingCat RingCat) _ _ _ _ hH₁ hH₂ α hα
    exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ α hIsoα Q
  let H₃ := MonoidalCategory.tensorRight Q ⋙ F
  let H₄ := F ⋙ MonoidalCategory.tensorRight (F.obj Q)
  let β : H₃ ⟶ H₄ := {
    app := fun P => oplax.δ P Q
    naturality := by
      intro P P' f
      change H₃.map f ≫ oplax.δ P' Q = oplax.δ P Q ≫ H₄.map f
      exact (oplax.δ_natural_left f Q).symm
  }
  have hH₃ : Limits.PreservesColimitsOfSize.{u, u} H₃ :=
    @Limits.comp_preservesColimits _ _ _ _ _ _
      (MonoidalCategory.tensorRight Q) F inferInstance hF
  have hH₄ : Limits.PreservesColimitsOfSize.{u, u} H₄ :=
    @Limits.comp_preservesColimits _ _ _ _ _ _
      F (MonoidalCategory.tensorRight (F.obj Q)) hF inferInstance
  have hβ : ∀ U : Opens X, IsIso (β.app
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U))) := by
    intro U
    change IsIso (oplax.δ
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U)) Q)
    exact hQfree U Q
  have hIsoβ : IsIso β :=
    @«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.iso_of_iso_on_free_yoneda»
      _ _ (X.presheaf ⋙ forget₂ CommRingCat RingCat) _ _ _ _ hH₃ hH₄ β hβ
  simpa only [β, oplax] using
    (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ β hIsoβ P)

/-- Pullback of presheaves of modules preserves tensor products, with the map normalized by the
unit of the pullback-pushforward adjunction. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor»
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (P Q : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :
    let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫ (Functor.associator _ _ _).hom
    letI : (PresheafOfModules.pushforward φ).IsRightAdjoint := PresheafOfModules.instIsRightAdjointPushforward _
    let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
      (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
      (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
      (PresheafOfModules.instIsRightAdjointPushforward _)
    ∃ θ : F.obj (P ⊗ Q) ≅ F.obj P ⊗ F.obj Q,
      ∀ (U : Opens X) (s : P.obj (op U)) (t : Q.obj (op U)),
        θ.hom.app (op ((Opens.map g.base).obj U))
            ((adj.unit.app (P ⊗ Q)).app (op U) (s ⊗ₜ[X.presheaf.obj (op U)] t)) =
          (show ↑((F.obj P).obj (op ((Opens.map g.base).obj U))) from (adj.unit.app P).app (op U) s) ⊗ₜ[
              Y.presheaf.obj (op ((Opens.map g.base).obj U))]
            (show ↑((F.obj Q).obj (op ((Opens.map g.base).obj U))) from (adj.unit.app Q).app (op U) t) := by
  dsimp only
  let φ := Functor.whiskerRight g.c (forget₂ CommRingCat RingCat) ≫ (Functor.associator _ _ _).hom
  let F := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
    (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _
    (Opens.map g.base) (Y.presheaf ⋙ forget₂ CommRingCat RingCat) (X.presheaf ⋙ forget₂ CommRingCat RingCat) φ
    (PresheafOfModules.instIsRightAdjointPushforward _)
  change ∃ θ : F.obj (P ⊗ Q) ≅ F.obj P ⊗ F.obj Q, _
  have hmono :=
    «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pushforward_lax_monoidal» g
  rcases hmono with ⟨LM, hε, hμ⟩
  have hφ : φ = g.toRingCatSheafHom.hom := by
    dsimp [φ, Scheme.Hom.toRingCatSheafHom]
    rfl
  let LMφ : (PresheafOfModules.pushforward φ).LaxMonoidal := hφ ▸ LM
  have hμφ : ∀ (M N : PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
      (U : (Opens X)ᵒᵖ)
      (m : M.obj (op ((Opens.map g.base).obj U.unop)))
      (n : N.obj (op ((Opens.map g.base).obj U.unop))),
      (LMφ.μ M N).app U (m ⊗ₜ[X.presheaf.obj U] n) =
        m ⊗ₜ[Y.presheaf.obj (op ((Opens.map g.base).obj U.unop))] n := by
    intro M N U m n
    cases hφ
    exact hμ M N U m n
  let oplax : F.OplaxMonoidal := by
    letI : (PresheafOfModules.pushforward φ).LaxMonoidal := LMφ
    exact adj.leftAdjointOplaxMonoidal
  let δ (P Q : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :
      F.obj (P ⊗ Q) ⟶ F.obj P ⊗ F.obj Q := oplax.δ P Q
  have hfree : ∀ U V : Opens X, IsIso (δ
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj U))
      ((PresheafOfModules.free (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj (yoneda.obj V))) := by
    intro U V
    exact «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.free_case» g LMφ hμφ U V
  have hδ : ∀ P Q : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat), IsIso (δ P Q) := by
    intro P Q
    exact «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.generator_extension» g LMφ hfree P Q
  have hformula :=
    «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.formula» g LMφ hμφ P Q
  let θ : F.obj (P ⊗ Q) ≅ F.obj P ⊗ F.obj Q := by
    letI := hδ P Q
    exact asIso (δ P Q)
  refine ⟨θ, ?_⟩
  intro U s t
  exact hformula U s t

end
