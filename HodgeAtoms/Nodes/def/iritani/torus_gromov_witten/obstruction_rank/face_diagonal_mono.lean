module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
public section

open CategoryTheory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The middle and quotient terms being flat suffices for the first arrow to
remain monic under arbitrary pullback. Adapted from the short exact sequence
argument in modulePullback_preserves_quasiIso. -/
theorem modulePullback_mono_of_flat_cokernel
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (sc : ShortComplex (SheafOfModules.{w} (ringCatSheaf R)))
    (hSc : sc.ShortExact) (hF2 : Flat R sc.X₂) (hF3 : Flat R sc.X₃) :
    Mono ((modulePullback R S φ).map sc.f) := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  have : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  have : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  have hInvExact := moduleInverseImage_exact φ.geometric R
  have hInvAdd : (moduleInverseImage φ.geometric R).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ hInvExact.2
  have hPullAdd : (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  let A : Sheaf K CommRingCat.{w} := (ringedInverseImage φ.geometric).obj R
  let E : SheafOfModules.{w} (ringCatSheaf A) ⥤ SheafOfModules.{w} (ringCatSheaf S) :=
    SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α
  let U : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf A) :=
    SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α
  let B_A : SheafOfModules.{w} (ringCatSheaf A) := U.obj (SheafOfModules.unit (ringCatSheaf S))
  obtain ⟨eEU⟩ := scalarExtension_comp_pushforward_iso_tensorLeft A S φ.structureMap
  have hUFaithful : U.Faithful := by
    have hcomp : (U ⋙ SheafOfModules.toSheaf (ringCatSheaf A)).Faithful := by
      have heq : U ⋙ SheafOfModules.toSheaf (ringCatSheaf A) =
          SheafOfModules.toSheaf (ringCatSheaf S) := rfl
      rw [heq]
      infer_instance
    exact Functor.Faithful.of_comp U (SheafOfModules.toSheaf (ringCatSheaf A))
  have : Limits.PreservesFiniteLimits (moduleInverseImage φ.geometric R) := hInvExact.1
  have : Limits.PreservesFiniteColimits (moduleInverseImage φ.geometric R) := hInvExact.2
  let sc' := sc.map (moduleInverseImage φ.geometric R)
  have hSc' : sc'.ShortExact := hSc.map_of_exact (moduleInverseImage φ.geometric R)
  have hF2' : Flat A sc'.X₂ := inverseImage_preserves_flat φ.geometric R sc.X₂ hF2
  have hF3' : Flat A sc'.X₃ := inverseImage_preserves_flat φ.geometric R sc.X₃ hF3
  have hMonoTensor : Mono (MonoidalCategory.whiskerLeft B_A sc'.f) :=
    tensorLeft_mono_of_shortExact_flat A sc' B_A hSc' hF2' hF3'
  have hMonoUE : Mono (U.map (E.map sc'.f)) := by
    have hnat : (eEU.hom.app sc'.X₁) ≫ MonoidalCategory.whiskerLeft B_A sc'.f =
        U.map (E.map sc'.f) ≫ eEU.hom.app sc'.X₂ :=
      (eEU.hom.naturality sc'.f).symm
    have hEq : U.map (E.map sc'.f) =
        eEU.hom.app sc'.X₁ ≫ MonoidalCategory.whiskerLeft B_A sc'.f ≫ eEU.inv.app sc'.X₂ := by
      rw [← Category.assoc, hnat, Category.assoc, eEU.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [hEq]
    infer_instance
  have hMonoE : Mono (E.map sc'.f) := Functor.mono_of_mono_map U hMonoUE
  exact hMonoE

end CategoryTheory.Sheaf
