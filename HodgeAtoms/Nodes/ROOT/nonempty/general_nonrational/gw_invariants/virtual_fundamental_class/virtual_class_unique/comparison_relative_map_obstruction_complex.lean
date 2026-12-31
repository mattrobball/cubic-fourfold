module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_equiv

public noncomputable section

open CategoryTheory MonoidalCategory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The relative map obstruction complex is invariant under a fibrewise equivalence of the source
which intertwines the two maps to the target and to the moduli stack. -/
theorem nonempty_iso_relativeMapObstructionComplex_of_lift
    {Y U₁ U₂ M : StackInGroupoids.{u}}
    (F₁ : StackInGroupoids.Hom U₁ Y)
    (F₂ : StackInGroupoids.Hom U₂ Y)
    (π₁ : StackInGroupoids.Hom U₁ M)
    (π₂ : StackInGroupoids.Hom U₂ M)
    (hY : IsDeligneMumford Y) (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hM : IsDeligneMumford M)
    (Ω : DifferentialStackModules Y)
    (θ : StackInGroupoids.Hom U₁ U₂)
    (hθ : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (θ.app T).toFunctor.IsEquivalence)
    (hcellπ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := M.toSchPseudofunctor))
      (θ.vcomp π₂) π₁))
    (hcellF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) F₁ (θ.vcomp F₂)) :
    Nonempty (relativeMapObstructionComplex F₁ π₁ hY hU₁ hM Ω ≅
      relativeMapObstructionComplex F₂ π₂ hY hU₂ hM Ω) := by
  letI := (derivedSheafMonoidalClosed (Ret[Y])).some
  letI := (derivedSheafMonoidalClosed (Ret[M])).some
  let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω
  let XΩ := (ihom Ω₀).obj (𝟙_ Der[Y])
  let L₁ := dmStackDerivedPullback F₁ hY hU₁
  let L₂ := dmStackDerivedPullback F₂ hY hU₂
  let Lθ := dmStackDerivedPullback θ hU₂ hU₁
  let R₁ := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₁ hM hU₁)
  let R₂ := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₂ hM hU₂)
  have eL : L₁ ≅ L₂ ⋙ Lθ :=
    dmEtaleDerivedTwoMorphism hY hU₁ hcellF ≪≫
      dmDerivedPullbackCompIso F₂ θ hY hU₂ hU₁
  have eV : L₁.obj XΩ ≅ Lθ.obj (L₂.obj XΩ) := eL.app XΩ
  have eR : Lθ ⋙ R₁ ≅ R₂ :=
    directImage_derivedPullback_of_fiberwiseEquiv_hom hU₁ hU₂ hM π₁ π₂ θ hθ hcellπ
  have eE : R₁.obj (L₁.obj XΩ) ≅ R₂.obj (L₂.obj XΩ) :=
    R₁.mapIso eV ≪≫ eR.app (L₂.obj XΩ)
  let unitM := (𝟙_ Der[M])
  let home : (ihom (R₁.obj (L₁.obj XΩ))).obj unitM ⟶
      (ihom (R₂.obj (L₂.obj XΩ))).obj unitM :=
    (MonoidalClosed.pre eE.inv).app unitM
  let hinv : (ihom (R₂.obj (L₂.obj XΩ))).obj unitM ⟶
      (ihom (R₁.obj (L₁.obj XΩ))).obj unitM :=
    (MonoidalClosed.pre eE.hom).app unitM
  have hhom_inv : home ≫ hinv = 𝟙 _ := by
    have h := congrArg (fun α => α.app unitM)
      (show MonoidalClosed.pre eE.inv ≫ MonoidalClosed.pre eE.hom =
          𝟙 (ihom (R₁.obj (L₁.obj XΩ))) from by
        rw [← MonoidalClosed.pre_map eE.hom eE.inv, eE.hom_inv_id,
          MonoidalClosed.pre_id])
    simpa [home, hinv] using h
  have hinv_hom : hinv ≫ home = 𝟙 _ := by
    have h := congrArg (fun α => α.app unitM)
      (show MonoidalClosed.pre eE.hom ≫ MonoidalClosed.pre eE.inv =
          𝟙 (ihom (R₂.obj (L₂.obj XΩ))) from by
        rw [← MonoidalClosed.pre_map eE.inv eE.hom, eE.inv_hom_id,
          MonoidalClosed.pre_id])
    simpa [home, hinv] using h
  let eDual : (ihom (R₁.obj (L₁.obj XΩ))).obj unitM ≅
      (ihom (R₂.obj (L₂.obj XΩ))).obj unitM :=
    ⟨home, hinv, hhom_inv, hinv_hom⟩
  rw [relativeMapObstructionComplex_eq, relativeMapObstructionComplex_eq]
  exact ⟨eDual⟩

end HodgeAtoms.Stack
