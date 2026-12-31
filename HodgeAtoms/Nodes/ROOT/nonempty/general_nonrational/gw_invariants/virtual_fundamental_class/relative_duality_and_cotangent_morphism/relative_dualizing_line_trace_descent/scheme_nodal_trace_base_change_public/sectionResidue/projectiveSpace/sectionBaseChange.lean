module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.openImmersionBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.sectionSquareEq

public section

open CategoryTheory AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- Base change along an open immersion of a section `σ` of a morphism `p : P ⟶ S` and a derived
map `ρ : R[σ](O_S) ⟶ T` compatible with a pullback comparison `θ : L[h](T) ⟶ T'`. -/
theorem projectiveResidue_sectionBaseChange {S S' P P' : Scheme.{u}}
    (p : P ⟶ S) (p' : P' ⟶ S') (v : S' ⟶ S) (h : P' ⟶ P)
    [IsOpenImmersion v]
    (sqP : IsPullback h p' p v)
    (σ : S ⟶ P) (hσ : σ ≫ p = 𝟙 S)
    {T : DerivedCategory P.Modules} {T' : DerivedCategory P'.Modules}
    (ρ : R[σ].obj (derivedStructureSheaf S) ⟶ T)
    (θ : L[h].obj T ⟶ T') :
    ∃ (σ' : S' ⟶ P') (hσ' : σ' ≫ p' = 𝟙 S')
      (ρ' : R[σ'].obj (derivedStructureSheaf S') ⟶ T')
      (sqσ : IsPullback v σ' σ h),
      directImageBaseChange σ σ' h v ⟨sqσ.w⟩ 0 (Scheme.Modules.pullbackObjUnitIso v) ≫ ρ' =
        L[h].map ρ ≫ θ ∧
      L[v].map (structureSheafIdentityUnit S ≫
          (derivedPushforwardCompIso (𝟙 S) σ p hσ).hom.app (derivedStructureSheaf S) ≫
          R[p].map ρ) ≫
        (Scheme.Modules.derivedPushforwardBaseChange p p' v h ⟨sqP.w⟩).app T ≫
        R[p'].map θ =
      (derivedPullbackStructureSheafIso v).hom ≫ structureSheafIdentityUnit S' ≫
        (derivedPushforwardCompIso (𝟙 S') σ' p' hσ').hom.app (derivedStructureSheaf S') ≫
        R[p'].map ρ' := by
  have : IsOpenImmersion h :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqP.flip inferInstance
  let σ' : S' ⟶ P' :=
    sqP.lift (v ≫ σ) (𝟙 S') (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have hσ'h : σ' ≫ h = v ≫ σ := sqP.lift_fst _ _ _
  have hσ' : σ' ≫ p' = 𝟙 S' := sqP.lift_snd _ _ _
  have houter : IsPullback v (σ' ≫ p') (σ ≫ p) v := by
    rw [hσ', hσ]
    exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  have sqσ : IsPullback v σ' σ h := IsPullback.of_bot houter hσ'h.symm sqP
  have hbc1 : IsIso ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v ⟨sqσ.w⟩).app
      (derivedStructureSheaf S)) :=
    isIso_derivedPushforwardBaseChange_of_isOpenImmersion σ σ' h v sqσ (derivedStructureSheaf S)
  have hbc2 : IsIso (R[σ'].map (derivedPullbackStructureSheafIso v).hom) :=
    Functor.map_isIso R[σ'] (derivedPullbackStructureSheafIso v).hom
  have hbcσ : IsIso ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v ⟨sqσ.w⟩).app
      (derivedStructureSheaf S) ≫ R[σ'].map (derivedPullbackStructureSheafIso v).hom) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hbc1 hbc2
  let ρ' : R[σ'].obj (derivedStructureSheaf S') ⟶ T' :=
    inv ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v ⟨sqσ.w⟩).app
        (derivedStructureSheaf S) ≫ R[σ'].map (derivedPullbackStructureSheafIso v).hom) ≫
      L[h].map ρ ≫ θ
  have h1' :
      ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v ⟨sqσ.w⟩).app
          (derivedStructureSheaf S) ≫
        R[σ'].map (derivedPullbackStructureSheafIso v).hom) ≫ ρ' =
      L[h].map ρ ≫ θ :=
    IsIso.hom_inv_id_assoc
      ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v ⟨sqσ.w⟩).app
          (derivedStructureSheaf S) ≫
        R[σ'].map (derivedPullbackStructureSheafIso v).hom)
      (L[h].map ρ ≫ θ)
  have h1 : directImageBaseChange σ σ' h v ⟨sqσ.w⟩ 0 (Scheme.Modules.pullbackObjUnitIso v) ≫ ρ' =
      L[h].map ρ ≫ θ :=
    (directImageBaseChange_unit_comp_eq σ σ' h v ⟨sqσ.w⟩ ρ').trans h1'
  exact ⟨σ', hσ', ρ', sqσ, h1,
    projectiveResidue_sectionSquareEq p p' v h ⟨sqP.w⟩ σ hσ σ' hσ' ⟨sqσ.w⟩ ρ ρ' θ h1'⟩

end HodgeAtoms
