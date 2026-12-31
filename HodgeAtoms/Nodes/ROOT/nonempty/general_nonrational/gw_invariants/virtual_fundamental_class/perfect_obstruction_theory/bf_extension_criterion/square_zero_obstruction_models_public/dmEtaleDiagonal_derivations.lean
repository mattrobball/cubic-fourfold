module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_retraction_derivations
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.module_pullback_iso
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_binary_products

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)

/-- For a two-Cartesian square of Deligne–Mumford stacks with a common retraction of both
projections, the relative differential of the base lifts to a derivation for the second
projection, and derivations for the second projection are determined on the image of the
first. -/
theorem dmEtaleDiagonal_derivations
    {W V D : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (hD : IsDeligneMumford D) (q : StackInGroupoids.Hom W V)
    (p₁ p₂ : StackInGroupoids.Hom D W) (cart : IsTwoCartesian p₁ p₂ q q)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (a : δ ≫ p₁ ≅ 𝟙 W.toSchPseudofunctor) (b : δ ≫ p₂ ≅ 𝟙 W.toSchPseudofunctor) :
    (∃ Der : PresheafOfModulesOfCommRing.Derivation'
        (M := ((SheafOfModules.restrictScalars
          ((sheafCompose (etaleTopology W.toSchPseudofunctor)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
              (inducedEtaleRingedToposMorphism δ hD hW).structureMap)).obj
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism q hV hW).structureMap).1).val)
        (dmEtaleStructureSection hW hD δ p₂ b).hom,
      ∀ (X : (AlgebraicSpaceEtaleObject W.toSchPseudofunctor)ᵒᵖ) (x : (DmRing W).obj.obj X),
        Der.d ((dmEtaleStructureSection hW hD δ p₁ a).hom.app X x) =
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism q hV hW).structureMap).2.d x) ∧
    ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (DmRing W)))
      (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
        (M := ((SheafOfModules.restrictScalars
          ((sheafCompose (etaleTopology W.toSchPseudofunctor)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
              (inducedEtaleRingedToposMorphism δ hD hW).structureMap)).obj N).val)
        (dmEtaleStructureSection hW hD δ p₂ b).hom),
      (∀ (X : (AlgebraicSpaceEtaleObject W.toSchPseudofunctor)ᵒᵖ) (x : (DmRing W).obj.obj X),
        D₁.d ((dmEtaleStructureSection hW hD δ p₁ a).hom.app X x) =
          D₂.d ((dmEtaleStructureSection hW hD δ p₁ a).hom.app X x)) →
      ∀ (X : (AlgebraicSpaceEtaleObject W.toSchPseudofunctor)ᵒᵖ)
        (y : ((Sheaf.ringedInverseImage
          (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj (DmRing D)).obj.obj X),
        D₁.d y = D₂.d y := by
  have := etaleSite_hasBinaryProducts D hD
  obtain ⟨e, he, -⟩ := dmRelativeDifferentialBaseChange hV hW hW hD q p₂ q p₁ cart
  obtain ⟨E, hE⟩ := dmRelativeDifferentialOnSections_exists_modulePullbackIso hV hW hW hD
    q p₂ p₁ e he
  let π₁ := inducedEtaleRingedToposMorphism p₁ hW hD
  let π₂ := inducedEtaleRingedToposMorphism p₂ hW hD
  let Δ := inducedEtaleRingedToposMorphism δ hD hW
  let e₁ := (ringedToposIsoSymm (etaleRingedToposCompositionIso p₁ δ hW hD hW)).trans
    ((etaleRingedToposTwoCellIso hW hW a).trans (etaleRingedToposIdentityIso W hW))
  let e₂ := (ringedToposIsoSymm (etaleRingedToposCompositionIso p₂ δ hW hD hW)).trans
    ((etaleRingedToposTwoCellIso hW hW b).trans (etaleRingedToposIdentityIso W hW))
  have h₁ : dmEtaleStructureSection hW hD δ p₁ a =
      (structureSheafSectionOfRingedRetraction π₁ Δ e₁).1 :=
    dmEtaleStructureSection_eq hW hD δ p₁ a
  have h₂ : dmEtaleStructureSection hW hD δ p₂ b =
      (structureSheafSectionOfRingedRetraction π₂ Δ e₂).1 :=
    dmEtaleStructureSection_eq hW hD δ p₂ b
  let c : DmRing W ≅ (Sheaf.ringedInverseImage Δ.geometric).obj
      ((Sheaf.ringedInverseImage π₂.geometric).obj (DmRing W)) :=
    (Sheaf.RingedToposMorphism.inverseImageIdentityComparison
        (etaleTopology W.toSchPseudofunctor)).symm.app (DmRing W) ≪≫
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
        e₂.toGeometricIso).symm.app (DmRing W) ≪≫
      (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
        π₂.geometric Δ.geometric).app (DmRing W)
  have hr : dmEtaleStructureSection hW hD δ p₂ b =
      c.hom ≫ (Sheaf.ringedInverseImage Δ.geometric).map π₂.structureMap := by
    rw [h₂, structureSheafSectionOfRingedRetraction_fst]
    simp only [c, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
    rfl
  rw [h₁]
  exact ⟨ringedRetraction_exists_derivation_differential π₁ Δ e₁ _ π₂ E hE
      (dmEtaleStructureSection hW hD δ p₂ b) c hr,
    fun N D₁ D₂ h X y => ringedRetraction_derivation_eq_of_eq_on_section π₁ Δ e₁ _ π₂ E hE N
      (dmEtaleStructureSection hW hD δ p₂ b) c hr D₁ D₂ h X y⟩

end HodgeAtoms.Stack
