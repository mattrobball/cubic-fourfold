module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_qc_affine_counit_iso_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_qc_affine_counit_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationCoverCoversTop
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import Mathlib.AlgebraicGeometry.Cover.Open
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- At a scheme object whose stored chart scheme is affine, the restriction of the étale
module realization has a global presentation. -/
@[blueprint "etale_module_restriction_qc_affine"]
theorem etaleModuleRealizationOverAffinePresentation (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (W : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      IsAffine W.U → Nonempty ((M.over W).Presentation) := by
  intro S R_sheaf M W hW
  have bridge : ∀ {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
      {X₀ : C} (R' : Sheaf (J.over X₀) RingCat.{u + 1})
      [HasSheafify (J.over X₀) AddCommGrpCat.{u + 1}]
      [(J.over X₀).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
      (M' : SheafOfModules.{u + 1} R'),
      IsIso ((associatedSheafAdjunction R' Over.mkIdTerminal).counit.app M') →
      Nonempty M'.Presentation := by
    intro C _ J X₀ R' _ _ M' hIso
    haveI := hIso
    obtain ⟨Ppres⟩ := nonempty_presentation_associatedSheaf R' Over.mkIdTerminal
      (M'.val.obj (op (Over.mk (𝟙 X₀))))
    exact ⟨Ppres.ofIsIso ((associatedSheafAdjunction R' Over.mkIdTerminal).counit.app M')⟩
  exact bridge _ _ (etaleModuleRealizationOverAffineCounitIsIso X Z g N hN W hW)

end HodgeAtoms.Stack
