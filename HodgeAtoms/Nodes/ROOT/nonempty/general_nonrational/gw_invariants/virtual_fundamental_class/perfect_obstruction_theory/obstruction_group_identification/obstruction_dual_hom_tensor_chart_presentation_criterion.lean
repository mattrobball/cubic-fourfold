module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_slice_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presented_modules_closure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.over_kInjective
import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroExactnessGeneral
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphismOnARingedSite
import TauCeti.CategoryTheory.Abelian.Exact
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Stacks.StacksDraft.Perfect
namespace HodgeAtoms.Stack
universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

set_option backward.isDefEq.respectTransparency false in
/-- On an affine étale slice, perfectness of the sections of a K-injective
complex with quasi-coherent cohomology is equivalent to a bounded model with
quasi-coherent terms whose terminal sections are finite projective. -/
theorem affineEtaleSlice_perfect_iff
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (I : CochainComplex (SheafOfModules.{u+1} (structureSheaf X.toSchPseudofunctor)) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ n : ℤ, (I.homology n).IsQuasicoherent) :
    let O := structureSheaf X.toSchPseudofunctor
    let R := O.obj.obj (op U)
    let K := ((SheafOfModules.overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
    let G := SheafOfModules.evaluation.{u+1} O (op U)
    IsPerfect (DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ↔
      ∃ (E : CochainComplex (SheafOfModules.{u+1} (O.over U)) ℤ) (a b : ℤ),
        E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
        (∀ n, (E.X n).IsQuasicoherent) ∧
        (∀ n, Module.Finite R ((E.X n).val.obj (op (Over.mk (𝟙 U))))) ∧
        (∀ n, Module.Projective R ((E.X n).val.obj (op (Over.mk (𝟙 U))))) ∧
        Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj E) := by
  intro O R K G
  let L := associatedSheafFunctor (O.over U) Over.mkIdTerminal
  let adj := associatedSheafAdjunction (O.over U) Over.mkIdTerminal
  have : PreservesColimits L := adj.leftAdjoint_preservesColimits
  have : L.PreservesMonomorphisms := affineSlice_associatedSheaf_preservesMono X hX U hU
  have : PreservesFiniteLimits L := Functor.preservesFiniteLimits_of_preservesMonomorphisms L
  have : L.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have : IsIso (associatedSheafAdjunction (O.over U) Over.mkIdTerminal).unit :=
    affineSlice_associatedSheaf_unit_isIso X hX U hU
  have hK : CochainComplex.IsKInjective K := by
    let Z := Stacks.SheafOfModules.extensionByZero.{u+1,u+1,u+1,u+1} O U
    have ex := (exactFunctor_iff Z).mp
      (Stacks.SheafOfModules.extensionByZero_exact.{u+1,u+1,u+1,u+1} O U)
    have : PreservesFiniteLimits Z := ex.1
    have : PreservesFiniteColimits Z := ex.2
    have : Z.Additive :=
      (Stacks.SheafOfModules.extensionByZeroAdjunction.{u+1,u+1,u+1,u+1} O U).left_adjoint_additive
    exact overFunctor_mapHomologicalComplex_isKInjective.{u+1,u+1,u+1,u+1} O U I
  obtain ⟨hz, hε⟩ := affineEtaleSlice_quasiIso_counit X hX U hU I hI hqc
  have h := perfect_sections_iff_bounded_counit_model (L := L) adj K hε
  constructor
  · intro hp
    obtain ⟨E, a, b, ha, hb, he, hf, hproj, e⟩ := h.mp hp
    refine ⟨E, a, b, ha, hb, fun n => ?_, hf, hproj, e⟩
    obtain ⟨p⟩ := nonempty_presentation_associatedSheaf (O.over U) Over.mkIdTerminal
      ((E.X n).val.obj (op (Over.mk (𝟙 U))))
    have := he n
    exact isQuasicoherent_of_presentation Over.mkIdTerminal (p.ofIsIso (adj.counit.app (E.X n)))
  · rintro ⟨E, a, b, ha, hb, he, hf, hproj, e⟩
    exact h.mpr ⟨E, a, b, ha, hb, fun n =>
      associatedSheafAdjunction_counit_app_isIso_of_presentation (O.over U) Over.mkIdTerminal
        (affineSlice_qcoh_presentation X hX U hU (E.X n) (he n)), hf, hproj, e⟩

end HodgeAtoms.Stack
