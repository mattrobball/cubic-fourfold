module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The étale module realization of a quasi-coherent scheme module is quasi-coherent on the
scheme-object étale site. -/
@[blueprint "def.stack_layer.users.obstruction_theory.etale_module_realization_qc"]
theorem etaleModuleRealization_isQuasicoherent (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    (etaleModuleRealization X Z g N hN).IsQuasicoherent := by
  let S := (ofAlgSpace X).toSchPseudofunctor
  let C := InducedCategory (AlgebraicSpaceEtaleObject S)
    (fun A : SchemeChartEtaleObjectData S => A.object)
  let J := schemeObjectSite S
  let R_sheaf : Sheaf J RingCat.{u + 1} :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
  let M := etaleModuleRealization X Z g N hN
  have hComparison := etaleModuleRestrictionComparison X Z g N hN
  have hLocal : ∀ V : C, (M.over V).IsQuasicoherent := by
    intro V
    obtain ⟨_, _, _, _, hQC, _, _⟩ := hComparison V
    exact hQC
  let Y : C → C := id
  have hCover : J.CoversTop Y := by
    intro W
    refine GrothendieckTopology.covering_of_eq_top J ?_
    ext Z f
    simp only [Sieve.top_apply, iff_true]
    exact ⟨Z, ⟨𝟙 Z⟩⟩
  exact SheafOfModules.IsQuasicoherent.of_coversTop (R := R_sheaf) M Y hCover

end HodgeAtoms.Stack
