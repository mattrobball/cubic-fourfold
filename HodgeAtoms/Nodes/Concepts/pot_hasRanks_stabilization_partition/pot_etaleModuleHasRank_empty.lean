module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a stack with no geometric point every sheaf of modules has every étale rank. -/
theorem pot_etaleModuleHasRank_of_not_nonempty_geometricPoint {Y : StackInGroupoids.{u}}
    (hNo : ¬ Nonempty (GeometricPoint Y))
    (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (r : ℕ) :
    EtaleModuleHasRank F r := by
  classical
  have hpts : IsEmpty (StackPoints Y) :=
    stackPoints_isEmpty_of_not_nonempty_geometricPoint Y hNo
  have hQempty : ∀ Q : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      IsEmpty (Points Q.V.obj) := by
    intro Q
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha⟩ := Points.exists_rep x
    let Sf := a.S
    let u0 : ((ofAlgSpace Q.V).toSchPseudofunctor.obj ⟨op Sf⟩) :=
      ULift.up (Discrete.mk a.x)
    let y : Y.toSchPseudofunctor.obj ⟨op Sf⟩ :=
      (Q.v.app ⟨op Sf⟩).toFunctor.obj u0
    exact hpts.false (Quot.mk _ ⟨Sf, a.isSpecOfField, y⟩)
  let q : F.LocalGeneratorsData.{u + 1} :=
    { I := PEmpty
      X := fun i => i.elim
      coversTop := by
        intro Q
        refine etaleTopology_sieve_mem_of_pointSurj (X := Y.toSchPseudofunctor) ?_ ?_
        · intro W f hf
          obtain ⟨i, _⟩ := hf
          exact i.elim
        · intro x
          exact ((hQempty Q).false x).elim
      generators := fun i => i.elim }
  refine EtaleModuleHasRank.intro q ?_ ?_
  · constructor
    intro i
    exact i.elim
  · intro i
    exact i.elim

end HodgeAtoms.Stack
