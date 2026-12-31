module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_rank.scheme_smooth_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski

public section
namespace HodgeAtoms
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.EtaleDiffLF

set_option backward.isDefEq.respectTransparency false in
/-- Affine open frames of the same size give the rank on the small étale site. -/
theorem bigJFixed_affine_rank
    {Y : Scheme.{0}} (hY : IsDeligneMumford (schemeStack Y))
    (Ω : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) (r : ℕ)
    (hChoice : ∀ y : Y, ∃ (V : Y.Opens) (hV : IsAffineOpen V), y ∈ V ∧
      ∃ σ : ULift.{1} (Fin r) → (Ω.over (affineOpenEtaleObj hV)).sections,
        IsIso ((Ω.over (affineOpenEtaleObj hV)).freeHomEquiv.symm σ)) :
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison (schemeStack Y)).inv).obj Ω) r := by
  let V (y : Y) : Y.Opens := (hChoice y).choose
  let hV (y : Y) : IsAffineOpen (V y) := (hChoice y).choose_spec.choose
  have hyV (y : Y) : y ∈ V y := (hChoice y).choose_spec.choose_spec.1
  let σ (y : Y) : ULift.{1} (Fin r) → (Ω.over (affineOpenEtaleObj (hV y))).sections :=
    (hChoice y).choose_spec.choose_spec.2.choose
  have hi (y : Y) : IsIso ((Ω.over (affineOpenEtaleObj (hV y))).freeHomEquiv.symm (σ y)) :=
    (hChoice y).choose_spec.choose_spec.2.choose_spec
  have hCov := zariskiCover_coversTop_etale hY V hV (fun y => ⟨y, hyV y⟩)
  let q : SheafOfModules.LocalGeneratorsData.{1} Ω :=
    { I := ULift.{1} Y
      X := fun y => affineOpenEtaleObj (hV y.down)
      coversTop := fun W => by
        refine (etaleTopology (schemeStack Y).toSchPseudofunctor).superset_covering ?_ (hCov W)
        rintro T f ⟨y, ⟨g⟩⟩
        exact ⟨ULift.up y, ⟨g⟩⟩
      generators := fun y => ⟨ULift.{1} (Fin r), σ y.down, by
        have := hi y.down
        infer_instance⟩ }
  have hq : q.IsLocallyFreeData := by
    constructor
    intro y
    exact hi y.down
  have hr : ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := fun _ => ⟨Equiv.ulift⟩
  obtain ⟨q', hq', hr'⟩ := transport_rank_scalars
    (structureSheafComparison (schemeStack Y)).symm Ω r q hq hr
  exact EtaleModuleHasRank.intro q' hq' hr'

end HodgeAtoms
