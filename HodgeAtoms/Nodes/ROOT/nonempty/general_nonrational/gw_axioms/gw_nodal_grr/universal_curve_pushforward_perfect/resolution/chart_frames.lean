module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_lift_has_rank
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
  HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Constant rank on the scheme gives frames of that rank on its small étale site. -/
theorem normalChartEtaleModule_frames_of_rank (U₀ : Scheme.{u}) (GU : FiniteLocallyFreeSheaf U₀)
    (ρ : ℕ) (hGUrank : ∀ p : U₀, GU.rank p = ρ) :
    ∃ q : ((normalChartEtaleModule U₀).obj GU.obj).LocalGeneratorsData.{u + 1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ) := by
  classical
  have : GU.obj.IsLocallyFree := GU.property.1
  have : GU.obj.IsFinitePresentation := GU.property.2
  obtain ⟨q0, hq0, hq0fin⟩ :=
    SheafOfModules.IsLocallyFree.exists_isLocallyFreeData_isFiniteType GU.obj
  let q1 : GU.obj.LocalGeneratorsData.{u} :=
    { I := {i : q0.I // ∃ x : U₀, x ∈ q0.X i}
      X := fun i => q0.X i.val
      coversTop := Stacks.StalkFreeBridge.coversTop_subtype_nonempty q0.X q0.coversTop
      generators := fun i => q0.generators i.val }
  have hq1 : q1.IsLocallyFreeData := by
    constructor
    intro i
    exact hq0.isIso i.val
  have hrank1 : ∀ i, Nonempty ((q1.generators i).I ≃ Fin ρ) := by
    intro i
    obtain ⟨x, hx⟩ := i.property
    have : Finite (q1.generators i).I := (hq0fin.isFiniteType i.val).finite
    letI : Fintype (q1.generators i).I := Fintype.ofFinite _
    have := hq0.isIso i.val
    have hcard : Fintype.card (q1.generators i).I = ρ := by
      rw [Fintype.card_eq_nat_card]
      exact (FiniteLocallyFreeSheaf.rank_apply_eq_natCard GU hx
        (q0.generators i.val)).symm.trans (hGUrank x)
    exact ⟨Fintype.equivFinOfCardEq hcard⟩
  obtain ⟨q2, hq2, hq2fin, hrank2⟩ := nativeLift_hasRank_of_hasRank U₀ GU ρ q1 hq1
    (fun i => (hq0fin.isFiniteType i.val).finite) hrank1
  let A := (nativeZariskiModuleLift U₀).obj GU.obj
  have hq2LF : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u + 1, u + 1, u + 1} A := by
    refine { exists_isFiniteLocallyFreeData := ?_ }
    refine ⟨q2, ?_, ?_⟩
    · exact hq2
    · exact hq2fin
  have hAfin : Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite A :=
    Stacks.SheafOfModules.isFiniteLocallyFreeOnSite_of_isFiniteLocallyFree A hq2LF
  obtain ⟨f, -, -, -, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_finiteLocallyFreeData_of_isFiniteLocallyFreeOnSite
      (zariskiLiftedCommRingSheaf.{u, u + 1} U₀).1
      (structureSheafCommRing (schemeStack U₀).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism U₀) A
      q2 hq2 ρ hrank2
  exact hTrans
    (Stacks.AlgebraicGeometry.RingedToposHom.isFiniteLocallyFreeOnSite_pullbackModules f A hAfin)

end HodgeAtoms.Stack
