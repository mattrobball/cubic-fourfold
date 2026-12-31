module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Étale realization detects epimorphisms between vector bundles, since the
change-of-topology unit is invertible on their lifted cokernel. -/
theorem epi_of_normalChartEtaleModule_map_epi {T : Scheme.{u}} {M N : T.Modules}
    (g : M ⟶ N) (hM : Scheme.Modules.isFiniteLocallyFree T M)
    (hN : Scheme.Modules.isFiniteLocallyFree T N)
    (hg : Epi ((normalChartEtaleModule T).map g)) : Epi g := by
  let J := nativeZariskiModuleLift T
  let F := Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T)
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T)
  have : J.Faithful := (nativeZariskiModuleLift_full_and_faithful T).2
  have hqc := nativeZariskiModuleLift_cokernel_isQuasicoherent
    (M' := ⟨M, hM⟩) (M := ⟨N, hN⟩) g
  have : IsIso (adj.unit.app (J.obj (cokernel g))) := etaleZariskiQcUnitIsIso T _ hqc
  have he : (normalChartEtaleModule T).map (cokernel.π g) =
      (normalChartEtaleModule T).map (0 : N ⟶ cokernel g) := by
    apply (cancel_epi ((normalChartEtaleModule T).map g)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, cokernel.condition, comp_zero]
  apply Abelian.epi_of_cokernel_π_eq_zero
  apply J.map_injective
  apply (cancel_mono (adj.unit.app (J.obj (cokernel g)))).mp
  change (𝟭 _).map (J.map (cokernel.π g)) ≫ _ = (𝟭 _).map (J.map 0) ≫ _
  rw [adj.unit.naturality, adj.unit.naturality]
  change F.map (J.map (cokernel.π g)) = F.map (J.map (0 : N ⟶ cokernel g)) at he
  exact congrArg (fun k => adj.unit.app (J.obj N) ≫
    (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map k) he

end HodgeAtoms.Stack
