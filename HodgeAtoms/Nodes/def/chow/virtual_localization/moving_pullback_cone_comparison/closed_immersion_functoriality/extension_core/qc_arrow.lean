module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.liftQC
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_qcArrow {U : Scheme.{0}} {M N : U.Modules} (hn : N.IsQuasicoherent)
    {A B : DifferentialStackModules (schemeStack U)} (a : (normalChartEtaleModule U).obj M ≅ A)
    (b : (normalChartEtaleModule U).obj N ≅ B) (f : A ⟶ B) :
    ∃ g : M ⟶ N, a.hom ≫ f = (normalChartEtaleModule U).map g ≫ b.hom := by
  let G := nativeZariskiModuleLift U
  let ε := etaleZariskiRingedToposMorphism U
  let F := Sheaf.modulePullback.{1} _ _ ε
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ ε
  have hi : IsIso (adj.unit.app (G.obj N)) :=
    etaleZariskiQcUnitIsIso U _ (nativeZariskiLift_qc_of_qc U N hn)
  let h := a.hom ≫ f ≫ b.inv
  obtain ⟨hf,_⟩ := nativeZariskiModuleLift_full_and_faithful U
  obtain ⟨g,hg⟩ := G.map_surjective (adj.homEquiv (G.obj M) (G.obj N |> F.obj) h ≫ inv (adj.unit.app (G.obj N)))
  refine ⟨g,?_⟩
  apply (cancel_mono b.inv).mp
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  change h = F.map (G.map g)
  apply (adj.homEquiv (G.obj M) (F.obj (G.obj N))).injective
  rw [hg]
  suffices ∀ φ : G.obj M ⟶ G.obj N, adj.homEquiv _ _ (F.map φ) = φ ≫ adj.unit.app (G.obj N) by
    rw [this,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  intro φ
  exact (adj.unit.naturality φ).symm

end HodgeAtoms.Stack
