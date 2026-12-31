module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pruning
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pruning.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.stable_contracted_curve_three_markings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_contracts_all_components.fiber_class_zero_contracts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing (oneCyclePairing)
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

open CategoryTheory.Limits IsLocalRing Opposite
/-- A stable branch of represented numerical degree zero needs
at least three markings, counting its attaching point. -/
theorem bigJFixed_branch_degree (Y : SmoothProjectiveComplexVariety) (n₀ : ℕ)
    (B : MarkedMapObject Y.over.hom (𝟙 S) n₀) (hs : B.of.obj.IsStableMap)
    (db : effectiveNumericalCurveClasses Y.over.hom)
    (β) (hβ : β ∈ representedStableMapHomologyClasses Y.over db)
    (htop : markedMapDescendedDegreeOpen Y.structureMap n₀ (Over.mk (𝟙 S)) B β = ⊤)
    (hz : db = 0) : 3 ≤ n₀ := by
  let P := Over.mk (𝟙 S)
  have : LocallyOfFiniteType P.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have zero : β = 0 := by
    obtain ⟨n,X,hX⟩ := hβ
    obtain ⟨L,hL⟩ := exists_isAmple_of_smoothProjectiveComplexVariety Y
    let T₀ := X.toStableMap.obj
    have heq := degreeOnNumericalQuotient_mk Y.structureMap L
      (markedMapPointImageCycle Y.over.hom T₀)
    have hq : QuotientAddGroup.mk'
        (⨅ W : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
          (oneCyclePairing Y.structureMap W).ker)
        (markedMapPointImageCycle Y.over.hom T₀) = db.1 := hX
    rw [hq,hz] at heq
    have h0 := markedMapFibreDegree_eq_zero_of_oneCyclePairing_markedMapPointImageCycle_eq_zero
      Y n L hL T₀ (heq.symm.trans (map_zero _))
    let s : ComplexPoint P := 𝟙 P
    obtain ⟨Z,_,hz',hz''⟩ := (mem_markedMapDegreeLocus_iff Y.scheme Y.structureMap n P
      inferInstance T₀ β s.underlying).mp (by rw [show markedMapDegreeLocus Y.scheme
        Y.structureMap n P _ T₀ β = Set.univ from X.fiber_class]; trivial)
    exact (hz'' s hz').symm.trans ((markedMapFibreDegree_eq_of_iso Y.scheme Y.structureMap n
      ((Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.structureMap n).mapId
        (LocallyDiscrete.mk (op P)))).app T₀)).trans h0)
  have hc := complexFiberClass_eq_zero_contracts_all_components Y n₀ B
    ((complexFiberClass_eq_markedMapFibreDegree Y.scheme Y.structureMap P n₀ B
      (𝟙 P)).trans ((oneNode_fibreDegree_of_descendedDegreeOpen_top Y
        (T := P) B β htop (𝟙 P)).trans zero))
  have := stable_contracted_curve_three_markings B.of.obj B.of.property hs hc
  omega
end HodgeAtoms
