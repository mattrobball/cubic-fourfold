module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_finite_type
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- A genus-zero marked map over `Spec ℂ` to a smooth projective complex variety whose
homological degree is `β` has integral fiber class `β` at the unique complex point of
`Spec ℂ`. -/
@[blueprint "degree_zero_fiber_class"]
theorem degreeZero_complexFiberClass_eq_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (ξ : MarkedMapObject Y.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) n)
    (hdeg : (markedMapDegreeObjectProperty Y.structureMap n β).prop
      ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩ ξ) :
    complexFiberClass (Over.mk Y.structureMap) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) n ξ
      (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) = β := by
  let pt : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  haveI : LocallyOfFiniteType pt.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  haveI : QuasiCompact pt.hom := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
  have hopen : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n pt ξ β = ⊤ := by
    have h := congrFun (HodgeAtoms.Stack.homdeg_base_finite_type Y n pt β) ξ
    exact h ▸ hdeg
  apply complexFiberClass_eq_of_mem_markedMapDegreeLocus
  show Point.underlying (𝟙 pt) ∈
    (finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n pt ξ β : Set pt.left)
  rw [hopen, TopologicalSpace.Opens.coe_top]
  exact Set.mem_univ _

end HodgeAtoms
