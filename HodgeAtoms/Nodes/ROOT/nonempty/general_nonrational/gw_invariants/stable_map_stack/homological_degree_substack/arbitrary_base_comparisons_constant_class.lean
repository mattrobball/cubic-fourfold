module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_comparisons_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_cover
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Topology.JacobsonSpace
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
public import Hironaka.Scheme.ProjectiveBundle.Defs
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- On a locally finite-type base the glued degree open is the whole base iff every fiber has that class. -/
@[blueprint "arbitrary_base_comparisons_constant_class"]
theorem arbitraryBaseDescentComparisonsConstantClass
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY] (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (loci : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)) → S.left.Opens)
    (hLoc : ∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S) (hU : IsAffine U.left)
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
      (m : Stack.FiniteTypeModelData sY n U
        (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ U i m = i.left ⁻¹' (loci γ : Set S.left)) :
    ∀ [LocallyOfFiniteType S.hom]
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY))),
      (loci β = ⊤) ↔
        ∀ s : AlgebraicGeometry.ComplexPoint S,
          complexFiberClass (Over.mk sY) S n ξ s = β := by
  intro _ β
  constructor
  · -- (→): the whole base is in the degree locus, so every fiber has class β.
    intro htop s
    have hmem : s.underlying ∈ (loci β : Set S.left) := by
      rw [htop]
      exact Set.mem_univ _
    exact arbitraryBaseDescentComparisonsFiberClass Y sY n S ξ loci hLoc β s hmem
  · -- (←): every fiber has class β, so the degree locus is the whole base.
    intro hall
    apply le_antisymm le_top
    intro x _
    obtain ⟨W, hW, hxW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (U := (⊤ : S.left.Opens)) (Set.mem_univ x)
    let U : Over (Spec (.of ℂ)) := Over.mk (W.ι ≫ S.hom)
    let i : U ⟶ S := Over.homMk W.ι rfl
    obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n S ξ β U i).1 hW
    letI : LocallyOfFiniteType m.T.hom := m.finiteType.1
    letI : QuasiCompact m.T.hom := m.finiteType.2
    obtain ⟨γ, hγ⟩ :=
      finiteTypeHomologicalDegreeOpen_cover Y sY n m.T m.eta (m.phi.left ⟨x, hxW⟩)
    have hγ' : m.phi.left ⟨x, hxW⟩ ∈
        Stack.markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta γ := hγ
    have hγ'' := hγ'
    obtain ⟨Z, hZcomp, hZmem, hZfib⟩ := hγ'
    have hZclosed : IsClosed Z := by
      obtain ⟨t₀, ht₀⟩ := hZcomp
      rw [ht₀]
      haveI : IsNoetherian m.T.left := by
        haveI : IsLocallyNoetherian m.T.left :=
          LocallyOfFiniteType.isLocallyNoetherian m.T.hom
        haveI : CompactSpace m.T.left :=
          QuasiCompact.compactSpace_of_compactSpace m.T.hom
        exact {}
      exact (isClopen_connectedComponent (x := t₀)).isClosed
    have hφZclosed : IsClosed (m.phi.left ⁻¹' Z) :=
      hZclosed.preimage (m.phi).left.continuous
    have hne : (m.phi.left ⁻¹' Z).Nonempty := ⟨⟨x, hxW⟩, hZmem⟩
    haveI : LocallyOfFiniteType U.hom :=
      inferInstanceAs (LocallyOfFiniteType (W.ι ≫ S.hom))
    haveI : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
    obtain ⟨x', hx'mem, hx'closed⟩ :=
      nonempty_inter_closedPoints (X := U.left) (Z := m.phi.left ⁻¹' Z)
        hne hφZclosed.isLocallyClosed
    let z := (AlgebraicGeometry.pointEquivClosedPoint U.hom).symm ⟨x', hx'closed⟩
    let u : AlgebraicGeometry.ComplexPoint U := Over.homMk z.1 z.2
    have hu : u.underlying = x' :=
      pointOfClosedPoint_apply U.hom x' hx'closed (IsLocalRing.closedPoint ℂ)
    -- The fiber class over T at t = u ≫ φ is γ by the degree locus description.
    have hfiber : complexFiberClass (Over.mk sY) m.T n m.eta (u ≫ m.phi) = γ := by
      apply complexFiberClass_eq_of_mem_markedMapDegreeLocus
      have hmem : Point.underlying (u ≫ m.phi) ∈
          Stack.markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta γ :=
        ⟨Z, hZcomp, by
          have h1 : Point.underlying (u ≫ m.phi) =
              m.phi.left (Point.underlying u) := Point.underlying_map m.phi u
          rw [h1, hu]
          exact hx'mem, hZfib⟩
      exact hmem
    -- ... and it is β by pulling back to S.
    have hβ : complexFiberClass (Over.mk sY) m.T n m.eta (u ≫ m.phi) = β := by
      have step1 :
          complexFiberClass (Over.mk sY) U n
              (((Stack.markedMapSlicePseudofunctor sY n).map m.phi.op.toLoc).toFunctor.obj m.eta) u =
            complexFiberClass (Over.mk sY) m.T n m.eta (u ≫ m.phi) :=
        complexFiberClass_pullback (Over.mk sY) m.T U n m.phi m.eta u
      have step2 :
          complexFiberClass (Over.mk sY) U n
              ((((Stack.markedMapSlicePseudofunctor sY n).map m.phi.op.toLoc).toFunctor.obj m.eta)) u =
            complexFiberClass (Over.mk sY) U n
              ((((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)) u :=
        complexFiberClass_iso (Over.mk sY) U n m.theta u
      have step3 :
          complexFiberClass (Over.mk sY) U n
              ((((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)) u =
            complexFiberClass (Over.mk sY) S n ξ (u ≫ i) :=
        complexFiberClass_pullback (Over.mk sY) S U n i ξ u
      rw [step3, hall] at step2
      rw [← step1]
      exact step2
    have hγβ : γ = β := hfiber.symm.trans hβ
    have hfinal : m.phi.left ⟨x, hxW⟩ ∈
        (finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta β : Set m.T.left) := by
      have h2 : m.phi.left ⟨x, hxW⟩ ∈
          Stack.markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta β :=
        hγβ ▸ hγ''
      exact h2
    have hmod :
        (⟨x, hxW⟩ : U.left) ∈ (Over.Hom.left i) ⁻¹' (loci β : Set S.left) := by
      rw [← hLoc U i hW β m]
      exact hfinal
    exact hmod

end HodgeAtoms
