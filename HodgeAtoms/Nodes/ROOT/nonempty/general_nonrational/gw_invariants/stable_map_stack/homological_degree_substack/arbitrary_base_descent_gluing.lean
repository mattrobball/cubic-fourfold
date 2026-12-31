module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.model_degree_open_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_cover
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_complex_point_in_component
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment.api
import TauCeti.Topology.Sets.Opens
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- For a complex target and an arbitrary complex base, the modelwise loci of a genus-zero
marked map restrict along open immersions between affine schemes and glue to a clopen partition.
The pullback characterization applies to every morphism from an affine complex scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_gluing"]
theorem arbitraryBaseDescentGlues
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY] (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S))) :
    ∃ loci : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY)) → S.left.Opens,
      (∀ γ, IsClosed (loci γ : Set S.left)) ∧
      (∀ γ γ', γ ≠ γ' → Disjoint (loci γ : Set S.left) (loci γ' : Set S.left)) ∧
      (Set.iUnion (fun γ => (loci γ : Set S.left)) = Set.univ) ∧
      (∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S) (hU : IsAffine U.left)
        (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
          (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
        (m : Stack.FiniteTypeModelData sY n U
          (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
            Y sY n S ξ γ U i m = i.left ⁻¹' (loci γ : Set S.left)) ∧
      (∀ (V U : Over (Spec (.of ℂ))) (j : V ⟶ U) (i : U ⟶ S)
        [IsOpenImmersion j.left] (hV : IsAffine V.left) (hU : IsAffine U.left)
        (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
          (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
        (mU : Stack.FiniteTypeModelData sY n U
          (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
        let F := Stack.markedMapSlicePseudofunctor sY n
        let mV : Stack.FiniteTypeModelData sY n V
            (((F.map (j ≫ i).op.toLoc).toFunctor.obj ξ)) :=
          { T := mU.T
            finiteType := mU.finiteType
            eta := mU.eta
            phi := j ≫ mU.phi
            theta :=
              (Cat.Hom.toNatIso (F.mapComp mU.phi.op.toLoc j.op.toLoc)).app mU.eta ≪≫
                (F.map j.op.toLoc).toFunctor.mapIso mU.theta ≪≫
                (Cat.Hom.toNatIso (F.mapComp i.op.toLoc j.op.toLoc).symm).app ξ }
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ V (j ≫ i) mV =
        j.left ⁻¹' Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ U i mU) := by
  let loci := Stack.markedMapDescendedDegreeOpen sY n S ξ
  have hUnique (x : S.left) : ∃! γ, x ∈ loci γ := by
    obtain ⟨L, hL, hxL, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by simp)
    let U := Over.mk (L.ι ≫ S.hom)
    let i : U ⟶ S := Over.homMk L.ι rfl
    let y : U.left := ⟨x, hxL⟩
    obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n S ξ 0 U i).1 hL
    have : LocallyOfFiniteType m.T.hom := m.finiteType.1
    have : QuasiCompact m.T.hom := m.finiteType.2
    have hMem (γ) : m.phi.left y ∈ finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ ↔
        x ∈ loci γ :=
      SetLike.ext_iff.mp (Stack.modelDegreeOpen_pullback Y sY n S ξ γ U i m) y
    obtain ⟨γ, hγ⟩ := finiteTypeHomologicalDegreeOpen_cover Y sY n m.T m.eta (m.phi.left y)
    refine ⟨γ, (hMem γ).mp hγ, ?_⟩
    obtain ⟨s, hs⟩ := finiteTypeComplexPointInComponent m.T (m.phi.left y)
    have hDegree (δ) (hδ : x ∈ loci δ) :
        markedMapFibreDegree Y sY n
          (((Stack.markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj m.eta) = δ := by
      have h : m.phi.left y ∈ (finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta δ : Set m.T.left) :=
        (hMem δ).mpr hδ
      rw [coe_finiteTypeHomologicalDegreeOpen, Stack.mem_markedMapDegreeLocus_iff] at h
      obtain ⟨_, ⟨t, rfl⟩, ht, hall⟩ := h
      exact hall s (by rw [connectedComponent_eq ht]; exact hs)
    exact fun δ hδ => (hDegree δ hδ).symm.trans (hDegree γ ((hMem γ).mp hγ))
  have hDisj : ∀ γ δ, γ ≠ δ → Disjoint (loci γ : Set S.left) (loci δ : Set S.left) :=
    fun _ _ hne => Set.disjoint_left.mpr fun {x} hx hx' => hne ((hUnique x).unique hx hx')
  have hTop : (⨆ γ, loci γ) = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr (hUnique x).exists
  have hp : Pairwise fun γ δ => Disjoint (loci γ) (loci δ) := by
    intro γ δ hne W hW hW' x hx
    exact Set.disjoint_left.mp (hDisj γ δ hne) (hW hx) (hW' hx)
  refine ⟨loci, fun γ =>
    (TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top
      loci hTop hp γ).isClosed, hDisj, ?_, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hUnique x).exists
  · intro U i _ γ m
    have : LocallyOfFiniteType m.T.hom := m.finiteType.1
    rw [Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def,
      ← coe_finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ]
    exact congrArg (fun A : U.left.Opens => (A : Set U.left))
      (Stack.modelDegreeOpen_pullback Y sY n S ξ γ U i m)
  · intro V U j i _ _ _ γ mU F mV
    rw [Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def,
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def]
    exact (Set.preimage_preimage (f := j.left) (g := mU.phi.left)
      (s := Stack.markedMapDegreeLocus Y sY n mU.T mU.finiteType.1 mU.eta γ)).symm

end HodgeAtoms
