module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
public import Hironaka.Scheme.ProjectiveBundle.Defs
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- The all-base-changes degree condition agrees with the glued open being the whole base. -/
@[blueprint "arbitrary_base_comparisons_substack"]
theorem arbitraryBaseDescentComparisonsSubstack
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
    ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY))),
      Stack.homologicalDegreeSubstackCondition Y sY n S ξ β ↔ loci β = ⊤ := by
  intro β
  change (∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S)
      (m : Stack.FiniteTypeModelData sY n U
        (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)),
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
        Y sY n S ξ β U i m = Set.univ) ↔ loci β = ⊤
  constructor
  · intro h
    have hAffine : ∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S) (hU : IsAffine U.left),
        i.left ⁻¹' (loci β : Set S.left) = Set.univ := by
      intro U i hU
      obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n S ξ β U i).1 hU
      rw [← hLoc U i hU β m]
      exact h U i m
    apply TopologicalSpace.Opens.ext
    apply Set.ext
    intro x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨W, hW, hxW, _⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.left.Opens) by simp)
      let U := Over.mk (W.ι ≫ S.hom)
      let i : U ⟶ S := Over.homMk W.ι rfl
      have hWpre : W.ι ⁻¹' (loci β : Set S.left) = Set.univ := by
        simpa [U, i] using hAffine U i hW
      let xW : (↑W : Set S.left) := ⟨x, hxW⟩
      have hxpre : xW ∈ W.ι ⁻¹' (loci β : Set S.left) := by
        rw [hWpre]
        exact Set.mem_univ _
      change x ∈ loci β at hxpre
      exact hxpre
  · intro hloci U i m
    apply Set.eq_univ_iff_forall.mpr
    intro p
    let A := U.left.residueField p
    let baseMap : CommRingCat.of ℂ ⟶ A :=
      Spec.preimage (U.left.fromSpecResidueField p ≫ U.hom)
    let : Algebra ℂ A := baseMap.hom.toAlgebra
    let V : Over (Spec (.of ℂ)) :=
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    have hV : V.hom = U.left.fromSpecResidueField p ≫ U.hom := Spec.map_preimage _
    let j : V ⟶ U :=
      Over.homMk (U.left.fromSpecResidueField p) (Spec.map_preimage _).symm
    let F := Stack.markedMapSlicePseudofunctor sY n
    let xU := (F.map i.op.toLoc).toFunctor.obj ξ
    let mV : Stack.FiniteTypeModelData sY n V
        ((F.map (j ≫ i).op.toLoc).toFunctor.obj ξ) :=
      { T := m.T
        finiteType := m.finiteType
        eta := m.eta
        phi := j ≫ m.phi
        theta :=
          (Cat.Hom.toNatIso (F.mapComp m.phi.op.toLoc j.op.toLoc)).app m.eta ≪≫
            (F.map j.op.toLoc).toFunctor.mapIso m.theta ≪≫
            (Cat.Hom.toNatIso (F.mapComp i.op.toLoc j.op.toLoc).symm).app ξ }
    let v : V.left := IsLocalRing.closedPoint A
    have hjv : j.left v = p := U.left.fromSpecResidueField_apply p v
    have hVaff : IsAffine V.left := by
      dsimp [V]
      infer_instance
    have hRestr := hLoc V (j ≫ i) hVaff β mV
    rw [hloci] at hRestr
    have hv : v ∈
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ β V (j ≫ i) mV := by
      rw [hRestr]
      simp
    simp only [Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment] at hv
    change m.phi.left.base p ∈
      Stack.markedMapDegreeLocus Y sY n m.T m.finiteType.1 m.eta β
    simpa [mV, Scheme.Hom.comp_apply, hjv] using hv

end HodgeAtoms
