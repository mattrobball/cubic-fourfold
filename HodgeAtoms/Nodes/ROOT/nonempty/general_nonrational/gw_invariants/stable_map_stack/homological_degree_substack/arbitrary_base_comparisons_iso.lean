module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment
@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- Compatible glued degree loci are invariant under isomorphism of the marked map. -/
@[blueprint "arbitrary_base_comparisons_iso"]
theorem arbitraryBaseDescentComparisonsIso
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
          Y sY n S ξ γ U i m = i.left ⁻¹' (loci γ : Set S.left))
    (ξ' : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (hIso : Nonempty (ξ ≅ ξ'))
    (loci' : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint (Over.mk sY)) → S.left.Opens)
    (hLoc' : ∀ (U : Over (Spec (.of ℂ))) (i : U ⟶ S) (hU : IsAffine U.left)
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (AlgebraicGeometry.ComplexPoint (Over.mk sY)))
      (m : Stack.FiniteTypeModelData sY n U
        (((Stack.markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ')),
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ' γ U i m = i.left ⁻¹' (loci' γ : Set S.left)) :
    loci = loci' := by
  classical
  funext γ
  ext p
  let A := S.left.residueField p
  let baseMap : CommRingCat.of ℂ ⟶ A :=
    Spec.preimage (S.left.fromSpecResidueField p ≫ S.hom)
  let : Algebra ℂ A := baseMap.hom.toAlgebra
  let U : Over (Spec (.of ℂ)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
  let i : U ⟶ S :=
    Over.homMk (S.left.fromSpecResidueField p) (Spec.map_preimage _).symm
  let F := Stack.markedMapSlicePseudofunctor sY n
  let x := (F.map i.op.toLoc).toFunctor.obj ξ
  have hU : IsAffine U.left := by
    dsimp [U]
    infer_instance
  obtain ⟨m⟩ := (arbitraryBaseDescent Y sY n S ξ γ U i).1 hU
  let m' : Stack.FiniteTypeModelData sY n U ((F.map i.op.toLoc).toFunctor.obj ξ') :=
    { T := m.T
      finiteType := m.finiteType
      eta := m.eta
      phi := m.phi
      theta := m.theta ≪≫ (F.map i.op.toLoc).toFunctor.mapIso hIso.some }
  have hAssign :
      Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ γ U i m =
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y sY n S ξ' γ U i m' := rfl
  have hLoc₀ := hLoc U i hU γ m
  have hLoc₁ := hLoc' U i hU γ m'
  have hPre :
      i.left ⁻¹' (loci γ : Set S.left) =
        i.left ⁻¹' (loci' γ : Set S.left) :=
    hLoc₀.symm.trans (hAssign.trans hLoc₁)
  have hMem := congrArg (fun t : Set U.left => IsLocalRing.closedPoint A ∈ t) hPre
  have hp : i.left (IsLocalRing.closedPoint A) = p :=
    S.left.fromSpecResidueField_apply p _
  have hMemIff := Iff.of_eq hMem
  change (i.left (IsLocalRing.closedPoint A) ∈ (loci γ : Set S.left)) ↔
    (i.left (IsLocalRing.closedPoint A) ∈ (loci' γ : Set S.left)) at hMemIff
  rw [hp] at hMemIff
  exact hMemIff

end HodgeAtoms
