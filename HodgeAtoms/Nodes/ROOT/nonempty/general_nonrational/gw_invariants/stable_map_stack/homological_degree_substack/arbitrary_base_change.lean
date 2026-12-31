module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci

public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The descended degree opens partition every complex base, commute with base change,
and represent the degree condition. The opens are invariant under isomorphism. The degree
condition cuts out a replete full sub-pseudofunctor of marked maps, can be tested on jointly
surjective families, and agrees with the finite-type degree condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change"]
theorem arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
    let stable := stableMapObjectProperty Y.structureMap n
    (∀ β, ∃ hPull : (degree β).IsClosedUnderMapObj,
      (degree β).IsClosedUnderIsomorphisms ∧
      (letI := hPull
       ∀ T, IsGroupoid ((degree β).fullsubcategory.obj T) ∧
         Nonempty (((degree β).ι.app T).toFunctor.FullyFaithful)) ∧
      (let stableDegree : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
       stableDegree.IsClosedUnderMapObj)) ∧
    (∀ (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] β,
      (degree β).prop (LocallyDiscrete.mk (op S)) =
        (fun ξ => finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n S ξ β = ⊤)) ∧
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj (LocallyDiscrete.mk (op S))),
      let U := markedMapDescendedDegreeOpen Y.structureMap n S ξ
      (∀ γ, IsOpenImmersion (U γ).ι ∧ IsClosedImmersion (U γ).ι ∧
        let Sγ := Over.mk ((U γ).ι ≫ S.hom)
        let j : Sγ ⟶ S := Over.homMk (U γ).ι rfl
        (degree γ).prop (LocallyDiscrete.mk (op Sγ)) ((F.map j.op.toLoc).toFunctor.obj ξ)) ∧
      Pairwise (fun γ δ => Disjoint ((U γ : S.left.Opens) : Set S.left) (U δ : Set S.left)) ∧
      (⋃ γ, (U γ : Set S.left)) = Set.univ ∧
      (∀ (η : F.obj (LocallyDiscrete.mk (op S))), Nonempty (ξ ≅ η) → ∀ γ,
        U γ = markedMapDescendedDegreeOpen Y.structureMap n S η γ) ∧
      (∀ (S' : Over (Spec (.of ℂ))) (g : S' ⟶ S),
        let ξ' := (F.map g.op.toLoc).toFunctor.obj ξ
        let U' := markedMapDescendedDegreeOpen Y.structureMap n S' ξ'
        (∀ γ, U' γ = g.left ⁻¹ᵁ U γ ∧
          Nonempty (Over.mk (U' γ).ι ≅ Over.mk (pullback.fst g.left (U γ).ι))) ∧
        ∀ β, (degree β).prop (LocallyDiscrete.mk (op S')) ξ' ↔
          let Sβ := Over.mk ((U β).ι ≫ S.hom)
          let j : Sβ ⟶ S := Over.homMk (U β).ι rfl
          ∃! lift : S' ⟶ Sβ, lift ≫ j = g) ∧
      (∀ β (I : Type*) (Sᵢ : I → Over (Spec (.of ℂ))) (g : ∀ i, Sᵢ i ⟶ S),
        (∀ s : S.left, ∃ (i : I) (t : (Sᵢ i).left), (g i).left t = s) →
        ((degree β).prop (LocallyDiscrete.mk (op S)) ξ ↔
          ∀ i, (degree β).prop (LocallyDiscrete.mk (op (Sᵢ i)))
            ((F.map (g i).op.toLoc).toFunctor.obj ξ))) := by
  dsimp only
  exact ⟨homdeg_base_closure Y n, homdeg_base_finite_type Y n, homdeg_base_loci Y n⟩

end HodgeAtoms.Stack
