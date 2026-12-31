module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_base_change
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The descended degree loci partition the base, are invariant, commute with base change and
represent degree, and degree is local on jointly surjective families. -/
@[blueprint "homdeg_base_loci"]
theorem homdeg_base_loci
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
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
  intro S ξ
  have hp := (homdeg_base_loci_partition Y n) S ξ
  rcases hp with ⟨hdegree, hdisjoint, hcover⟩
  have hbase := homdeg_base_loci_base_change Y n S ξ
  refine ⟨hdegree, hdisjoint, hcover, homdeg_base_loci_iso Y.structureMap n S ξ, hbase, ?_⟩
  intro β I Sᵢ g surj
  have hpull (i : I) := ((hbase (Sᵢ i) (g i)).1 β).1
  constructor
  · intro h i
    have hEq : markedMapDescendedDegreeOpen Y.structureMap n S ξ β = ⊤ := h
    show markedMapDescendedDegreeOpen Y.structureMap n (Sᵢ i) _ β = ⊤
    rw [hpull i, hEq, Scheme.Hom.preimage_top]
  · intro h
    apply top_unique
    intro s _
    obtain ⟨i, t, rfl⟩ := surj s
    have hi : markedMapDescendedDegreeOpen Y.structureMap n (Sᵢ i) _ β = ⊤ := h i
    have ht : t ∈ (g i).left ⁻¹ᵁ markedMapDescendedDegreeOpen Y.structureMap n S ξ β := by
      rw [← hpull i, hi]
      trivial
    exact ht

end HodgeAtoms.Stack
