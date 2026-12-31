module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

@[blueprint "homdeg_base_loci_base_change_factor"]
theorem homdeg_base_loci_base_change_factor
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj (LocallyDiscrete.mk (op S))),
      let U := markedMapDescendedDegreeOpen Y.structureMap n S ξ
      ∀ (S' : Over (Spec (.of ℂ))) (g : S' ⟶ S),
        let ξ' := (F.map g.op.toLoc).toFunctor.obj ξ
        let U' := markedMapDescendedDegreeOpen Y.structureMap n S' ξ'
        (∀ γ, U' γ = g.left ⁻¹ᵁ U γ) →
        ∀ β, (degree β).prop (LocallyDiscrete.mk (op S')) ξ' ↔
          let Sβ := Over.mk ((U β).ι ≫ S.hom)
          let j : Sβ ⟶ S := Over.homMk (U β).ι rfl
          ∃! lift : S' ⟶ Sβ, lift ≫ j = g := by
  dsimp only
  intro S ξ S' g hOpen β
  have hEq := hOpen β
  constructor
  · intro hTop
    have hTop' : markedMapDescendedDegreeOpen Y.structureMap n S'
        (((markedMapSlicePseudofunctor Y.structureMap n).map g.op.toLoc).toFunctor.obj ξ) β = ⊤ :=
      hTop
    have hPre : g.left ⁻¹ᵁ markedMapDescendedDegreeOpen Y.structureMap n S ξ β = ⊤ := by
      rw [← hEq]
      exact hTop'
    have hRange : Set.range g.left ⊆ Set.range
        (markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      have hy : y ∈ g.left ⁻¹ᵁ markedMapDescendedDegreeOpen Y.structureMap n S ξ β := by
        rw [hPre]
        simp
      rw [Scheme.Hom.mem_preimage] at hy
      exact ⟨⟨g.left y, hy⟩, rfl⟩
    refine ⟨Over.homMk
      (IsOpenImmersion.lift
        (markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι g.left hRange)
      (by
        simp only [Over.mk_hom]
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
        exact Over.w g), ?_, ?_⟩
    · apply Over.OverMorphism.ext
      show _ = _
      simp only [Over.comp_left, Over.homMk_left]
      exact IsOpenImmersion.lift_fac _ _ _
    · intro lift hlift
      apply Over.OverMorphism.ext
      show lift.left = _
      simp only [Over.homMk_left]
      apply IsOpenImmersion.lift_uniq _ _ _ _
      have hleft : lift.left ≫ (markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι = g.left := by
        have h := congrArg Over.Hom.left hlift
        simpa [Over.comp_left] using h
      exact hleft
  · rintro ⟨lift, hcomp, -⟩
    have hleft : g.left = lift.left ≫ (markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι := by
      have h := congrArg Over.Hom.left hcomp
      simpa [Over.comp_left] using h.symm
    have hPre : markedMapDescendedDegreeOpen Y.structureMap n S'
        (((markedMapSlicePseudofunctor Y.structureMap n).map g.op.toLoc).toFunctor.obj ξ) β = ⊤ := by
      rw [hEq]
      apply SetLike.ext
      intro x
      constructor
      · intro _
        trivial
      · intro _
        have hcomp' : (lift.left ≫ (markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι) ⁻¹ᵁ
            markedMapDescendedDegreeOpen Y.structureMap n S ξ β = ⊤ := by
          rw [show (lift.left ≫ (markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι) ⁻¹ᵁ
              markedMapDescendedDegreeOpen Y.structureMap n S ξ β =
              lift.left ⁻¹ᵁ ((markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι ⁻¹ᵁ
                markedMapDescendedDegreeOpen Y.structureMap n S ξ β) from rfl]
          rw [Scheme.Opens.ι_preimage_self]
          exact Scheme.Hom.preimage_top lift.left
        have hx : x ∈ (lift.left ≫ (markedMapDescendedDegreeOpen Y.structureMap n S ξ β).ι) ⁻¹ᵁ
            markedMapDescendedDegreeOpen Y.structureMap n S ξ β := by
          rw [hcomp']
          simp
        rwa [← hleft] at hx
    exact hPre

end HodgeAtoms.Stack
