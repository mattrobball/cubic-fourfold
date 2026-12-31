module

public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The space of points of a sheaf that is quasi-compact over a quasi-compact scheme is
quasi-compact. -/
theorem compactSpace_points_of_isQuasiCompactHom {B : Scheme.{u}} [CompactSpace B]
    {F : SchemePresheaf.{u}} (q : F ⟶ yoneda.obj B) (hq : IsQuasiCompactHom q) :
    CompactSpace (Points F) := by
  let 𝒰 := B.affineCover.finiteSubcover
  have h𝒰 : ∀ i, CompactSpace (Points (pullback q (yoneda.map (𝒰.f i)))) := fun i =>
    (isQuasiCompactHom_iff q).1 hq (𝒰.X i) inferInstance (𝒰.f i)
  have hcov : (Set.univ : Set (Points F)) =
      ⋃ i, Set.range (Points.map (pullback.fst q (yoneda.map (𝒰.f i)))) := by
    refine (Set.eq_univ_iff_forall.2 fun x => ?_).symm
    induction x using Points.ind with
    | mk a =>
      obtain ⟨S, hS, x⟩ := a
      obtain ⟨hsub, ⟨s⟩⟩ := isSpecOfField_subsingleton hS
      let b : S ⟶ B := yoneda.preimage (yonedaEquiv.symm x ≫ q)
      have hb : yoneda.map b = yonedaEquiv.symm x ≫ q := yoneda.map_preimage _
      obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (b s)
      let l : S ⟶ 𝒰.X i := IsOpenImmersion.lift (𝒰.f i) b (by
        rintro _ ⟨t, rfl⟩
        exact ⟨y, by rw [hy, Subsingleton.elim s t]⟩)
      have hl : l ≫ 𝒰.f i = b := IsOpenImmersion.lift_fac _ _ _
      let k : yoneda.obj S ⟶ pullback q (yoneda.map (𝒰.f i)) :=
        pullback.lift (yonedaEquiv.symm x) (yoneda.map l) (by rw [← hb, ← yoneda.map_comp, hl])
      have hk : (pullback.fst q (yoneda.map (𝒰.f i))).app (op S) (yonedaEquiv k) = x := by
        have h := yonedaEquiv_comp k (pullback.fst q (yoneda.map (𝒰.f i)))
        rw [pullback.lift_fst, Equiv.apply_symm_apply] at h
        exact h.symm
      refine Set.mem_iUnion.2 ⟨i, Points.mk ⟨S, hS, yonedaEquiv k⟩, ?_⟩
      rw [Points.map_mk]
      exact congrArg (fun z => Points.mk (⟨S, hS, z⟩ : FieldPoint F)) hk
  refine isCompact_univ_iff.mp ?_
  rw [hcov]
  exact isCompact_iUnion fun i => isCompact_range (pointsMap_continuous _)

end HodgeAtoms.Stack
