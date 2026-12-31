module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The special-point count is transported along an isomorphism of the relative
normalizations at `x` and `i x` that commutes with the normalization morphisms
and with `i`, provided `i` preserves the special-point condition (outside the
smooth locus, or on a marking) at every point. -/
theorem qrrSpecialPointWeight {K : Type} [Field K] {n m : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n)
    (D : PointedPrestableFamily (Spec (.of K)) m)
    (i : C.total ⟶ D.total) (x : C.total)
    (e : (C.total.fromSpecResidueField x).normalization ≅
      (D.total.fromSpecResidueField (i x)).normalization)
    (he : e.hom ≫ (D.total.fromSpecResidueField (i x)).fromNormalization =
      (C.total.fromSpecResidueField x).fromNormalization ≫ i)
    (h : ∀ z, (z ∉ C.toBase.smoothLocus ∨ ∃ j, z ∈ Set.range (C.marking j)) ↔
      (i z ∉ D.toBase.smoothLocus ∨ ∃ j, i z ∈ Set.range (D.marking j))) :
  HodgeAtoms.specialPointCount C x = HodgeAtoms.specialPointCount D (i x) := by
  have hν : ∀ a : (C.total.fromSpecResidueField x).normalization,
      (D.total.fromSpecResidueField (i x)).fromNormalization (e.hom a) =
        i ((C.total.fromSpecResidueField x).fromNormalization a) := fun a ↦ by
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
  have key2 : e.inv ≫ ((C.total.fromSpecResidueField x).fromNormalization ≫ i) =
      (D.total.fromSpecResidueField (i x)).fromNormalization := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have left_inv : ∀ a : (C.total.fromSpecResidueField x).normalization,
      e.inv (e.hom a) = a := fun a ↦ by
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  have right_inv : ∀ b : (D.total.fromSpecResidueField (i x)).normalization,
      e.hom (e.inv b) = b := fun b ↦ by
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    rfl
  unfold HodgeAtoms.specialPointCount
  dsimp only
  refine Set.ncard_congr (fun a _ ↦ e.hom a) ?_ ?_ ?_
  · intro a ha
    rw [Set.mem_ofPred_eq, hν a]
    exact (h _).mp ha
  · intro a b _ _ hab
    have hab' := congrArg (fun y ↦ e.inv y) hab
    rwa [left_inv a, left_inv b] at hab'
  · intro b hb
    refine ⟨e.inv b, ?_, right_inv b⟩
    rw [Set.mem_ofPred_eq]
    apply (h _).mpr
    have key2b : (e.inv ≫ ((C.total.fromSpecResidueField x).fromNormalization ≫ i)) b =
        (D.total.fromSpecResidueField (i x)).fromNormalization b := by rw [key2]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at key2b
    rw [key2b]
    exact hb

end HodgeAtoms
