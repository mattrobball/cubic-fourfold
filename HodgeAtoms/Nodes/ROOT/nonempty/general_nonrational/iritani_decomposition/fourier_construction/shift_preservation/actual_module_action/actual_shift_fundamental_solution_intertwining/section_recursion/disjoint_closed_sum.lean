module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.point_range
import StacksFrontier.AlgebraicGeometry.Morphisms.CoproductImmersion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Two closed immersions into a complex scheme locally of finite type that share no complex point
have disjoint images. -/
theorem disjoint_range_of_complexPoints {Y₁ Y₂ V : Over Sℂ} [LocallyOfFiniteType V.hom]
    (a : Y₁ ⟶ V) (b : Y₂ ⟶ V) [IsClosedImmersion a.left] [IsClosedImmersion b.left]
    (h : ∀ p q, Point.map a p ≠ Point.map b q) :
    Disjoint (Set.range a.left) (Set.range b.left) := by
  haveI : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hcl : IsClosed (Set.range a.left ∩ Set.range b.left) :=
    a.left.isClosedEmbedding.isClosed_range.inter b.left.isClosedEmbedding.isClosed_range
  obtain ⟨z, ⟨hza, hzb⟩, hz⟩ := nonempty_inter_closedPoints
    (Set.nonempty_iff_ne_empty.mpr hne) hcl.isLocallyClosed
  let q := (pointEquivClosedPoint V.hom).symm ⟨z, hz⟩
  let v : ComplexPoint V := Over.homMk q.val q.property
  have hv : v.left (IsLocalRing.closedPoint ℂ) = z :=
    congrArg Subtype.val ((pointEquivClosedPoint V.hom).apply_symm_apply ⟨z, hz⟩)
  obtain ⟨p₁, h₁⟩ := exists_complexPoint_of_mem_range a v (by rw [hv]; exact hza)
  obtain ⟨p₂, h₂⟩ := exists_complexPoint_of_mem_range b v (by rw [hv]; exact hzb)
  exact h p₁ p₂ (h₁.trans h₂.symm)

/-- Two closed immersions into a complex scheme locally of finite type that share no complex point
give a closed immersion of the disjoint union. -/
theorem isClosedImmersion_coprodDesc_of_complexPoints {Y₁ Y₂ V : Over Sℂ}
    [LocallyOfFiniteType V.hom] (a : Y₁ ⟶ V) (b : Y₂ ⟶ V)
    [IsClosedImmersion a.left] [IsClosedImmersion b.left]
    (h : ∀ p q, Point.map a p ≠ Point.map b q) :
    IsClosedImmersion (coprod.desc a b).left := by
  have hd : IsClosedImmersion (coprod.desc a.left b.left) :=
    Stacks.AlgebraicGeometry.isClosedImmersion_coprodDesc _ _ (disjoint_range_of_complexPoints a b h)
  have he : coprodComparison (Over.forget Sℂ) Y₁ Y₂ ≫ (coprod.desc a b).left =
      coprod.desc a.left b.left := by
    apply coprod.hom_ext
    · rw [inl_coprodComparison_assoc, coprod.inl_desc]
      exact congrArg (fun m : Y₁ ⟶ V => m.left) (coprod.inl_desc a b)
    · rw [inr_coprodComparison_assoc, coprod.inr_desc]
      exact congrArg (fun m : Y₂ ⟶ V => m.left) (coprod.inr_desc a b)
  haveI : IsIso (coprodComparison (Over.forget Sℂ) Y₁ Y₂) := by
    rw [← PreservesColimitPair.iso_hom]; infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
    (coprodComparison (Over.forget Sℂ) Y₁ Y₂) (coprod.desc a b).left).mp (he.symm ▸ hd)

/-- The map out of a disjoint union on complex points of the first summand. -/
theorem point_map_coprodDesc_inl {Y₁ Y₂ V : Over Sℂ} (a : Y₁ ⟶ V) (b : Y₂ ⟶ V)
    (p : ComplexPoint Y₁) :
    Point.map (coprod.desc a b) (Point.map (coprod.inl : Y₁ ⟶ Y₁ ⨿ Y₂) p) = Point.map a p :=
  (Point.map_comp_apply _ _ _).symm.trans
    (congrArg (fun m : Y₁ ⟶ V => Point.map m p) (coprod.inl_desc a b))

/-- The map out of a disjoint union on complex points of the second summand. -/
theorem point_map_coprodDesc_inr {Y₁ Y₂ V : Over Sℂ} (a : Y₁ ⟶ V) (b : Y₂ ⟶ V)
    (p : ComplexPoint Y₂) :
    Point.map (coprod.desc a b) (Point.map (coprod.inr : Y₂ ⟶ Y₁ ⨿ Y₂) p) = Point.map b p :=
  (Point.map_comp_apply _ _ _).symm.trans
    (congrArg (fun m : Y₂ ⟶ V => Point.map m p) (coprod.inr_desc a b))

end HodgeAtoms
