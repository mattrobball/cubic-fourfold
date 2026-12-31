module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_triangle_projector
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms.Stack

/-- The boundary of the obstruction triangle lands in the fixed summand if the
other boundary and the composite to the shifted cotangent object are fixed.
The complementary projector factors through the boundary and is zero on homology. -/
theorem bigJFixed_domain_identity {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V S E G K : DerivedCategory C} {a : U ⟶ V} {b : V ⟶ S} {j : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (A : Retract E U) (L : Retract G V)
    (ha : a ≫ L.r ≫ L.i = A.r ≫ A.i ≫ a)
    (hb : L.r ≫ L.i ≫ b = b) (r : U ⟶ K)
    (d : U ⟶ U) (ha₀ : A.i ≫ d = 0) (hd₀ : IsIso (d + A.r ≫ A.i))
    (hj : j ≫ d⟦(1 : ℤ)⟧' ≫ r⟦(1 : ℤ)⟧' = 0)
    (hs : S.IsGE (-1)) (hr : ∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor C i).map r)) :
    j ≫ (A.r ≫ A.i)⟦(1 : ℤ)⟧' = j := by
  obtain ⟨Z, N, hn, hd⟩ := bigJFixed_arm_triangle_projector full A L ha
  let p := N.r ≫ N.i
  have h : j ≫ (A.r ≫ A.i)⟦(1 : ℤ)⟧' = p ≫ j := by
    rw [Functor.map_comp, hd, Category.assoc]
  have h₁ : b ≫ (𝟙 S - p) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, hn, hb, sub_self]
  obtain ⟨t, ht⟩ := Triangle.yoneda_exact₃ _ full (𝟙 S - p) h₁
  change 𝟙 S - p = j ≫ t at ht
  have hp : p ≫ p = p := by unfold p; rw [Category.assoc, N.retract_assoc]
  have he : (𝟙 S - p) ≫ (𝟙 S - p) = 𝟙 S - p := by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, hp,
      sub_self, sub_zero]
  have hi : IsIso p := by
    apply (DerivedCategory.isIso_iff C p).mpr
    intro i
    let F := homologyFunctor C i
    have hz : F.map (𝟙 S - p) = 0 := by
      by_cases hi : i < -1
      · exact (isZero_of_isGE S (-1) i hi).eq_of_src _ _
      have hu : IsIso (F.map (r⟦(1 : ℤ)⟧')) :=
        (NatIso.isIso_map_iff ((homologyFunctor C 0).shiftIso 1 i (1 + i) rfl) r).mpr
          (hr _ (by omega))
      have hjd : F.map (j ≫ d⟦(1 : ℤ)⟧') = 0 := by
        apply (cancel_mono (F.map (r⟦(1 : ℤ)⟧'))).mp
        rw [← Functor.map_comp, Category.assoc, hj, Functor.map_zero, zero_comp]
      have hv : F.map ((𝟙 S - p) ≫ j) = 0 := by
        apply (cancel_mono (F.map ((d + A.r ≫ A.i)⟦(1 : ℤ)⟧'))).mp
        rw [← Functor.map_comp, Category.assoc, Functor.map_add, Preadditive.comp_add, h,
          Preadditive.sub_comp, Category.id_comp, Preadditive.comp_add, ← Category.assoc p j,
          ← h, Category.assoc j, ← Functor.map_comp, Category.assoc, ha₀, comp_zero, Functor.map_zero,
          comp_zero, h, ← Category.assoc p, hp, zero_add, add_sub_cancel_right, hjd, zero_comp]
      rw [← he, show (𝟙 S - p) ≫ (𝟙 S - p) = (𝟙 S - p) ≫ j ≫ t from congrArg ((𝟙 S - p) ≫ ·) ht, ← Category.assoc, Functor.map_comp, hv, zero_comp]
    rw [F.map_sub, F.map_id, sub_eq_zero] at hz
    change IsIso (F.map p)
    rw [← hz]
    infer_instance
  rw [h, show p = 𝟙 S from (cancel_epi p).mp (hp.trans (Category.comp_id _).symm), Category.id_comp]

end HodgeAtoms.Stack
