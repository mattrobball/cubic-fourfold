module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A morphism which is a product étale locally on its target has the same property after base change. -/
@[blueprint "HodgeAtoms.IsEtaleLocallyProduct.baseChange"]
theorem IsEtaleLocallyProduct.baseChange {S B B' Y Y' : Scheme.{u}} {b₀ : B ⟶ S} {y : Y ⟶ B}
    (h : IsEtaleLocallyProduct y b₀) {i : B' ⟶ B} {y' : Y' ⟶ B'} {v : Y' ⟶ Y}
    (sq : IsPullback v y' y i) : IsEtaleLocallyProduct y' (i ≫ b₀) := by
  obtain ⟨F, L, q, l, hl, hs, z, hz⟩ := h.exists_product
  have P : IsPullback (pullback.fst q (l ≫ b₀)) (pullback.snd q (l ≫ b₀)) q (l ≫ b₀) :=
    IsPullback.of_hasPullback _ _
  have A : IsPullback (z.hom ≫ pullback.fst y l) (pullback.snd q (l ≫ b₀)) y l :=
    (IsPullback.of_hasPullback y l).of_iso z.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by rw [← hz]; simp) (by simp) (by simp)
  -- the product over the new cover, mapped to the product over the old one
  let m := pullback.lift (pullback.fst q (pullback.snd l i ≫ i ≫ b₀))
    (pullback.snd q (pullback.snd l i ≫ i ≫ b₀) ≫ pullback.fst l i)
    (show _ = _ ≫ (l ≫ b₀) by
      rw [pullback.condition, Category.assoc, pullback.condition_assoc])
  have M : IsPullback m (pullback.snd q (pullback.snd l i ≫ i ≫ b₀)) (pullback.snd q (l ≫ b₀))
      (pullback.fst l i) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) P
    have h := IsPullback.of_hasPullback q (pullback.snd l i ≫ i ≫ b₀)
    rw [show pullback.fst l i ≫ l ≫ b₀ = pullback.snd l i ≫ i ≫ b₀ from pullback.condition_assoc _]
    simpa only [m, pullback.lift_fst] using h
  have N := M.paste_horiz A
  rw [pullback.condition] at N
  let k := sq.lift (m ≫ z.hom ≫ pullback.fst y l)
    (pullback.snd q (pullback.snd l i ≫ i ≫ b₀) ≫ pullback.snd l i)
    (by rw [N.w, Category.assoc])
  have K : IsPullback k (pullback.snd q (pullback.snd l i ≫ i ≫ b₀)) y' (pullback.snd l i) :=
    IsPullback.of_right (by simpa only [k, IsPullback.lift_fst] using N) (sq.lift_snd _ _ _) sq
  exact ⟨F, pullback l i, q, pullback.snd l i, inferInstance, inferInstance, K.isoPullback,
    K.isoPullback_hom_snd⟩

end HodgeAtoms
