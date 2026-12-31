module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleObject

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Finitely many morphisms from the limit point to a quasi-compact, quasi-separated scheme of
finite presentation over one stage descend, after base change, to sections over one common later
stage. -/
@[blueprint "sections_descend_common_stage"]
theorem sections_descend_common_stage
    {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {D : Iᵒᵖ ⥤ Scheme.{u}}
    [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i : Iᵒᵖ, CompactSpace (D.obj i)] [∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c)
    (i : I) {Y : Scheme.{u}} (p : Y ⟶ D.obj (op i))
    [CompactSpace Y] [QuasiSeparatedSpace Y] [LocallyOfFinitePresentation p]
    (n : ℕ) (y : Fin n → (c.pt ⟶ Y))
    (hy : ∀ k, y k ≫ p = c.π.app (op i)) :
    ∃ (j : I) (_hij : i ≤ j) (σ : op j ⟶ op i),
      ∃ x₀ : Fin n → (D.obj (op j) ⟶ pullback p (D.map σ)),
        (∀ k, x₀ k ≫ pullback.snd p (D.map σ) = 𝟙 _) ∧
        (∀ k, c.π.app (op j) ≫ x₀ k ≫ pullback.fst p (D.map σ) = y k) := by
  -- Apply Stacks 01ZC at each section, with the identity pullback square at stage `i`.
  have key := fun k => Stacks.AlgebraicGeometry.exists_hom_of_isPullback_of_isLimit D c hc
    (IsPullback.of_id_snd (f := c.π.app (op i))) p (y k) (by simpa using hy k)
  choose jk e g hg1 hg2 using key
  -- Name the lift occurring in the first conclusion of 01ZC, with its two projections.
  have hL : ∀ k, ∃ L0 : c.pt ⟶ pullback (𝟙 (D.obj (op i))) (D.map (e k)),
      L0 ≫ g k = y k ∧
      L0 ≫ pullback.fst (𝟙 (D.obj (op i))) (D.map (e k)) = c.π.app (op i) ∧
      L0 ≫ pullback.snd (𝟙 (D.obj (op i))) (D.map (e k)) = c.π.app (jk k) := by
    intro k
    refine ⟨pullback.lift (c.π.app (op i)) (𝟙 c.pt ≫ c.π.app (jk k)) ?_, hg1 k, ?_, ?_⟩
    · rw [Category.comp_id, Category.id_comp, c.w (e k)]
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  choose L0 hL0g hL0fst hL0snd using hL
  -- A common upper bound for `i` and all `jk k`.
  obtain ⟨j₁, hj₁⟩ := Finite.exists_le (fun k => (jk k).unop)
  obtain ⟨j, hjj₁, hij⟩ := exists_ge_ge j₁ i
  have hjk : ∀ k, (jk k).unop ≤ j := fun k => le_trans (hj₁ k) hjj₁
  let σ : op j ⟶ op i := (homOfLE hij).op
  -- For each `k`, precompose with the transition from the common stage `j`.
  have hmid : ∀ k, ∃ m : D.obj (op j) ⟶ Y,
      m ≫ p = D.map σ ∧ c.π.app (op j) ≫ m = y k := by
    intro k
    let a : op j ⟶ jk k := (homOfLE (hjk k)).op
    have hσeq : D.map σ = D.map a ≫ D.map (e k) := by
      have h : σ = a ≫ e k := Subsingleton.elim _ _
      rw [h, D.map_comp]
    refine ⟨pullback.lift (D.map σ) (D.map a) ?_ ≫ g k, ?_, ?_⟩
    · rw [hσeq, Category.comp_id]
    · simp only [Category.assoc, hg2 k, pullback.lift_fst, Category.comp_id]
    · have hLeq : c.π.app (op j) ≫
          pullback.lift (D.map σ) (D.map a) (by rw [hσeq, Category.comp_id] :
            D.map σ ≫ 𝟙 (D.obj (op i)) = D.map a ≫ D.map (e k)) = L0 k := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, c.w σ, hL0fst k]
        · rw [Category.assoc, pullback.lift_snd, c.w a, hL0snd k]
      rw [← Category.assoc, hLeq, hL0g k]
  choose m hm1 hm2 using hmid
  refine ⟨j, hij, σ,
    fun k => pullback.lift (m k) (𝟙 (D.obj (op j))) ((hm1 k).trans (Category.id_comp _).symm),
    fun k => pullback.lift_snd _ _ _, fun k => ?_⟩
  simp [hm2 k]

end HodgeAtoms.Stack
