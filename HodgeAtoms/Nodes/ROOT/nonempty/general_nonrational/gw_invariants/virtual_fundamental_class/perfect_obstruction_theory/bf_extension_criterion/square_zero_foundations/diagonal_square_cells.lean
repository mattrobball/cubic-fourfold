module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The 2-cells of the square between two diagonals

Let `m : Y₂ ⟶ Y₁` lie over `v : V₂ ⟶ V₁`. The induced morphism `n` of self-fibre products carries the
diagonal of `Y₂` to that of `Y₁`. The 2-cell of that square is determined by its composites with the two
projections. The argument is in an arbitrary bicategory.
-/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Assembly of an isomorphism between two maps into a 2-fibre product from
compatible projection isomorphisms, using the uniqueness half of the
universal property in an abstract bicategory. -/
theorem exists_iso_of_whiskerRight_isos {𝓑 : Type*} [Bicategory 𝓑]
    {K FP F H G : 𝓑}
    {fst : FP ⟶ F} {snd : FP ⟶ H} {f : F ⟶ G} {g : H ⟶ G}
    {comm : fst ≫ f ≅ snd ≫ g}
    {L L' : K ⟶ FP} {μA : L ≫ fst ≅ L' ≫ fst} {μB : L ≫ snd ≅ L' ≫ snd}
    (huniv : ∀ (L₁ L₂ : K ⟶ FP) (μ₁ : L₁ ≫ fst ⟶ L₂ ≫ fst)
      (μ₂ : L₁ ≫ snd ⟶ L₂ ≫ snd),
      μ₁ ▷ f ≫ (α_ L₂ fst f).hom ≫ L₂ ◁ comm.hom ≫ (α_ L₂ snd g).inv =
        (α_ L₁ fst f).hom ≫ L₁ ◁ comm.hom ≫ (α_ L₁ snd g).inv ≫ μ₂ ▷ g →
      ∃! ν : L₁ ⟶ L₂, ν ▷ fst = μ₁ ∧ ν ▷ snd = μ₂)
    (hμ : μA.hom ▷ f ≫ (α_ L' fst f).hom ≫ L' ◁ comm.hom ≫ (α_ L' snd g).inv =
      (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd g).inv ≫ μB.hom ▷ g) :
    ∃ ν : L ≅ L', ν.hom ▷ fst = μA.hom ∧ ν.hom ▷ snd = μB.hom := by
  have hμ' : μA.inv ▷ f ≫ (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd g).inv =
      (α_ L' fst f).hom ≫ L' ◁ comm.hom ≫ (α_ L' snd g).inv ≫ μB.inv ▷ g := by
    have e1 : (μA.inv ▷ f) ≫ (μA.hom ▷ f) = 𝟙 _ := by
      rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id]
      exact Bicategory.id_whiskerRight _ _
    have e2 : (μB.hom ▷ g) ≫ (μB.inv ▷ g) = 𝟙 _ := by
      rw [← Bicategory.comp_whiskerRight, Iso.hom_inv_id]
      exact Bicategory.id_whiskerRight _ _
    calc (μA.inv ▷ f) ≫ (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd g).inv =
        (μA.inv ▷ f) ≫ (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd g).inv ≫
          μB.hom ▷ g ≫ μB.inv ▷ g := by
          rw [e2, Category.comp_id]
      _ = (μA.inv ▷ f) ≫ ((α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd g).inv ≫
          μB.hom ▷ g) ≫ μB.inv ▷ g := by
          simp only [Category.assoc]
      _ = (μA.inv ▷ f) ≫ (μA.hom ▷ f ≫ (α_ L' fst f).hom ≫ L' ◁ comm.hom ≫
          (α_ L' snd g).inv) ≫ μB.inv ▷ g := by
          rw [← hμ]
      _ = (α_ L' fst f).hom ≫ L' ◁ comm.hom ≫ (α_ L' snd g).inv ≫ μB.inv ▷ g := by
          simp only [← Category.assoc, e1, Category.id_comp]
  obtain ⟨ν, hν, -⟩ := huniv L L' μA.hom μB.hom hμ
  obtain ⟨ν', hν', -⟩ := huniv L' L μA.inv μB.inv hμ'
  have hunivId := huniv L L (𝟙 _) (𝟙 _) (by simp only [Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id])
  have hunivId' := huniv L' L' (𝟙 _) (𝟙 _) (by simp only [Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id])
  have hid₁ : ν ≫ ν' = 𝟙 L := by
    have h1 : ν ≫ ν' = hunivId.choose := by
      apply hunivId.choose_spec.2
      constructor
      · simp only [Bicategory.comp_whiskerRight, hν.1, hν'.1]
        exact Iso.hom_inv_id μA
      · simp only [Bicategory.comp_whiskerRight, hν.2, hν'.2]
        exact Iso.hom_inv_id μB
    have h2 : 𝟙 L = hunivId.choose := by
      apply hunivId.choose_spec.2
      constructor <;> simp only [Bicategory.id_whiskerRight]
    exact h1.trans h2.symm
  have hid₂ : ν' ≫ ν = 𝟙 L' := by
    have h1 : ν' ≫ ν = hunivId'.choose := by
      apply hunivId'.choose_spec.2
      constructor
      · simp only [Bicategory.comp_whiskerRight, hν.1, hν'.1]
        exact Iso.inv_hom_id μA
      · simp only [Bicategory.comp_whiskerRight, hν.2, hν'.2]
        exact Iso.inv_hom_id μB
    have h2 : 𝟙 L' = hunivId'.choose := by
      apply hunivId'.choose_spec.2
      constructor <;> simp only [Bicategory.id_whiskerRight]
    exact h1.trans h2.symm
  exact ⟨⟨ν, ν', hid₁, hid₂⟩, hν.1, hν.2⟩

section Diagonal

variable {𝓑 : Type*} [Bicategory 𝓑] {Y₁ V₁ D₁ Y₂ V₂ D₂ : 𝓑} {q₁ : Y₁ ⟶ V₁} {q₂ : Y₂ ⟶ V₂}
  {m : Y₂ ⟶ Y₁} {v : V₂ ⟶ V₁} (e : m ≫ q₁ ≅ q₂ ≫ v)
  {f₁ s₁ : D₁ ⟶ Y₁} {k₁ : f₁ ≫ q₁ ≅ s₁ ≫ q₁} {f₂ s₂ : D₂ ⟶ Y₂} {k₂ : f₂ ≫ q₂ ≅ s₂ ≫ q₂}
  {δ₁ : Y₁ ⟶ D₁} {δ₂ : Y₂ ⟶ D₂} {w₁ : δ₁ ≫ f₁ ≅ 𝟙 Y₁} {w₁' : δ₁ ≫ s₁ ≅ 𝟙 Y₁}
  {w₂ : δ₂ ≫ f₂ ≅ 𝟙 Y₂} {w₂' : δ₂ ≫ s₂ ≅ 𝟙 Y₂}

variable (k₂) in
/-- The 2-cell of the composites of the two projections of `D₂` with `m`. -/
private def pairCell : (f₂ ≫ m) ≫ q₁ ≅ (s₂ ≫ m) ≫ q₁ :=
  α_ f₂ m q₁ ≪≫ Bicategory.whiskerLeftIso f₂ e ≪≫ (α_ f₂ q₂ v).symm ≪≫
    Bicategory.whiskerRightIso k₂ v ≪≫ α_ s₂ q₂ v ≪≫
      (Bicategory.whiskerLeftIso s₂ e).symm ≪≫ (α_ s₂ m q₁).symm

/-- The inverse form of the equation of a diagonal. -/
private theorem diagonal_equation_inv
    (E₂ : w₂.hom ▷ q₂ = (α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom ≫ (α_ δ₂ s₂ q₂).inv ≫ w₂'.hom ▷ q₂) :
    w₂.inv ▷ q₂ ≫ (α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom = w₂'.inv ▷ q₂ ≫ (α_ δ₂ s₂ q₂).hom := by
  have h₁ : w₂.inv ▷ q₂ ≫ w₂.hom ▷ q₂ = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight]
  have h₂ : w₂'.hom ▷ q₂ ≫ w₂'.inv ▷ q₂ = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight]
  calc w₂.inv ▷ q₂ ≫ (α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom
      = w₂.inv ▷ q₂ ≫ ((α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom ≫ (α_ δ₂ s₂ q₂).inv ≫ w₂'.hom ▷ q₂) ≫
          w₂'.inv ▷ q₂ ≫ (α_ δ₂ s₂ q₂).hom := by
        simp only [Category.assoc, reassoc_of% h₂, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by rw [← E₂, reassoc_of% h₁]

/-- Along the diagonal of `Y₂` the 2-cell of the pair of composites is trivial. -/
private theorem diagonal_pairCell
    (E₂ : w₂.hom ▷ q₂ = (α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom ≫ (α_ δ₂ s₂ q₂).inv ≫ w₂'.hom ▷ q₂) :
    w₂.inv ▷ m ▷ q₁ ⊗≫ δ₂ ◁ (pairCell e k₂).hom =
      w₂'.inv ▷ m ▷ q₁ ⊗≫ 𝟙 (δ₂ ≫ (s₂ ≫ m) ≫ q₁) := by
  have E := diagonal_equation_inv E₂
  calc w₂.inv ▷ m ▷ q₁ ⊗≫ δ₂ ◁ (pairCell e k₂).hom
      = 𝟙 _ ⊗≫ (w₂.inv ▷ (m ≫ q₁) ≫ (δ₂ ≫ f₂) ◁ e.hom) ⊗≫ δ₂ ◁ k₂.hom ▷ v ⊗≫
          δ₂ ◁ s₂ ◁ e.inv ⊗≫ 𝟙 _ := by
        simp only [pairCell, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Y₂ ◁ e.hom ≫ w₂.inv ▷ (q₂ ≫ v)) ⊗≫ δ₂ ◁ k₂.hom ▷ v ⊗≫
          δ₂ ◁ s₂ ◁ e.inv ⊗≫ 𝟙 _ := by rw [Bicategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ 𝟙 Y₂ ◁ e.hom ⊗≫ (w₂.inv ▷ q₂ ≫ (α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom) ▷ v ⊗≫
          δ₂ ◁ s₂ ◁ e.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 Y₂ ◁ e.hom ⊗≫ (w₂'.inv ▷ (q₂ ≫ v) ≫ (δ₂ ≫ s₂) ◁ e.inv) ⊗≫ 𝟙 _ := by
        rw [E]
        bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 Y₂ ◁ (e.hom ≫ e.inv) ⊗≫ w₂'.inv ▷ (m ≫ q₁) ⊗≫ 𝟙 _ := by
        rw [← Bicategory.whisker_exchange]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- The composite with a projection of the 2-cell between the two ways around the square of diagonals. -/
def diagonalSquareProjectionCell {n : D₂ ⟶ D₁} (m : Y₂ ⟶ Y₁) (w₁ : δ₁ ≫ f₁ ≅ 𝟙 Y₁) (w₂ : δ₂ ≫ f₂ ≅ 𝟙 Y₂)
    (c : n ≫ f₁ ≅ f₂ ≫ m) : (m ≫ δ₁) ≫ f₁ ≅ (δ₂ ≫ n) ≫ f₁ :=
  (α_ m δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso m w₁ ≪≫ ρ_ m ≪≫
    ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂.symm m ≪≫ α_ δ₂ f₂ m)) ≪≫
      (α_ δ₂ n f₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c).symm

/-- The two projection cells of the square of diagonals are compatible with the 2-cell of the
self-fibre product. -/
private theorem diagonalSquareProjectionCell_compat {n : D₂ ⟶ D₁} {c : n ≫ f₁ ≅ f₂ ≫ m} {c' : n ≫ s₁ ≅ s₂ ≫ m}
    (E₁ : w₁.hom ▷ q₁ = (α_ δ₁ f₁ q₁).hom ≫ δ₁ ◁ k₁.hom ≫ (α_ δ₁ s₁ q₁).inv ≫ w₁'.hom ▷ q₁)
    (E₂ : w₂.hom ▷ q₂ = (α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom ≫ (α_ δ₂ s₂ q₂).inv ≫ w₂'.hom ▷ q₂)
    (N : c.hom ▷ q₁ ≫ (pairCell e k₂).hom =
      (α_ n f₁ q₁).hom ≫ n ◁ k₁.hom ≫ (α_ n s₁ q₁).inv ≫ c'.hom ▷ q₁) :
    (diagonalSquareProjectionCell m w₁ w₂ c).hom ▷ q₁ ≫ (α_ (δ₂ ≫ n) f₁ q₁).hom ≫
        (δ₂ ≫ n) ◁ k₁.hom ≫ (α_ (δ₂ ≫ n) s₁ q₁).inv =
      (α_ (m ≫ δ₁) f₁ q₁).hom ≫ (m ≫ δ₁) ◁ k₁.hom ≫ (α_ (m ≫ δ₁) s₁ q₁).inv ≫
        (diagonalSquareProjectionCell m w₁' w₂' c').hom ▷ q₁ := by
  have hc : c.inv ▷ q₁ ≫ c.hom ▷ q₁ = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight]
  have hc' : c'.hom ▷ q₁ ≫ c'.inv ▷ q₁ = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight]
  have N' : c.inv ▷ q₁ ≫ (α_ n f₁ q₁).hom ≫ n ◁ k₁.hom =
      (pairCell e k₂).hom ≫ c'.inv ▷ q₁ ≫ (α_ n s₁ q₁).hom := by
    calc c.inv ▷ q₁ ≫ (α_ n f₁ q₁).hom ≫ n ◁ k₁.hom
        = c.inv ▷ q₁ ≫ ((α_ n f₁ q₁).hom ≫ n ◁ k₁.hom ≫ (α_ n s₁ q₁).inv ≫ c'.hom ▷ q₁) ≫
            c'.inv ▷ q₁ ≫ (α_ n s₁ q₁).hom := by
          simp only [Category.assoc, reassoc_of% hc', Iso.inv_hom_id, Category.comp_id]
      _ = _ := by rw [← N]; simp only [Category.assoc, reassoc_of% hc]
  have K := diagonal_pairCell (q₁ := q₁) (m := m) e E₂
  calc (diagonalSquareProjectionCell m w₁ w₂ c).hom ▷ q₁ ≫ (α_ (δ₂ ≫ n) f₁ q₁).hom ≫
        (δ₂ ≫ n) ◁ k₁.hom ≫ (α_ (δ₂ ≫ n) s₁ q₁).inv
      = 𝟙 _ ⊗≫ m ◁ w₁.hom ▷ q₁ ⊗≫ w₂.inv ▷ m ▷ q₁ ⊗≫
          δ₂ ◁ (c.inv ▷ q₁ ≫ (α_ n f₁ q₁).hom ≫ n ◁ k₁.hom) ⊗≫ 𝟙 _ := by
        simp only [diagonalSquareProjectionCell, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
          Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ m ◁ w₁.hom ▷ q₁ ⊗≫ (w₂.inv ▷ m ▷ q₁ ⊗≫ δ₂ ◁ (pairCell e k₂).hom) ⊗≫
          δ₂ ◁ c'.inv ▷ q₁ ⊗≫ 𝟙 _ := by
        rw [N']
        bicategory
    _ = 𝟙 _ ⊗≫ m ◁ ((α_ δ₁ f₁ q₁).hom ≫ δ₁ ◁ k₁.hom ≫ (α_ δ₁ s₁ q₁).inv ≫ w₁'.hom ▷ q₁) ⊗≫
          (w₂'.inv ▷ m ▷ q₁ ⊗≫ 𝟙 (δ₂ ≫ (s₂ ≫ m) ≫ q₁)) ⊗≫ δ₂ ◁ c'.inv ▷ q₁ ⊗≫ 𝟙 _ := by
        rw [K, ← E₁]
    _ = _ := by
        simp only [diagonalSquareProjectionCell, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
          Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom]
        bicategory

/-- **The square of diagonals.** Suppose `D₁` with its projections has the universal property of the
self-fibre product of `q₁`. A morphism `m` over `v` induces a morphism `n` of self-fibre products, with
2-cells `c`, `c'` for the projections, and a 2-cell from `m ≫ δ₁` to `δ₂ ≫ n` whose composites with the
projections are the pastings of the 2-cells of the diagonals with `c` and `c'`. -/
theorem exists_diagonalSquare
    (huniv₁ : ∀ (A B : D₂ ⟶ Y₁) (θ : A ≫ q₁ ≅ B ≫ q₁),
      ∃ (L : D₂ ⟶ D₁) (eA : L ≫ f₁ ≅ A) (eB : L ≫ s₁ ≅ B),
        eA.hom ▷ q₁ ≫ θ.hom = (α_ L f₁ q₁).hom ≫ L ◁ k₁.hom ≫ (α_ L s₁ q₁).inv ≫ eB.hom ▷ q₁)
    (huniv₂ : ∀ (L L' : Y₂ ⟶ D₁) (μA : L ≫ f₁ ⟶ L' ≫ f₁) (μB : L ≫ s₁ ⟶ L' ≫ s₁),
      μA ▷ q₁ ≫ (α_ L' f₁ q₁).hom ≫ L' ◁ k₁.hom ≫ (α_ L' s₁ q₁).inv =
        (α_ L f₁ q₁).hom ≫ L ◁ k₁.hom ≫ (α_ L s₁ q₁).inv ≫ μB ▷ q₁ →
      ∃! ν : L ⟶ L', ν ▷ f₁ = μA ∧ ν ▷ s₁ = μB)
    (E₁ : w₁.hom ▷ q₁ = (α_ δ₁ f₁ q₁).hom ≫ δ₁ ◁ k₁.hom ≫ (α_ δ₁ s₁ q₁).inv ≫ w₁'.hom ▷ q₁)
    (E₂ : w₂.hom ▷ q₂ = (α_ δ₂ f₂ q₂).hom ≫ δ₂ ◁ k₂.hom ≫ (α_ δ₂ s₂ q₂).inv ≫ w₂'.hom ▷ q₂) :
    ∃ (n : D₂ ⟶ D₁) (c : n ≫ f₁ ≅ f₂ ≫ m) (c' : n ≫ s₁ ≅ s₂ ≫ m) (θ : m ≫ δ₁ ≅ δ₂ ≫ n),
      (c.hom ▷ q₁ ≫ (α_ f₂ m q₁ ≪≫ Bicategory.whiskerLeftIso f₂ e ≪≫ (α_ f₂ q₂ v).symm ≪≫
          Bicategory.whiskerRightIso k₂ v ≪≫ α_ s₂ q₂ v ≪≫
            (Bicategory.whiskerLeftIso s₂ e).symm ≪≫ (α_ s₂ m q₁).symm).hom =
        (α_ n f₁ q₁).hom ≫ n ◁ k₁.hom ≫ (α_ n s₁ q₁).inv ≫ c'.hom ▷ q₁) ∧
      α_ m δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso m w₁ ≪≫ ρ_ m ≪≫
          ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂.symm m ≪≫ α_ δ₂ f₂ m) =
        Bicategory.whiskerRightIso θ f₁ ≪≫ α_ δ₂ n f₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c ∧
      α_ m δ₁ s₁ ≪≫ Bicategory.whiskerLeftIso m w₁' ≪≫ ρ_ m ≪≫
          ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂'.symm m ≪≫ α_ δ₂ s₂ m) =
        Bicategory.whiskerRightIso θ s₁ ≪≫ α_ δ₂ n s₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c' := by
  obtain ⟨n, c, c', N⟩ := huniv₁ (f₂ ≫ m) (s₂ ≫ m) (pairCell e k₂)
  obtain ⟨θ, hθ, hθ'⟩ := exists_iso_of_whiskerRight_isos (comm := k₁)
    (μA := diagonalSquareProjectionCell m w₁ w₂ c) (μB := diagonalSquareProjectionCell m w₁' w₂' c')
    huniv₂ (diagonalSquareProjectionCell_compat e E₁ E₂ N)
  have fin : ∀ {a b d : Y₂ ⟶ Y₁} (P : a ≅ d) (Q : b ≅ d) (T : a ≅ b), T.hom = (P ≪≫ Q.symm).hom →
      P = T ≪≫ Q := by
    intro a b d P Q T h
    ext
    simp [h]
  exact ⟨n, c, c', θ, N, fin _ _ (Bicategory.whiskerRightIso θ f₁) hθ,
    fin _ _ (Bicategory.whiskerRightIso θ s₁) hθ'⟩

end Diagonal

end HodgeAtoms.Stack
