module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The pair of two lifts along a map of thickenings

The pair of two lifts is a morphism to a self-fibre product. Its pullback along a map of thickenings is
the pair of the pulled back lifts. The 2-cell is given by its composites with the two projections, and
it is compatible with the restrictions to the closed subschemes. The argument is in an arbitrary
bicategory.
-/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

variable {𝓑 : Type*} [Bicategory 𝓑] {T T' U U' Y₁ D₁ Y₂ D₂ : 𝓑}
  {sa : U ⟶ T} {sb : U' ⟶ T'} {si : T ⟶ T'} {sj : U ⟶ U'} {ew : sa ≫ si ≅ sj ≫ sb}
  {δ₁ : Y₁ ⟶ D₁} {δ₂ : Y₂ ⟶ D₂} {t₁ : T ⟶ Y₁} {t₂ : U ⟶ Y₂} {m : Y₂ ⟶ Y₁} {n : D₂ ⟶ D₁}
  {Θ : t₂ ≫ m ≅ sa ≫ t₁} {ε : m ≫ δ₁ ≅ δ₂ ≫ n}
  {k₁ : T' ⟶ D₁} {k₂ : U' ⟶ D₂} {σ₁ : t₁ ≫ δ₁ ≅ si ≫ k₁} {σ₂ : t₂ ≫ δ₂ ≅ sj ≫ k₂}

/-- The composite with one projection of the 2-cell between the pair of the pulled back lifts and the
pulled back pair. -/
def liftPairProjectionCell {f₁ : D₁ ⟶ Y₁} {f₂ : D₂ ⟶ Y₂} (c : n ≫ f₁ ≅ f₂ ≫ m)
    {M₁ : T' ⟶ Y₁} {M₂ : U' ⟶ Y₂} (e₁ : k₁ ≫ f₁ ≅ M₁) (e₂ : k₂ ≫ f₂ ≅ M₂) (β : M₂ ≫ m ≅ sb ≫ M₁) :
    (k₂ ≫ n) ≫ f₁ ≅ (sb ≫ k₁) ≫ f₁ :=
  α_ k₂ n f₁ ≪≫ Bicategory.whiskerLeftIso k₂ c ≪≫ (α_ k₂ f₂ m).symm ≪≫
    Bicategory.whiskerRightIso e₂ m ≪≫ β ≪≫ (Bicategory.whiskerLeftIso sb e₁).symm ≪≫ (α_ sb k₁ f₁).symm

/-- The equation of a lift, solved for the 2-cell of the pair. -/
private theorem liftCell_solve {U U' Y D : 𝓑} {t : U ⟶ Y} {δ : Y ⟶ D} {f : D ⟶ Y} {s : U ⟶ U'} {k : U' ⟶ D}
    {σ : t ≫ δ ≅ s ≫ k} {w : δ ≫ f ≅ 𝟙 Y} {M : U' ⟶ Y} {ρ : t ≅ s ≫ M} {e : k ≫ f ≅ M}
    (H : α_ t δ f ≪≫ Bicategory.whiskerLeftIso t w ≪≫ ρ_ t ≪≫ ρ =
      Bicategory.whiskerRightIso σ f ≪≫ α_ s k f ≪≫ Bicategory.whiskerLeftIso s e) :
    σ.hom ▷ f = ((α_ t δ f).hom ≫ t ◁ w.hom ≫ (ρ_ t).hom ≫ ρ.hom) ≫ s ◁ e.inv ≫ (α_ s k f).inv := by
  have h := congrArg Iso.hom H
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom] at h
  have he : s ◁ e.hom ≫ s ◁ e.inv = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  rw [h]
  simp only [Category.assoc, reassoc_of% he, Iso.hom_inv_id, Category.comp_id]

/-- The two sides of the compatibility of `exists_liftPairCell` agree after composition with a
projection. -/
private theorem liftPairProjectionCell_compat {f₁ : D₁ ⟶ Y₁} {f₂ : D₂ ⟶ Y₂} {c : n ≫ f₁ ≅ f₂ ≫ m}
    {w₁ : δ₁ ≫ f₁ ≅ 𝟙 Y₁} {w₂ : δ₂ ≫ f₂ ≅ 𝟙 Y₂}
    (H : α_ m δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso m w₁ ≪≫ ρ_ m ≪≫
          ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂.symm m ≪≫ α_ δ₂ f₂ m) =
        Bicategory.whiskerRightIso ε f₁ ≪≫ α_ δ₂ n f₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c)
    {M₁ : T' ⟶ Y₁} {ρ₁ : t₁ ≅ si ≫ M₁} {e₁ : k₁ ≫ f₁ ≅ M₁}
    (H₁ : α_ t₁ δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso t₁ w₁ ≪≫ ρ_ t₁ ≪≫ ρ₁ =
      Bicategory.whiskerRightIso σ₁ f₁ ≪≫ α_ si k₁ f₁ ≪≫ Bicategory.whiskerLeftIso si e₁)
    {M₂ : U' ⟶ Y₂} {ρ₂ : t₂ ≅ sj ≫ M₂} {e₂ : k₂ ≫ f₂ ≅ M₂}
    (H₂ : α_ t₂ δ₂ f₂ ≪≫ Bicategory.whiskerLeftIso t₂ w₂ ≪≫ ρ_ t₂ ≪≫ ρ₂ =
      Bicategory.whiskerRightIso σ₂ f₂ ≪≫ α_ sj k₂ f₂ ≪≫ Bicategory.whiskerLeftIso sj e₂)
    {β : M₂ ≫ m ≅ sb ≫ M₁}
    (E : Θ ≪≫ (Bicategory.whiskerLeftIso sa ρ₁ ≪≫ (α_ sa si M₁).symm ≪≫
          Bicategory.whiskerRightIso ew M₁ ≪≫ α_ sj sb M₁) =
      (Bicategory.whiskerRightIso ρ₂ m ≪≫ α_ sj M₂ m) ≪≫ Bicategory.whiskerLeftIso sj β) :
    Θ.hom ▷ δ₁ ▷ f₁ ⊗≫ sa ◁ σ₁.hom ▷ f₁ ⊗≫ ew.hom ▷ k₁ ▷ f₁ =
      𝟙 _ ⊗≫ t₂ ◁ ε.hom ▷ f₁ ⊗≫ σ₂.hom ▷ n ▷ f₁ ⊗≫ sj ◁ (liftPairProjectionCell c e₁ e₂ β).hom ⊗≫ 𝟙 _ := by
  have hE := congrArg Iso.hom E
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom] at hE
  have hσ₁ := liftCell_solve H₁
  have hσ₂ := liftCell_solve H₂
  have h := congrArg Iso.hom H
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom] at h
  have hc : δ₂ ◁ c.hom ≫ δ₂ ◁ c.inv = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  have hε : ε.hom ▷ f₁ = ((α_ m δ₁ f₁).hom ≫ m ◁ w₁.hom ≫ (ρ_ m).hom ≫ (λ_ m).inv ≫
      w₂.inv ▷ m ≫ (α_ δ₂ f₂ m).hom) ≫ δ₂ ◁ c.inv ≫ (α_ δ₂ n f₁).inv := by
    rw [h]
    simp only [Category.assoc, reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
  calc Θ.hom ▷ δ₁ ▷ f₁ ⊗≫ sa ◁ σ₁.hom ▷ f₁ ⊗≫ ew.hom ▷ k₁ ▷ f₁
      = 𝟙 _ ⊗≫ (Θ.hom ▷ (δ₁ ≫ f₁) ≫ (sa ≫ t₁) ◁ w₁.hom) ⊗≫ sa ◁ ρ₁.hom ⊗≫
          ((sa ≫ si) ◁ e₁.inv ≫ ew.hom ▷ (k₁ ≫ f₁)) ⊗≫ 𝟙 _ := by
        rw [hσ₁]
        bicategory
    _ = 𝟙 _ ⊗≫ ((t₂ ≫ m) ◁ w₁.hom ≫ Θ.hom ▷ 𝟙 Y₁) ⊗≫ sa ◁ ρ₁.hom ⊗≫
          (ew.hom ▷ M₁ ≫ (sj ≫ sb) ◁ e₁.inv) ⊗≫ 𝟙 _ := by
        rw [← Bicategory.whisker_exchange, ← Bicategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (t₂ ≫ m) ◁ w₁.hom ⊗≫ (Θ.hom ≫ sa ◁ ρ₁.hom ≫ (α_ sa si M₁).inv ≫
          ew.hom ▷ M₁ ≫ (α_ sj sb M₁).hom) ⊗≫ (sj ≫ sb) ◁ e₁.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (t₂ ≫ m) ◁ w₁.hom ⊗≫ (ρ₂.hom ▷ m ⊗≫ sj ◁ β.hom) ⊗≫ (sj ≫ sb) ◁ e₁.inv ⊗≫ 𝟙 _ := by
        rw [hE]
        bicategory
    _ = 𝟙 _ ⊗≫ (t₂ ≫ m) ◁ w₁.hom ⊗≫ t₂ ◁ (w₂.inv ≫ w₂.hom) ▷ m ⊗≫ ρ₂.hom ▷ m ⊗≫
          sj ◁ (e₂.inv ≫ e₂.hom) ▷ m ⊗≫ sj ◁ β.hom ⊗≫ (sj ≫ sb) ◁ e₁.inv ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (t₂ ≫ m) ◁ w₁.hom ⊗≫ t₂ ◁ w₂.inv ▷ m ⊗≫
          (((α_ t₂ δ₂ f₂).hom ≫ t₂ ◁ w₂.hom ≫ (ρ_ t₂).hom ≫ ρ₂.hom) ≫ sj ◁ e₂.inv ≫
            (α_ sj k₂ f₂).inv) ▷ m ⊗≫
          sj ◁ e₂.hom ▷ m ⊗≫ sj ◁ β.hom ⊗≫ (sj ≫ sb) ◁ e₁.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (t₂ ≫ m) ◁ w₁.hom ⊗≫ t₂ ◁ w₂.inv ▷ m ⊗≫ (t₂ ≫ δ₂) ◁ (c.inv ≫ c.hom) ⊗≫ σ₂.hom ▷ f₂ ▷ m ⊗≫
          sj ◁ e₂.hom ▷ m ⊗≫ sj ◁ β.hom ⊗≫ (sj ≫ sb) ◁ e₁.inv ⊗≫ 𝟙 _ := by
        rw [← hσ₂, Iso.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (t₂ ≫ m) ◁ w₁.hom ⊗≫ t₂ ◁ w₂.inv ▷ m ⊗≫ (t₂ ≫ δ₂) ◁ c.inv ⊗≫
          ((t₂ ≫ δ₂) ◁ c.hom ≫ σ₂.hom ▷ (f₂ ≫ m)) ⊗≫
          sj ◁ e₂.hom ▷ m ⊗≫ sj ◁ β.hom ⊗≫ (sj ≫ sb) ◁ e₁.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ t₂ ◁ (((α_ m δ₁ f₁).hom ≫ m ◁ w₁.hom ≫ (ρ_ m).hom ≫ (λ_ m).inv ≫
            w₂.inv ▷ m ≫ (α_ δ₂ f₂ m).hom) ≫ δ₂ ◁ c.inv ≫ (α_ δ₂ n f₁).inv) ⊗≫
          (σ₂.hom ▷ (n ≫ f₁) ≫ (sj ≫ k₂) ◁ c.hom) ⊗≫
          sj ◁ e₂.hom ▷ m ⊗≫ sj ◁ β.hom ⊗≫ (sj ≫ sb) ◁ e₁.inv ⊗≫ 𝟙 _ := by
        rw [Bicategory.whisker_exchange]
        bicategory
    _ = _ := by
        rw [← hε]
        simp only [liftPairProjectionCell, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom]
        bicategory

/-- **The pair of two lifts along a map of thickenings.** Suppose `D₁`, with projections `f₁`, `g₁`, has the
universal property of a self-fibre product over a base with only trivial 2-cells. If the two pulled back
lifts agree with the lifts of the pulled back problem, then so do the pairs, compatibly with the
restrictions to the closed subschemes. -/
theorem exists_liftPairCell {f₁ g₁ : D₁ ⟶ Y₁} {f₂ g₂ : D₂ ⟶ Y₂} {q : Y₁ ⟶ T'} {κ : f₁ ≫ q ≅ g₁ ≫ q}
    (huniv : ∀ (K : 𝓑) (L L' : K ⟶ D₁) (μA : L ≫ f₁ ⟶ L' ≫ f₁) (μB : L ≫ g₁ ⟶ L' ≫ g₁),
      μA ▷ q ≫ (α_ L' f₁ q).hom ≫ L' ◁ κ.hom ≫ (α_ L' g₁ q).inv =
        (α_ L f₁ q).hom ≫ L ◁ κ.hom ≫ (α_ L g₁ q).inv ≫ μB ▷ q →
      ∃! ν : L ⟶ L', ν ▷ f₁ = μA ∧ ν ▷ g₁ = μB)
    (hT : ∀ (K : 𝓑) (x y : K ⟶ T') (μ ν : x ⟶ y), μ = ν)
    {c : n ≫ f₁ ≅ f₂ ≫ m} {c' : n ≫ g₁ ≅ g₂ ≫ m}
    {w₁ : δ₁ ≫ f₁ ≅ 𝟙 Y₁} {w₂ : δ₂ ≫ f₂ ≅ 𝟙 Y₂} {w₁' : δ₁ ≫ g₁ ≅ 𝟙 Y₁} {w₂' : δ₂ ≫ g₂ ≅ 𝟙 Y₂}
    (H : α_ m δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso m w₁ ≪≫ ρ_ m ≪≫
          ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂.symm m ≪≫ α_ δ₂ f₂ m) =
        Bicategory.whiskerRightIso ε f₁ ≪≫ α_ δ₂ n f₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c)
    (H' : α_ m δ₁ g₁ ≪≫ Bicategory.whiskerLeftIso m w₁' ≪≫ ρ_ m ≪≫
          ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂'.symm m ≪≫ α_ δ₂ g₂ m) =
        Bicategory.whiskerRightIso ε g₁ ≪≫ α_ δ₂ n g₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c')
    {M₁ : T' ⟶ Y₁} {ρ₁ : t₁ ≅ si ≫ M₁} {e₁ : k₁ ≫ f₁ ≅ M₁}
    (H₁ : α_ t₁ δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso t₁ w₁ ≪≫ ρ_ t₁ ≪≫ ρ₁ =
      Bicategory.whiskerRightIso σ₁ f₁ ≪≫ α_ si k₁ f₁ ≪≫ Bicategory.whiskerLeftIso si e₁)
    {M₂ : U' ⟶ Y₂} {ρ₂ : t₂ ≅ sj ≫ M₂} {e₂ : k₂ ≫ f₂ ≅ M₂}
    (H₂ : α_ t₂ δ₂ f₂ ≪≫ Bicategory.whiskerLeftIso t₂ w₂ ≪≫ ρ_ t₂ ≪≫ ρ₂ =
      Bicategory.whiskerRightIso σ₂ f₂ ≪≫ α_ sj k₂ f₂ ≪≫ Bicategory.whiskerLeftIso sj e₂)
    {β : M₂ ≫ m ≅ sb ≫ M₁}
    (E : Θ ≪≫ (Bicategory.whiskerLeftIso sa ρ₁ ≪≫ (α_ sa si M₁).symm ≪≫
          Bicategory.whiskerRightIso ew M₁ ≪≫ α_ sj sb M₁) =
      (Bicategory.whiskerRightIso ρ₂ m ≪≫ α_ sj M₂ m) ≪≫ Bicategory.whiskerLeftIso sj β)
    {M₁' : T' ⟶ Y₁} {ρ₁' : t₁ ≅ si ≫ M₁'} {e₁' : k₁ ≫ g₁ ≅ M₁'}
    (H₁' : α_ t₁ δ₁ g₁ ≪≫ Bicategory.whiskerLeftIso t₁ w₁' ≪≫ ρ_ t₁ ≪≫ ρ₁' =
      Bicategory.whiskerRightIso σ₁ g₁ ≪≫ α_ si k₁ g₁ ≪≫ Bicategory.whiskerLeftIso si e₁')
    {M₂' : U' ⟶ Y₂} {ρ₂' : t₂ ≅ sj ≫ M₂'} {e₂' : k₂ ≫ g₂ ≅ M₂'}
    (H₂' : α_ t₂ δ₂ g₂ ≪≫ Bicategory.whiskerLeftIso t₂ w₂' ≪≫ ρ_ t₂ ≪≫ ρ₂' =
      Bicategory.whiskerRightIso σ₂ g₂ ≪≫ α_ sj k₂ g₂ ≪≫ Bicategory.whiskerLeftIso sj e₂')
    {β' : M₂' ≫ m ≅ sb ≫ M₁'}
    (E' : Θ ≪≫ (Bicategory.whiskerLeftIso sa ρ₁' ≪≫ (α_ sa si M₁').symm ≪≫
          Bicategory.whiskerRightIso ew M₁' ≪≫ α_ sj sb M₁') =
      (Bicategory.whiskerRightIso ρ₂' m ≪≫ α_ sj M₂' m) ≪≫ Bicategory.whiskerLeftIso sj β') :
    ∃ b : k₂ ≫ n ≅ sb ≫ k₁,
      Bicategory.whiskerRightIso Θ δ₁ ≪≫ (α_ sa t₁ δ₁ ≪≫ Bicategory.whiskerLeftIso sa σ₁ ≪≫
          (α_ sa si k₁).symm ≪≫ Bicategory.whiskerRightIso ew k₁ ≪≫ α_ sj sb k₁) =
        (α_ t₂ m δ₁ ≪≫ Bicategory.whiskerLeftIso t₂ ε ≪≫ (α_ t₂ δ₂ n).symm ≪≫
          Bicategory.whiskerRightIso σ₂ n ≪≫ α_ sj k₂ n) ≪≫ Bicategory.whiskerLeftIso sj b := by
  obtain ⟨b, hb, hb'⟩ := exists_iso_of_whiskerRight_isos (comm := κ) (f := q) (g := q)
    (μA := liftPairProjectionCell c e₁ e₂ β) (μB := liftPairProjectionCell c' e₁' e₂' β')
    (huniv U') (hT _ _ _ _ _)
  refine ⟨b, Iso.ext ?_⟩
  have p₁ := liftPairProjectionCell_compat (σ₁ := σ₁) (σ₂ := σ₂) H H₁ H₂ E
  have p₂ := liftPairProjectionCell_compat (σ₁ := σ₁) (σ₂ := σ₂) H' H₁' H₂' E'
  rw [← hb] at p₁
  rw [← hb'] at p₂
  obtain ⟨ν, -, hν⟩ := huniv _ _ _ (((α_ t₂ m δ₁ ≪≫ Bicategory.whiskerLeftIso t₂ ε ≪≫
      (α_ t₂ δ₂ n).symm ≪≫ Bicategory.whiskerRightIso σ₂ n ≪≫ α_ sj k₂ n) ≪≫
        Bicategory.whiskerLeftIso sj b).hom ▷ f₁)
    (((α_ t₂ m δ₁ ≪≫ Bicategory.whiskerLeftIso t₂ ε ≪≫
      (α_ t₂ δ₂ n).symm ≪≫ Bicategory.whiskerRightIso σ₂ n ≪≫ α_ sj k₂ n) ≪≫
        Bicategory.whiskerLeftIso sj b).hom ▷ g₁) (hT _ _ _ _ _)
  refine (hν _ ⟨?_, ?_⟩).trans (hν _ ⟨rfl, rfl⟩).symm
  · calc _ = Θ.hom ▷ δ₁ ▷ f₁ ⊗≫ sa ◁ σ₁.hom ▷ f₁ ⊗≫ ew.hom ▷ k₁ ▷ f₁ ⊗≫ 𝟙 _ := by
          simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          bicategory
      _ = (Θ.hom ▷ δ₁ ▷ f₁ ⊗≫ sa ◁ σ₁.hom ▷ f₁ ⊗≫ ew.hom ▷ k₁ ▷ f₁) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
          rw [p₁]
          simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          bicategory
  · calc _ = Θ.hom ▷ δ₁ ▷ g₁ ⊗≫ sa ◁ σ₁.hom ▷ g₁ ⊗≫ ew.hom ▷ k₁ ▷ g₁ ⊗≫ 𝟙 _ := by
          simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          bicategory
      _ = (Θ.hom ▷ δ₁ ▷ g₁ ⊗≫ sa ◁ σ₁.hom ▷ g₁ ⊗≫ ew.hom ▷ k₁ ▷ g₁) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
          rw [p₂]
          simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom]
          bicategory

/-- `exists_liftPairCell`, with the data of each lift given by an existence statement. -/
theorem exists_liftPairCell_of_lifts {f₁ g₁ : D₁ ⟶ Y₁} {f₂ g₂ : D₂ ⟶ Y₂} {q : Y₁ ⟶ T'} {κ : f₁ ≫ q ≅ g₁ ≫ q}
    (huniv : ∀ (K : 𝓑) (L L' : K ⟶ D₁) (μA : L ≫ f₁ ⟶ L' ≫ f₁) (μB : L ≫ g₁ ⟶ L' ≫ g₁),
      μA ▷ q ≫ (α_ L' f₁ q).hom ≫ L' ◁ κ.hom ≫ (α_ L' g₁ q).inv =
        (α_ L f₁ q).hom ≫ L ◁ κ.hom ≫ (α_ L g₁ q).inv ≫ μB ▷ q →
      ∃! ν : L ⟶ L', ν ▷ f₁ = μA ∧ ν ▷ g₁ = μB)
    (hT : ∀ (K : 𝓑) (x y : K ⟶ T') (μ ν : x ⟶ y), μ = ν)
    {c : n ≫ f₁ ≅ f₂ ≫ m} {c' : n ≫ g₁ ≅ g₂ ≫ m}
    {w₁ : δ₁ ≫ f₁ ≅ 𝟙 Y₁} {w₂ : δ₂ ≫ f₂ ≅ 𝟙 Y₂} {w₁' : δ₁ ≫ g₁ ≅ 𝟙 Y₁} {w₂' : δ₂ ≫ g₂ ≅ 𝟙 Y₂}
    (H : α_ m δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso m w₁ ≪≫ ρ_ m ≪≫
          ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂.symm m ≪≫ α_ δ₂ f₂ m) =
        Bicategory.whiskerRightIso ε f₁ ≪≫ α_ δ₂ n f₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c)
    (H' : α_ m δ₁ g₁ ≪≫ Bicategory.whiskerLeftIso m w₁' ≪≫ ρ_ m ≪≫
          ((λ_ m).symm ≪≫ Bicategory.whiskerRightIso w₂'.symm m ≪≫ α_ δ₂ g₂ m) =
        Bicategory.whiskerRightIso ε g₁ ≪≫ α_ δ₂ n g₁ ≪≫ Bicategory.whiskerLeftIso δ₂ c')
    (Ex : ∃ (M₁ : T' ⟶ Y₁) (ρ₁ : t₁ ≅ si ≫ M₁) (e₁ : k₁ ≫ f₁ ≅ M₁) (M₂ : U' ⟶ Y₂) (ρ₂ : t₂ ≅ sj ≫ M₂)
        (e₂ : k₂ ≫ f₂ ≅ M₂) (β : M₂ ≫ m ≅ sb ≫ M₁),
      Θ ≪≫ (Bicategory.whiskerLeftIso sa ρ₁ ≪≫ (α_ sa si M₁).symm ≪≫
            Bicategory.whiskerRightIso ew M₁ ≪≫ α_ sj sb M₁) =
          (Bicategory.whiskerRightIso ρ₂ m ≪≫ α_ sj M₂ m) ≪≫ Bicategory.whiskerLeftIso sj β ∧
        α_ t₁ δ₁ f₁ ≪≫ Bicategory.whiskerLeftIso t₁ w₁ ≪≫ ρ_ t₁ ≪≫ ρ₁ =
          Bicategory.whiskerRightIso σ₁ f₁ ≪≫ α_ si k₁ f₁ ≪≫ Bicategory.whiskerLeftIso si e₁ ∧
        α_ t₂ δ₂ f₂ ≪≫ Bicategory.whiskerLeftIso t₂ w₂ ≪≫ ρ_ t₂ ≪≫ ρ₂ =
          Bicategory.whiskerRightIso σ₂ f₂ ≪≫ α_ sj k₂ f₂ ≪≫ Bicategory.whiskerLeftIso sj e₂)
    (Ey : ∃ (M₁ : T' ⟶ Y₁) (ρ₁ : t₁ ≅ si ≫ M₁) (e₁ : k₁ ≫ g₁ ≅ M₁) (M₂ : U' ⟶ Y₂) (ρ₂ : t₂ ≅ sj ≫ M₂)
        (e₂ : k₂ ≫ g₂ ≅ M₂) (β : M₂ ≫ m ≅ sb ≫ M₁),
      Θ ≪≫ (Bicategory.whiskerLeftIso sa ρ₁ ≪≫ (α_ sa si M₁).symm ≪≫
            Bicategory.whiskerRightIso ew M₁ ≪≫ α_ sj sb M₁) =
          (Bicategory.whiskerRightIso ρ₂ m ≪≫ α_ sj M₂ m) ≪≫ Bicategory.whiskerLeftIso sj β ∧
        α_ t₁ δ₁ g₁ ≪≫ Bicategory.whiskerLeftIso t₁ w₁' ≪≫ ρ_ t₁ ≪≫ ρ₁ =
          Bicategory.whiskerRightIso σ₁ g₁ ≪≫ α_ si k₁ g₁ ≪≫ Bicategory.whiskerLeftIso si e₁ ∧
        α_ t₂ δ₂ g₂ ≪≫ Bicategory.whiskerLeftIso t₂ w₂' ≪≫ ρ_ t₂ ≪≫ ρ₂ =
          Bicategory.whiskerRightIso σ₂ g₂ ≪≫ α_ sj k₂ g₂ ≪≫ Bicategory.whiskerLeftIso sj e₂) :
    ∃ b : k₂ ≫ n ≅ sb ≫ k₁,
      Bicategory.whiskerRightIso Θ δ₁ ≪≫ (α_ sa t₁ δ₁ ≪≫ Bicategory.whiskerLeftIso sa σ₁ ≪≫
          (α_ sa si k₁).symm ≪≫ Bicategory.whiskerRightIso ew k₁ ≪≫ α_ sj sb k₁) =
        (α_ t₂ m δ₁ ≪≫ Bicategory.whiskerLeftIso t₂ ε ≪≫ (α_ t₂ δ₂ n).symm ≪≫
          Bicategory.whiskerRightIso σ₂ n ≪≫ α_ sj k₂ n) ≪≫ Bicategory.whiskerLeftIso sj b := by
  obtain ⟨M₁, ρ₁, e₁, M₂, ρ₂, e₂, β, E, h₁, h₂⟩ := Ex
  obtain ⟨M₁', ρ₁', e₁', M₂', ρ₂', e₂', β', E', h₁', h₂'⟩ := Ey
  exact exists_liftPairCell huniv hT H H' h₁ h₂ E h₁' h₂' E'

end HodgeAtoms.Stack
