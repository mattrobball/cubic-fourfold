module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-! ### The abstract naturality lemma

The algebra of `universalCotangentMorphismComposite` is performed once, over general braided
(and symmetric) monoidal categories: a functor `R : CU ⥤ CM`, a functor `L : CM ⥤ CU`, a family
of projection morphisms `γ E K : R E ⊗ K ⟶ R (E ⊗ L K)` natural in both variables, and the
composite `R.map (β ≫ (H ◁ (d ≫ c⁻¹))) ≫ γ⁻¹ ≫ (trace ▷ Lₘ) ≫ (λ Lₘ).hom`. -/

/-- A family of projection morphisms `γ E K : R (E) ⊗ K ⟶ R (E ⊗ L K)`, natural in both
variables. -/
structure CotangentProjectionData {CU CM : Type u}
    [Category CU] [MonoidalCategory CU]
    [Category CM] [MonoidalCategory CM]
    (R : CU ⥤ CM) (L : CM ⥤ CU) where
  /-- The projection morphism on a pair `(E, K)`. -/
  γ : ∀ (E : CU) (K : CM), R.obj E ⊗ K ⟶ R.obj (E ⊗ L.obj K)
  /-- Naturality in the first variable. -/
  nat_E : ∀ {E E' : CU} (f : E ⟶ E') (K : CM),
    γ E K ≫ R.map (tensorHom f (𝟙 (L.obj K))) =
      tensorHom (R.map f) (𝟙 K) ≫ γ E' K
  /-- Naturality in the second variable. -/
  nat_K : ∀ (E : CU) {K K' : CM} (g : K ⟶ K'),
    γ E K ≫ R.map (tensorHom (𝟙 E) (L.map g)) =
      tensorHom (𝟙 (R.obj E)) g ≫ γ E K'

/-- The abstract universal cotangent morphism composite built from projection data. -/
def universalCotangentMorphismCompositeComp {CU CM : Type u}
    [Category CU] [MonoidalCategory CU] [SymmetricCategory CU]
    [Category CM] [MonoidalCategory CM]
    (R : CU ⥤ CM) (L : CM ⥤ CU)
    (P : CotangentProjectionData R L)
    (A H Lᵤ : CU) (Lₘ : CM) (d : A ⟶ Lᵤ) (c : L.obj Lₘ ⟶ Lᵤ)
    [IsIso c] (trace : R.obj H ⟶ 𝟙_ CM)
    [hγ : IsIso (P.γ H Lₘ)] :
    R.obj (A ⊗ H) ⟶ Lₘ :=
  R.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫
    @inv _ _ _ _ _ hγ ≫ (trace ▷ Lₘ) ≫ (λ_ Lₘ).hom

section AbstractNaturality

variable {CU CM : Type u} [Category CU] [MonoidalCategory CU] [SymmetricCategory CU]
  [Category CM] [MonoidalCategory CM] [SymmetricCategory CM]

/-- Conjugation of an inverse isomorphism. -/
lemma cotangentInvConj {X Y X' Y' : CU} (l : X ≅ X') (m : Y ≅ Y') (c : Y ⟶ X) (c' : Y' ⟶ X')
    [IsIso c] [IsIso c'] (hc : c' = m.inv ≫ c ≫ l.hom) :
    inv c' = l.inv ≫ inv c ≫ m.hom := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  have a : l.hom ≫ (l.inv ≫ inv c ≫ m.hom) = inv c ≫ m.hom := by
    rw [← Category.assoc l.hom l.inv, Iso.hom_inv_id, Category.id_comp]
  have b : c ≫ (inv c ≫ m.hom) = m.hom := IsIso.hom_inv_id_assoc c m.hom
  have h1 : (m.inv ≫ c ≫ l.hom) ≫ (l.inv ≫ inv c ≫ m.hom) = 𝟙 Y' := by
    have e1 : (m.inv ≫ c ≫ l.hom) ≫ (l.inv ≫ inv c ≫ m.hom)
        = m.inv ≫ ((c ≫ (l.hom ≫ (l.inv ≫ inv c ≫ m.hom)))) := by simp only [Category.assoc]
    rw [e1, a]
    exact (congrArg (fun t => m.inv ≫ t) b).trans (Iso.inv_hom_id m)
  rw [← hc] at h1
  exact h1

/-- `(f ▷ X) ≫ (W ◁ g) = (Z ◁ g) ≫ (f ▷ Y)` for `f : Z ⟶ W`, `g : X ⟶ Y`. -/
lemma cotangentWhiskerExchange {Z W X Y : CU} (f : Z ⟶ W) (g : X ⟶ Y) :
    (f ▷ X) ≫ (W ◁ g) = (Z ◁ g) ≫ (f ▷ Y) :=
  (whisker_exchange f g).symm

/-- The step-1 rearrangement of the composite under compatible transport: `(α ⊗ b)` moved
across the braiding and the morphism `d ≫ c⁻¹`. -/
lemma cotangentCompStepOne {A A' H H' X X' Y Y' : CU}
    (α : A ≅ A') (b : H ≅ H') (l : X ≅ X') (m : Y ≅ Y')
    (d : A ⟶ X) (d' : A' ⟶ X') (c : Y ⟶ X) (c' : Y' ⟶ X')
    [IsIso c] [IsIso c']
    (hc : c' = m.inv ≫ c ≫ l.hom)
    (hd' : d' = α.inv ≫ d ≫ l.hom) :
    (tensorHom α.hom b.hom) ≫ ((β_ A' H').hom ≫ (H' ◁ (d' ≫ inv c'))) =
      ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ (b.hom ⊗ₘ m.hom) := by
  have hci : inv c' = l.inv ≫ inv c ≫ m.hom := cotangentInvConj l m c c' hc
  rw [hd', hci]
  have hcomp : (α.inv ≫ d ≫ l.hom) ≫ l.inv ≫ inv c ≫ m.hom
      = α.inv ≫ (d ≫ inv c ≫ m.hom) := by
    calc (α.inv ≫ d ≫ l.hom) ≫ l.inv ≫ inv c ≫ m.hom
        = α.inv ≫ d ≫ ((l.hom ≫ l.inv) ≫ inv c ≫ m.hom) := by simp only [Category.assoc]
      _ = α.inv ≫ d ≫ (inv c ≫ m.hom) := by rw [Iso.hom_inv_id, Category.id_comp]
      _ = α.inv ≫ (d ≫ inv c ≫ m.hom) := by simp only [Category.assoc]
  rw [hcomp]
  rw [tensorHom_def' b.hom m.hom]
  rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp]
  have hbr := CategoryTheory.BraidedCategory.braiding_naturality α.hom b.hom
  have hmain : (b.hom ⊗ₘ α.hom) ≫
        (H' ◁ α.inv ≫ H' ◁ d ≫ H' ◁ inv c ≫ H' ◁ m.hom) =
      H ◁ (d ≫ inv c) ≫ (H ◁ m.hom ≫ b.hom ▷ Y') := by
    have h1 : (b.hom ⊗ₘ α.hom) ≫ (H' ◁ α.inv) = b.hom ▷ A := by
      rw [show (b.hom ⊗ₘ α.hom) = (H ◁ α.hom) ≫ (b.hom ▷ A') from tensorHom_def' _ _]
      rw [Category.assoc (H ◁ α.hom), cotangentWhiskerExchange b.hom α.inv]
      rw [← Category.assoc (H ◁ α.hom) (H ◁ α.inv)]
      rw [← whiskerLeft_comp, show α.hom ≫ α.inv = 𝟙 A from Iso.hom_inv_id α,
        CategoryTheory.MonoidalCategory.whiskerLeft_id]
      rw [Category.id_comp]
    have h3 : (b.hom ▷ A) ≫ (H' ◁ (d ≫ inv c ≫ m.hom)) =
        H ◁ (d ≫ inv c ≫ m.hom) ≫ (b.hom ▷ Y') :=
      cotangentWhiskerExchange b.hom (d ≫ inv c ≫ m.hom)
    have hgroup : H' ◁ α.inv ≫ H' ◁ d ≫ H' ◁ inv c ≫ H' ◁ m.hom
        = (H' ◁ α.inv) ≫ H' ◁ (d ≫ inv c ≫ m.hom) := by
      rw [whiskerLeft_comp, whiskerLeft_comp]
    rw [hgroup]
    calc (b.hom ⊗ₘ α.hom) ≫ ((H' ◁ α.inv) ≫ H' ◁ (d ≫ inv c ≫ m.hom))
        = ((b.hom ⊗ₘ α.hom) ≫ (H' ◁ α.inv)) ≫ H' ◁ (d ≫ inv c ≫ m.hom) :=
          (Category.assoc _ _ _).symm
      _ = (b.hom ▷ A) ≫ H' ◁ (d ≫ inv c ≫ m.hom) := by rw [h1]
      _ = H ◁ (d ≫ inv c ≫ m.hom) ≫ (b.hom ▷ Y') := h3
      _ = H ◁ (d ≫ inv c) ≫ (H ◁ m.hom ≫ b.hom ▷ Y') := by
          rw [show d ≫ inv c ≫ m.hom = (d ≫ inv c) ≫ m.hom by simp only [Category.assoc]]
          rw [whiskerLeft_comp, Category.assoc, whiskerLeft_comp]
  calc (α.hom ⊗ₘ b.hom) ≫ (β_ A' H').hom ≫
          H' ◁ α.inv ≫ H' ◁ d ≫ H' ◁ inv c ≫ H' ◁ m.hom
      = ((α.hom ⊗ₘ b.hom) ≫ (β_ A' H').hom) ≫
          (H' ◁ α.inv ≫ H' ◁ d ≫ H' ◁ inv c ≫ H' ◁ m.hom) := by
        simp only [Category.assoc]
    _ = ((β_ A H).hom ≫ (b.hom ⊗ₘ α.hom)) ≫
          (H' ◁ α.inv ≫ H' ◁ d ≫ H' ◁ inv c ≫ H' ◁ m.hom) := by rw [hbr]
    _ = (β_ A H).hom ≫ ((b.hom ⊗ₘ α.hom) ≫
          (H' ◁ α.inv ≫ H' ◁ d ≫ H' ◁ inv c ≫ H' ◁ m.hom)) := Category.assoc _ _ _
    _ = (β_ A H).hom ≫ (H ◁ (d ≫ inv c) ≫ (H ◁ m.hom ≫ b.hom ▷ Y')) := by rw [hmain]
    _ = ((β_ A H).hom ≫ H ◁ (d ≫ inv c)) ≫ (H ◁ m.hom ≫ b.hom ▷ Y') :=
        (Category.assoc _ _ _).symm

/-- Factorization of a tensor of morphisms: `(b ⊗ k) = (b ⊗ 1) ≫ (1 ⊗ k)`. -/
lemma cotangentTensorFactor {X X' Y Y' : CU} (b : X ⟶ X') (k : Y ⟶ Y') :
    tensorHom b k = tensorHom b (𝟙 Y) ≫ tensorHom (𝟙 X') k := by
  have h1 : tensorHom b (𝟙 Y) = b ▷ Y := tensorHom_id b Y
  have h2 : tensorHom (𝟙 X') k = X' ◁ k := id_tensorHom X' k
  rw [h1, h2, tensorHom_def' b k]
  exact whisker_exchange b k

/-- Naturality of the projection morphism for the tensor `b ⊗ L.map m`. -/
lemma cotangentProjectionNatTensor (R : CU ⥤ CM) (L : CM ⥤ CU) (P : CotangentProjectionData R L)
    (H H' : CU) {K K' : CM} (b : H ≅ H') (m : K ≅ K')
    [hγ : IsIso (P.γ H K)] [hγm : IsIso (P.γ H' K)] [hγ' : IsIso (P.γ H' K')] :
    R.map (tensorHom b.hom (L.map m.hom)) ≫ inv (P.γ H' K') =
      inv (P.γ H K) ≫ tensorHom (R.map b.hom) m.hom := by
  have hE := P.nat_E b.hom K
  have hK := P.nat_K H' m.hom
  have hcomp : R.map (tensorHom b.hom (L.map m.hom)) =
      R.map (tensorHom b.hom (𝟙 (L.obj K))) ≫ R.map (tensorHom (𝟙 H') (L.map m.hom)) := by
    rw [← R.map_comp, cotangentTensorFactor (CU := CU) b.hom (L.map m.hom)]
  have h2 : tensorHom (R.map b.hom) m.hom =
      tensorHom (R.map b.hom) (𝟙 K) ≫ tensorHom (𝟙 (R.obj H')) m.hom :=
    cotangentTensorFactor (CU := CM) (R.map b.hom) m.hom
  have h1 : R.map (tensorHom (𝟙 H') (L.map m.hom)) ≫ inv (P.γ H' K') =
      inv (P.γ H' K) ≫ tensorHom (𝟙 (R.obj H')) m.hom := by
    have hl : inv (P.γ H' K) ≫ (tensorHom (𝟙 (R.obj H')) m.hom ≫ P.γ H' K') =
        R.map (tensorHom (𝟙 H') (L.map m.hom)) := by
      rw [← hK]
      exact IsIso.inv_hom_id_assoc (P.γ H' K) _
    have hc : (tensorHom (𝟙 (R.obj H')) m.hom ≫ P.γ H' K') ≫ inv (P.γ H' K') =
        tensorHom (𝟙 (R.obj H')) m.hom := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact (congrArg (· ≫ inv (P.γ H' K')) hl).symm.trans (by rw [Category.assoc, hc])
  have hmid : R.map (tensorHom b.hom (𝟙 (L.obj K))) ≫ inv (P.γ H' K) =
      inv (P.γ H K) ≫ tensorHom (R.map b.hom) (𝟙 K) := by
    have hl : inv (P.γ H K) ≫ (tensorHom (R.map b.hom) (𝟙 K) ≫ P.γ H' K) =
        R.map (tensorHom b.hom (𝟙 (L.obj K))) := by
      rw [← hE]
      exact IsIso.inv_hom_id_assoc (P.γ H K) _
    have hc : (tensorHom (R.map b.hom) (𝟙 K) ≫ P.γ H' K) ≫ inv (P.γ H' K) =
        tensorHom (R.map b.hom) (𝟙 K) := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact (congrArg (· ≫ inv (P.γ H' K)) hl).symm.trans (by rw [Category.assoc, hc])
  rw [hcomp, Category.assoc, h1, ← Category.assoc, hmid, h2]
  simp only [Category.assoc]

/-- Trace and left-unitor compatibility: contraction after a morphism `b` on the first factor and
`m` on the second factor equals contraction followed by `m`. -/
lemma cotangentTraceUnitor {H H' K K' : CM} (b : H ⟶ H') (m : K ⟶ K')
    (τ : H ⟶ 𝟙_ CM) (τ' : H' ⟶ 𝟙_ CM) (ht : b ≫ τ' = τ) :
    tensorHom b m ≫ (τ' ▷ K') ≫ (λ_ K').hom = (τ ▷ K) ≫ (λ_ K).hom ≫ m := by
  have hx : H' ◁ m ≫ τ' ▷ K' = τ' ▷ K ≫ (𝟙_ CM ◁ m) := whisker_exchange τ' m
  calc tensorHom b m ≫ (τ' ▷ K') ≫ (λ_ K').hom
      = (b ▷ K ≫ H' ◁ m) ≫ (τ' ▷ K') ≫ (λ_ K').hom := by rw [tensorHom_def b m]
    _ = (b ▷ K) ≫ ((H' ◁ m ≫ τ' ▷ K') ≫ (λ_ K').hom) := by simp only [Category.assoc]
    _ = (b ▷ K) ≫ ((τ' ▷ K ≫ 𝟙_ CM ◁ m) ≫ (λ_ K').hom) := by rw [hx]
    _ = ((b ▷ K) ≫ (τ' ▷ K)) ≫ (𝟙_ CM ◁ m) ≫ (λ_ K').hom := by simp only [Category.assoc]
    _ = (τ ▷ K) ≫ (𝟙_ CM ◁ m) ≫ (λ_ K').hom := by rw [← comp_whiskerRight, ht]
    _ = (τ ▷ K) ≫ (λ_ K).hom ≫ m := by
        congr 1
        exact MonoidalCategory.leftUnitor_naturality m

/-- Naturality of the abstract composite under compatible transport: isomorphisms
`α : A ≅ A'`, `b : H ≅ H'`, `l : Lᵤ ≅ Lᵤ'`, `m : Lₘ ≅ Lₘ'` with `d' = α⁻¹ ≫ d ≫ l`,
`L m ≫ c' = c ≫ l` and `R b ≫ trace' = trace` move the composite to the composite times `m`. -/
theorem universalCotangentMorphismCompositeComp_naturality
    (R : CU ⥤ CM) (L : CM ⥤ CU) (P : CotangentProjectionData R L)
    (A A' H H' Lᵤ Lᵤ' : CU) (Lₘ Lₘ' : CM)
    (α : A ≅ A') (b : H ≅ H') (l : Lᵤ ≅ Lᵤ') (m : Lₘ ≅ Lₘ')
    (d : A ⟶ Lᵤ) (d' : A' ⟶ Lᵤ') (c : L.obj Lₘ ⟶ Lᵤ) (c' : L.obj Lₘ' ⟶ Lᵤ')
    [IsIso c] [IsIso c']
    (trace : R.obj H ⟶ 𝟙_ CM) (trace' : R.obj H' ⟶ 𝟙_ CM)
    [hγ : IsIso (P.γ H Lₘ)] [hγm : IsIso (P.γ H' Lₘ)] [hγ' : IsIso (P.γ H' Lₘ')]
    (hd : d' = α.inv ≫ d ≫ l.hom)
    (hc : L.map m.hom ≫ c' = c ≫ l.hom)
    (ht : R.map b.hom ≫ trace' = trace) :
    R.map (tensorHom α.hom b.hom) ≫
        universalCotangentMorphismCompositeComp R L P A' H' Lᵤ' Lₘ' d' c' trace' =
      universalCotangentMorphismCompositeComp R L P A H Lᵤ Lₘ d c trace ≫ m.hom := by
  rw [universalCotangentMorphismCompositeComp, universalCotangentMorphismCompositeComp]
  haveI : IsIso (L.map m.hom) := inferInstance
  have hc' : c' = inv (L.map m.hom) ≫ c ≫ l.hom := by
    rw [← hc]; simp [Category.assoc]
  have hmapiso : (L.mapIso m).inv = inv (L.map m.hom) := by
    rw [show (L.mapIso m).inv = L.map m.inv from rfl]
    symm
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← Functor.map_comp, m.hom_inv_id]
    exact L.map_id Lₘ
  have hc2 : c' = (L.mapIso m).inv ≫ c ≫ l.hom := by
    rw [hmapiso]; exact hc'
  have hkey : (tensorHom α.hom b.hom) ≫ ((β_ A' H').hom ≫ (H' ◁ (d' ≫ inv c'))) =
      ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ (b.hom ⊗ₘ L.map m.hom) := by
    have h := cotangentCompStepOne α b l (L.mapIso m) d d' c c' hc2 hd
    simpa using h
  have hcomp : R.map (tensorHom α.hom b.hom) ≫
        R.map ((β_ A' H').hom ≫ (H' ◁ (d' ≫ inv c'))) =
      R.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ R.map (tensorHom b.hom (L.map m.hom)) := by
    rw [← R.map_comp, ← R.map_comp, hkey]
  have hgamma := cotangentProjectionNatTensor R L P H H' b m
  calc R.map (tensorHom α.hom b.hom) ≫
          R.map ((β_ A' H').hom ≫ (H' ◁ (d' ≫ inv c'))) ≫ inv (P.γ H' Lₘ') ≫
          (trace' ▷ Lₘ') ≫ (λ_ Lₘ').hom
      = (R.map (tensorHom α.hom b.hom) ≫
          R.map ((β_ A' H').hom ≫ (H' ◁ (d' ≫ inv c')))) ≫ inv (P.γ H' Lₘ') ≫
          (trace' ▷ Lₘ') ≫ (λ_ Lₘ').hom := by simp only [Category.assoc]
    _ = (R.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ R.map (tensorHom b.hom (L.map m.hom))) ≫
          inv (P.γ H' Lₘ') ≫ (trace' ▷ Lₘ') ≫ (λ_ Lₘ').hom := by rw [hcomp]
    _ = R.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫
          (R.map (tensorHom b.hom (L.map m.hom)) ≫ inv (P.γ H' Lₘ')) ≫
          (trace' ▷ Lₘ') ≫ (λ_ Lₘ').hom := by simp only [Category.assoc]
    _ = R.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫
          (inv (P.γ H Lₘ) ≫ tensorHom (R.map b.hom) m.hom) ≫
          (trace' ▷ Lₘ') ≫ (λ_ Lₘ').hom := by rw [hgamma]
    _ = _ := by
        rw [Category.assoc, Category.assoc]
        congr 1
        rw [Category.assoc]
        rw [Category.assoc (trace ▷ Lₘ) (λ_ Lₘ).hom]
        exact congrArg (inv (P.γ H Lₘ) ≫ ·)
          (cotangentTraceUnitor (CM := CM) (R.map b.hom) m.hom trace trace' ht)

end AbstractNaturality


section ProjectNaturality

/-- Naturality of `universalCotangentMorphismComposite` for compatible transport of the
differential, the cotangent comparison and the trace on a fixed relative morphism `π`,
with projection morphism supplied by `canonicalProjectionMorphism`. -/
theorem universalCotangentMorphismComposite_naturality
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A A' H H' Lᵤ Lᵤ' : D[U]) (Lₘ Lₘ' : D[M])
    (α : A ≅ A') (b : H ≅ H') (l : Lᵤ ≅ Lᵤ') (m : Lₘ ≅ Lₘ')
    (d : A ⟶ Lᵤ) (d' : A' ⟶ Lᵤ')
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ)
    (c' : (dmStackDerivedPullback π hM hU).obj Lₘ' ⟶ Lᵤ')
    [IsIso c] [IsIso c']
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶ 𝟙_ D[M])
    (trace' : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H' ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)]
    [hγm : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' Lₘ)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' Lₘ')]
    (hd : d' = α.inv ≫ d ≫ l.hom)
    (hc : (dmStackDerivedPullback π hM hU).map m.hom ≫ c' = c ≫ l.hom)
    (ht : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map b.hom ≫
      trace' = trace) :
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map
        (tensorHom α.hom b.hom) ≫
        universalCotangentMorphismComposite π hU hM A' H' Lᵤ' Lₘ' d' c' trace' =
      universalCotangentMorphismComposite π hU hM A H Lᵤ Lₘ d c trace ≫ m.hom := by
  let P : CotangentProjectionData
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU))
      (dmStackDerivedPullback π hM hU) :=
    { γ := (canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).1
      nat_E := fun f K => (canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).2.2.1 f K
      nat_K := fun E {K K'} g => (canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).2.2.2 (K0 := K) (K0' := K') E g }
  rw [universalCotangentMorphismComposite_def, universalCotangentMorphismComposite_def]
  exact universalCotangentMorphismCompositeComp_naturality
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU))
    (dmStackDerivedPullback π hM hU) P A A' H H' Lᵤ Lᵤ' Lₘ Lₘ' α b l m d d' c c'
    trace trace' hd hc ht

end ProjectNaturality

end HodgeAtoms.Stack
