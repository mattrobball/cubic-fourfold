module

public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

universe u

/-- In a closed preadditive monoidal abelian category, a strong monoidal left adjoint `F`
annihilates `Abelian.image.ι (curry' f)^∨` if and only if `F.map f = 0`, provided `A` and
`ihom A B` are dualizable via `TauCeti.dualTensorIhom`. -/
theorem monoidal_pullback_zero_iff_uncurry
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    [MonoidalCategory 𝒞] [MonoidalClosed 𝒞] [Abelian 𝒞] [MonoidalPreadditive 𝒞]
    [MonoidalCategory 𝒟] [MonoidalClosed 𝒟] [Preadditive 𝒟] [MonoidalPreadditive 𝒟]
    (F : 𝒞 ⥤ 𝒟) [F.Monoidal] [F.IsLeftAdjoint] [F.PreservesZeroMorphisms]
    {A B : 𝒞} (f : A ⟶ B)
    [IsIso ((TauCeti.dualTensorIhom A).app A)]
    [IsIso ((TauCeti.dualTensorIhom ((ihom A).obj B)).app ((ihom A).obj B))] :
    let M := (ihom A).obj B
    let θ : 𝟙_ 𝒞 ⟶ M := MonoidalClosed.curry' f
    let θDual : (ihom M).obj (𝟙_ 𝒞) ⟶ 𝟙_ 𝒞 :=
      (MonoidalClosed.pre θ).app (𝟙_ 𝒞) ≫ (MonoidalClosed.unitIsoSelf (X := 𝟙_ 𝒞)).hom
    F.map (Abelian.image.ι θDual) = 0 ↔ F.map f = 0 := by
  intro M θ θDual
  have hWhiskerL : ∀ {X Y Z : 𝒞} (g : X ⟶ Y), F.map g = 0 → F.map (Z ◁ g) = 0 := by
    intro X Y Z g hg
    have h := Functor.OplaxMonoidal.δ_natural_right F Z g
    rw [hg, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at h
    exact (cancel_mono (Functor.OplaxMonoidal.δ F Z Y)).mp (h.symm.trans Limits.zero_comp.symm)
  have hWhiskerR : ∀ {X Y Z : 𝒞} (g : X ⟶ Y), F.map g = 0 → F.map (g ▷ Z) = 0 := by
    intro X Y Z g hg
    have h := Functor.OplaxMonoidal.δ_natural_left F g Z
    rw [hg, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero] at h
    exact (cancel_mono (Functor.OplaxMonoidal.δ F Y Z)).mp (h.symm.trans Limits.zero_comp.symm)
  -- Step A: `F.map (Abelian.image.ι θDual) = 0 ↔ F.map θDual = 0`.
  have hA : F.map (Abelian.image.ι θDual) = 0 ↔ F.map θDual = 0 := by
    have hfac : F.map (Abelian.factorThruImage θDual) ≫ F.map (Abelian.image.ι θDual) = F.map θDual := by
      rw [← F.map_comp, Abelian.image.fac]
    have : Epi (F.map (Abelian.factorThruImage θDual)) := Functor.map_epi F _
    constructor
    · intro h; rw [← hfac, h, Limits.comp_zero]
    · intro h; exact (cancel_epi (F.map (Abelian.factorThruImage θDual))).mp
        (hfac.trans (h.trans Limits.comp_zero.symm))
  -- Step B: `F.map θDual = 0 ↔ F.map θ = 0`.
  have hUnitEv : ∀ (X : 𝒞),
      𝟙_ 𝒞 ◁ (MonoidalClosed.unitNatIso.hom.app X) ≫ (ihom.ev (𝟙_ 𝒞)).app X = (λ_ X).hom := by
    intro X
    have hev : (ihom.ev (𝟙_ 𝒞)).app X =
        (λ_ ((ihom (𝟙_ 𝒞)).obj X)).hom ≫ MonoidalClosed.unitNatIso.inv.app X := by
      rw [MonoidalClosed.unitNatIso_inv_app, Iso.hom_inv_id_assoc]
    rw [hev]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ MonoidalClosed.unitNatIso.inv.app X)
      (MonoidalCategory.leftUnitor_naturality (MonoidalClosed.unitNatIso.hom.app X))).trans
      ((Category.assoc _ _ _).trans ((congrArg ((λ_ X).hom ≫ ·)
        (MonoidalClosed.unitNatIso.hom_inv_id_app X)).trans (Category.comp_id _))))
  have hθDual_eq : θDual =
      (λ_ ((ihom M).obj (𝟙_ 𝒞))).inv ≫ (θ ▷ ((ihom M).obj (𝟙_ 𝒞))) ≫ (ihom.ev M).app (𝟙_ 𝒞) := by
    have h1 : MonoidalClosed.uncurry ((MonoidalClosed.pre θ).app (𝟙_ 𝒞)) =
        θ ▷ ((ihom M).obj (𝟙_ 𝒞)) ≫ (ihom.ev M).app (𝟙_ 𝒞) :=
      MonoidalClosed.uncurry_pre θ (𝟙_ 𝒞)
    have h2 : MonoidalClosed.uncurry ((MonoidalClosed.pre θ).app (𝟙_ 𝒞)) =
        (λ_ ((ihom M).obj (𝟙_ 𝒞))).hom ≫ θDual := by
      have hcomp : (MonoidalClosed.pre θ).app (𝟙_ 𝒞) =
          θDual ≫ (MonoidalClosed.unitNatIso.hom.app (𝟙_ 𝒞)) := by
        dsimp only [θDual, MonoidalClosed.unitIsoSelf]
        rw [Category.assoc]
        exact ((congrArg (fun k => (MonoidalClosed.pre θ).app (𝟙_ 𝒞) ≫ k)
          (MonoidalClosed.unitNatIso.inv_hom_id_app (𝟙_ 𝒞))).trans (Category.comp_id _)).symm
      rw [hcomp, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        hUnitEv (𝟙_ 𝒞)]
      exact MonoidalCategory.leftUnitor_naturality θDual
    rw [← h1, h2, Iso.inv_hom_id_assoc]
  have hB : F.map θDual = 0 ↔ F.map θ = 0 := by
    let _ : ExactPairing ((ihom M).obj (𝟙_ 𝒞)) M := TauCeti.exactPairingOfIsIsoDualTensorIhom
    have hθ_eq : θ = η_ ((ihom M).obj (𝟙_ 𝒞)) M ≫ (θDual ▷ M) ≫ (λ_ M).hom := by
      have hzig := ExactPairing.coevaluation_evaluation ((ihom M).obj (𝟙_ 𝒞)) M
      have hev : ε_ ((ihom M).obj (𝟙_ 𝒞)) M = (ihom.ev M).app (𝟙_ 𝒞) :=
        TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
      rw [hev] at hzig
      calc θ = (θ ≫ (ρ_ M).inv) ≫ (ρ_ M).hom := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (θ ≫ (ρ_ M).inv) ≫
            ((M ◁ η_ ((ihom M).obj (𝟙_ 𝒞)) M) ≫ (α_ M ((ihom M).obj (𝟙_ 𝒞)) M).inv ≫
              ((ihom.ev M).app (𝟙_ 𝒞) ▷ M)) ≫ (λ_ M).hom := by
              rw [hzig]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (λ_ (𝟙_ 𝒞)).inv ≫ (θ ▷ 𝟙_ 𝒞) ≫
            (M ◁ η_ ((ihom M).obj (𝟙_ 𝒞)) M) ≫ (α_ M ((ihom M).obj (𝟙_ 𝒞)) M).inv ≫
            ((ihom.ev M).app (𝟙_ 𝒞) ▷ M) ≫ (λ_ M).hom := by
              have hρ : θ ≫ (ρ_ M).inv = (λ_ (𝟙_ 𝒞)).inv ≫ (θ ▷ 𝟙_ 𝒞) := by
                rw [MonoidalCategory.unitors_inv_equal, MonoidalCategory.rightUnitor_inv_naturality]
              rw [hρ]; simp only [Category.assoc]
        _ = (λ_ (𝟙_ 𝒞)).inv ≫ (𝟙_ 𝒞 ◁ η_ ((ihom M).obj (𝟙_ 𝒞)) M) ≫
            (θ ▷ (((ihom M).obj (𝟙_ 𝒞)) ⊗ M)) ≫ (α_ M ((ihom M).obj (𝟙_ 𝒞)) M).inv ≫
            ((ihom.ev M).app (𝟙_ 𝒞) ▷ M) ≫ (λ_ M).hom := by
              rw [← MonoidalCategory.whisker_exchange_assoc]
        _ = η_ ((ihom M).obj (𝟙_ 𝒞)) M ≫ (λ_ (((ihom M).obj (𝟙_ 𝒞)) ⊗ M)).inv ≫
            (α_ (𝟙_ 𝒞) ((ihom M).obj (𝟙_ 𝒞)) M).inv ≫
            ((θ ▷ ((ihom M).obj (𝟙_ 𝒞))) ▷ M) ≫ ((ihom.ev M).app (𝟙_ 𝒞) ▷ M) ≫ (λ_ M).hom := by
              rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc,
                MonoidalCategory.associator_inv_naturality_left_assoc]
        _ = η_ ((ihom M).obj (𝟙_ 𝒞)) M ≫
            (((λ_ ((ihom M).obj (𝟙_ 𝒞))).inv ≫ (θ ▷ ((ihom M).obj (𝟙_ 𝒞))) ≫
              (ihom.ev M).app (𝟙_ 𝒞)) ▷ M) ≫ (λ_ M).hom := by
              simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
              congr 1
              have hcoh : (λ_ (((ihom M).obj (𝟙_ 𝒞)) ⊗ M)).inv ≫ (α_ (𝟙_ 𝒞) ((ihom M).obj (𝟙_ 𝒞)) M).inv =
                  (λ_ ((ihom M).obj (𝟙_ 𝒞))).inv ▷ M := by monoidal
              rw [← Category.assoc, hcoh]
        _ = η_ ((ihom M).obj (𝟙_ 𝒞)) M ≫ (θDual ▷ M) ≫ (λ_ M).hom := by rw [← hθDual_eq]
    constructor
    · intro h
      rw [hθ_eq, F.map_comp, F.map_comp, hWhiskerR θDual h, Limits.zero_comp, Limits.comp_zero]
    · intro h
      rw [hθDual_eq, F.map_comp, F.map_comp, hWhiskerR θ h, Limits.zero_comp, Limits.comp_zero]
  -- Step C: `F.map θ = 0 ↔ F.map f = 0`.
  have hC : F.map θ = 0 ↔ F.map f = 0 := by
    let _ : ExactPairing ((ihom A).obj (𝟙_ 𝒞)) A := TauCeti.exactPairingOfIsIsoDualTensorIhom
    have hf_eq : f = (ρ_ A).inv ≫ (A ◁ θ) ≫ (ihom.ev A).app B := by
      rw [← MonoidalClosed.uncurry'_curry' f]
      change (ρ_ A).inv ≫ MonoidalClosed.uncurry θ = _
      rw [MonoidalClosed.uncurry_eq]
    have hθ_eq2 : θ = η_ ((ihom A).obj (𝟙_ 𝒞)) A ≫
        (((ihom A).obj (𝟙_ 𝒞)) ◁ f) ≫ (TauCeti.dualTensorIhom A).app B := by
      apply MonoidalClosed.uncurry_injective
      have hzig := ExactPairing.coevaluation_evaluation ((ihom A).obj (𝟙_ 𝒞)) A
      have hev : ε_ ((ihom A).obj (𝟙_ 𝒞)) A = (ihom.ev A).app (𝟙_ 𝒞) :=
        TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
      rw [hev] at hzig
      change MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ A).hom ≫ f)) = _
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev]
      rw [MonoidalCategory.associator_inv_naturality_right_assoc,
        MonoidalCategory.whisker_exchange_assoc]
      have hzig' := congrArg (· ≫ (λ_ A).hom ≫ f) hzig
      dsimp only [Functor.id_obj] at hzig' ⊢
      simp only [Category.assoc, Iso.inv_hom_id_assoc] at hzig'
      rw [MonoidalCategory.leftUnitor_naturality]
      exact hzig'.symm
    constructor
    · intro h
      rw [hf_eq, F.map_comp, F.map_comp, hWhiskerL θ h, Limits.zero_comp, Limits.comp_zero]
    · intro h
      rw [hθ_eq2, F.map_comp, F.map_comp, hWhiskerL f h, Limits.zero_comp, Limits.comp_zero]
  exact hA.trans (hB.trans hC)

end HodgeAtoms.Stack
