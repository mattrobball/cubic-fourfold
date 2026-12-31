module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.FlatBaseChange
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- A flat group action on a scheme `Y` over `S` preserving a quasi-coherent ideal sheaf
scheme-theoretically (`I.comap a = I.comap (snd)`) lifts uniquely to any blow-up of `Y`
along that ideal: there is an action on the blow-up, over `S`, making the blow-up morphism
equivariant, and it is the only such lift. Here `G` is a scheme over `S` with unit `e` and
multiplication `m` over `S`, and `a : G ⊗ Y ⟶ Y` in the slice category over `S` satisfies
the unit and associativity laws. This supplies the `G_m`-action on the blow-up `W` of
`X₂ × P¹` in the AKMW cobordism construction. -/
theorem exists_blowUp_action_lift {S Y W G : Scheme.{u}} (y : Y ⟶ S) (w : W ⟶ S)
    (gS : G ⟶ S) [Flat gS] (I : Y.IdealSheafData) (f : W ⟶ Y) (hf : IsBlowUp I f)
    (hw : f ≫ y = w)
    (a : Over.mk gS ⊗ Over.mk y ⟶ Over.mk y)
    (e : Over.mk (𝟙 S) ⟶ Over.mk gS)
    (m : Over.mk gS ⊗ Over.mk gS ⟶ Over.mk gS)
    (hunit : lift (toUnit (Over.mk y) ≫ e) (𝟙 (Over.mk y)) ≫ a = 𝟙 (Over.mk y))
    (hassoc : (Over.mk gS ◁ a) ≫ a =
      (associator (Over.mk gS) (Over.mk gS) (Over.mk y)).inv ≫ (m ▷ Over.mk y) ≫ a)
    (hinv : I.comap a.left = I.comap (pullback.snd gS y)) :
    ∃ σ : Over.mk gS ⊗ Over.mk w ⟶ Over.mk w,
      σ ≫ (Over.homMk f hw : Over.mk w ⟶ Over.mk y) = (Over.mk gS ◁ (Over.homMk f hw : Over.mk w ⟶ Over.mk y)) ≫ a ∧
      lift (toUnit (Over.mk w) ≫ e) (𝟙 (Over.mk w)) ≫ σ = 𝟙 (Over.mk w) ∧
      (Over.mk gS ◁ σ) ≫ σ =
        (associator (Over.mk gS) (Over.mk gS) (Over.mk w)).inv ≫ (m ▷ Over.mk w) ≫ σ ∧
      ∀ σ' : Over.mk gS ⊗ Over.mk w ⟶ Over.mk w,
        σ' ≫ (Over.homMk f hw : Over.mk w ⟶ Over.mk y) = (Over.mk gS ◁ (Over.homMk f hw : Over.mk w ⟶ Over.mk y)) ≫ a → σ' = σ := by
  set f' : Over.mk w ⟶ Over.mk y := Over.homMk f hw with hf'def
  set hidf : Over.mk gS ⊗ Over.mk w ⟶ Over.mk gS ⊗ Over.mk y := Over.mk gS ◁ f' with hidf_def
  have hidf_snd : hidf ≫ snd (Over.mk gS) (Over.mk y) = snd (Over.mk gS) (Over.mk w) ≫ f' :=
    whiskerLeft_snd (Over.mk gS) f'
  have hidf_snd_left : hidf.left ≫ pullback.snd gS y = pullback.snd gS w ≫ f := by
    have h := congrArg (fun φ : Over.mk gS ⊗ Over.mk w ⟶ Over.mk y => φ.left) hidf_snd
    exact h
  have hadm : (I.comap (hidf ≫ a).left).IsInvertible := by
    have e1 : (hidf ≫ a).left = hidf.left ≫ a.left := rfl
    rw [e1, Scheme.IdealSheafData.comap_comp, hinv, ← Scheme.IdealSheafData.comap_comp,
      hidf_snd_left, Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hf.admissible
  obtain ⟨σs, hσ, _huniq⟩ := hf.existsUnique_lift (Y := (Over.mk gS ⊗ Over.mk w).left)
    (hidf ≫ a).left hadm
  have hσ_over : σs ≫ w = (Over.mk gS ⊗ Over.mk w).hom := by
    have h1 : (hidf ≫ a).left ≫ y = (Over.mk gS ⊗ Over.mk w).hom := by
      have h2 : hidf ≫ a ≫ toUnit (Over.mk y) = toUnit (Over.mk gS ⊗ Over.mk w) :=
        CartesianMonoidalCategory.toUnit_unique _ _
      calc (hidf ≫ a).left ≫ y = ((hidf ≫ a) ≫ toUnit (Over.mk y)).left := rfl
        _ = (toUnit (Over.mk gS ⊗ Over.mk w)).left :=
            congrArg (fun φ : Over.mk gS ⊗ Over.mk w ⟶ 𝟙_ (Over S) => φ.left) h2
        _ = (Over.mk gS ⊗ Over.mk w).hom := rfl
    calc σs ≫ w = σs ≫ f ≫ y := by rw [hw]
      _ = (hidf ≫ a).left ≫ y := by rw [← Category.assoc, hσ]
      _ = (Over.mk gS ⊗ Over.mk w).hom := h1
  set σ : Over.mk gS ⊗ Over.mk w ⟶ Over.mk w := Over.homMk σs hσ_over with hσ_def
  have hσ' : σ ≫ f' = hidf ≫ a := by
    apply Over.OverMorphism.ext
    exact hσ
  have huniq' : ∀ {Z : Over S} (g : Z ⟶ Over.mk y) (hg : (I.comap g.left).IsInvertible)
      (u v : Z ⟶ Over.mk w), u ≫ f' = g → v ≫ f' = g → u = v := by
    intro Z g hg u v hu hv
    apply Over.OverMorphism.ext
    exact hf.hom_ext g.left hg u.left v.left
      (congrArg (fun φ : Z ⟶ Over.mk y => φ.left) hu)
      (congrArg (fun φ : Z ⟶ Over.mk y => φ.left) hv)
  have hunitW : lift (toUnit (Over.mk w) ≫ e) (𝟙 (Over.mk w)) ≫ σ = 𝟙 (Over.mk w) := by
    refine huniq' f' hf.admissible _ _ ?_ (Category.id_comp f')
    calc (lift (toUnit (Over.mk w) ≫ e) (𝟙 (Over.mk w)) ≫ σ) ≫ f'
        = lift (toUnit (Over.mk w) ≫ e) (𝟙 (Over.mk w)) ≫ (hidf ≫ a) := by
          rw [Category.assoc, hσ']
      _ = (lift (toUnit (Over.mk w) ≫ e) (𝟙 (Over.mk w)) ≫ hidf) ≫ a :=
          (Category.assoc ..).symm
      _ = (f' ≫ lift (toUnit (Over.mk y) ≫ e) (𝟙 (Over.mk y))) ≫ a := by
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · have ht : f' ≫ toUnit (Over.mk y) = toUnit (Over.mk w) :=
              CartesianMonoidalCategory.toUnit_unique _ _
            rw [hidf_def, Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, lift_fst,
              ← Category.assoc, ht]
          · rw [hidf_def, Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd,
              Category.id_comp, Category.assoc, lift_snd, Category.comp_id]
      _ = f' ≫ (lift (toUnit (Over.mk y) ≫ e) (𝟙 (Over.mk y)) ≫ a) := Category.assoc ..
      _ = f' := by rw [hunit, Category.comp_id]
  have hadm2 : (I.comap (((Over.mk gS ◁ hidf) ≫ (Over.mk gS ◁ a) ≫ a).left)).IsInvertible := by
    have e3 : (Over.mk gS ◁ hidf).left ≫
        (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk y)).left =
        (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk w)).left ≫ hidf.left := by
      have h := whiskerLeft_snd (Over.mk gS) hidf
      calc (Over.mk gS ◁ hidf).left ≫ (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk y)).left
          = ((Over.mk gS ◁ hidf) ≫ snd (Over.mk gS) (Over.mk gS ⊗ Over.mk y)).left := rfl
        _ = (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk w) ≫ hidf).left := by rw [h]
        _ = (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk w)).left ≫ hidf.left := rfl
    have e4 : (Over.mk gS ◁ a).left ≫ pullback.snd gS y =
        (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk y)).left ≫ a.left := by
      have h := whiskerLeft_snd (Over.mk gS) a
      calc (Over.mk gS ◁ a).left ≫ pullback.snd gS y
          = ((Over.mk gS ◁ a) ≫ snd (Over.mk gS) (Over.mk y)).left := rfl
        _ = (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk y) ≫ a).left := by rw [h]
        _ = (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk y)).left ≫ a.left := rfl
    have step1 : I.comap (((Over.mk gS ◁ hidf) ≫ (Over.mk gS ◁ a) ≫ a).left) =
        ((I.comap f).comap (pullback.snd gS w)).comap
          (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk w)).left := by
      calc I.comap (((Over.mk gS ◁ hidf) ≫ (Over.mk gS ◁ a) ≫ a).left)
          = ((I.comap a.left).comap (Over.mk gS ◁ a).left).comap (Over.mk gS ◁ hidf).left := by
            rw [show (((Over.mk gS ◁ hidf) ≫ (Over.mk gS ◁ a) ≫ a).left) =
                (Over.mk gS ◁ hidf).left ≫ (Over.mk gS ◁ a).left ≫ a.left from rfl,
              Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
        _ = ((I.comap (pullback.snd gS w ≫ f)).comap
              (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk w)).left) := by
            rw [hinv, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              Category.assoc, e4,
              ← Category.assoc, e3, Category.assoc, Scheme.IdealSheafData.comap_comp]
            congr 1
            rw [Scheme.IdealSheafData.comap_comp, hinv, ← Scheme.IdealSheafData.comap_comp,
              hidf_snd_left]
        _ = ((I.comap f).comap (pullback.snd gS w)).comap
              (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk w)).left := by
            rw [Scheme.IdealSheafData.comap_comp]
    rw [step1]
    have : Flat (snd (Over.mk gS) (Over.mk gS ⊗ Over.mk w)).left := by
      rw [Over.snd_left]
      exact inferInstanceAs (Flat (pullback.snd gS (Over.mk gS ⊗ Over.mk w).hom))
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _
      (Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hf.admissible)
  have hassocW : (Over.mk gS ◁ σ) ≫ σ =
      (associator (Over.mk gS) (Over.mk gS) (Over.mk w)).inv ≫ (m ▷ Over.mk w) ≫ σ := by
    have hnat : (Over.mk gS ◁ hidf) ≫
        (associator (Over.mk gS) (Over.mk gS) (Over.mk y)).inv =
        (associator (Over.mk gS) (Over.mk gS) (Over.mk w)).inv ≫
          ((Over.mk gS ⊗ Over.mk gS) ◁ f') := by
      have h0 := associator_naturality (𝟙 (Over.mk gS)) (𝟙 (Over.mk gS)) f'
      simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
        MonoidalCategory.id_whiskerRight] at h0
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h0.symm
    refine huniq' ((Over.mk gS ◁ hidf) ≫ (Over.mk gS ◁ a) ≫ a) hadm2 _ _ ?_ ?_
    · calc ((Over.mk gS ◁ σ) ≫ σ) ≫ f'
          = (Over.mk gS ◁ σ) ≫ (hidf ≫ a) := by rw [Category.assoc, hσ']
        _ = ((Over.mk gS ◁ σ) ≫ hidf) ≫ a := (Category.assoc ..).symm
        _ = (Over.mk gS ◁ hidf) ≫ (Over.mk gS ◁ a) ≫ a := by
            rw [hidf_def, ← whiskerLeft_comp, hσ', whiskerLeft_comp, Category.assoc, hidf_def]
        _ = (Over.mk gS ◁ hidf) ≫ ((associator (Over.mk gS) (Over.mk gS) (Over.mk y)).inv ≫
              (m ▷ Over.mk y) ≫ a) := by rw [hassoc]
        _ = (Over.mk gS ◁ hidf) ≫ (Over.mk gS ◁ a) ≫ a := by
            rw [← hassoc]
    · simp only [Category.assoc, hσ', hidf_def]
      simp only [← Category.assoc, ← whisker_exchange, ← hnat]
      simp only [Category.assoc, ← hassoc, hidf_def]
  refine ⟨σ, hσ', hunitW, hassocW, fun σ' hσ'' => huniq' _ hadm σ' σ hσ'' hσ'⟩

end HodgeAtoms
