module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.projection.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
private theorem projection_chase {A : Type 1} [Category.{0} A] [IsGroupoid A]
    {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ h₁ h₂ k₁ k₂ k₁' k₂' j₁ j₂ : A}
    (S₁ : a₁ ⟶ b₁) (N₁ : b₁ ⟶ d₁) (E₁ : d₁ ⟶ e₁) (T₁ : e₁ ⟶ h₁) (C₁ : h₁ ⟶ k₁) (Y₁ : a₁ ⟶ k₁)
    (S₂ : a₂ ⟶ b₂) (N₂ : b₂ ⟶ d₂) (E₂ : d₂ ⟶ e₂) (T₂ : e₂ ⟶ h₂) (C₂ : h₂ ⟶ k₂) (Y₂ : a₂ ⟶ k₂)
    (F₁ : j₁ ⟶ a₁) (G₁ : j₁ ⟶ k₁') (Z₁ : k₁' ⟶ k₁) (Z₁i : k₁ ⟶ k₁') (G₁i : k₁' ⟶ j₁)
    (F₂ : j₂ ⟶ a₂) (G₂ : j₂ ⟶ k₂') (Z₂ : k₂' ⟶ k₂) (Z₂i : k₂ ⟶ k₂') (X : j₁ ⟶ j₂)
    (Xi : j₂ ⟶ j₁) (Zt : e₂ ⟶ e₁) (S₂i : b₂ ⟶ a₂) (F₂i : a₂ ⟶ j₂) (E₁i : e₁ ⟶ d₁)
    (hm₁ : S₁ ≫ N₁ ≫ E₁ ≫ T₁ ≫ C₁ = Y₁) (hm₂ : S₂ ≫ N₂ ≫ E₂ ≫ T₂ ≫ C₂ = Y₂)
    (hn₁ : F₁ ≫ Y₁ = G₁ ≫ Z₁) (hn₂ : F₂ ≫ Y₂ = G₂ ≫ Z₂)
    (hζ : Zt ≫ T₁ ≫ (C₁ ≫ Z₁i) ≫ G₁i ≫ X ≫ G₂ = T₂ ≫ C₂ ≫ Z₂i)
    (iS₂ : S₂i ≫ S₂ = 𝟙 _) (iF₂ : F₂i ≫ F₂ = 𝟙 _) (iX : Xi ≫ X = 𝟙 _)
    (iZ₁ : Z₁i ≫ Z₁ = 𝟙 _) (iG₁ : G₁ ≫ G₁i = 𝟙 _) (iZ₂ : Z₂i ≫ Z₂ = 𝟙 _)
    (iE₁ : E₁ ≫ E₁i = 𝟙 _) :
    (S₂i ≫ F₂i ≫ Xi ≫ F₁ ≫ S₁) ≫ N₁ = N₂ ≫ E₂ ≫ Zt ≫ E₁i := by
  have eS : S₂i = inv S₂ := by
    rw [← cancel_mono S₂, iS₂, IsIso.inv_hom_id]
  have eF : F₂i = inv F₂ := by
    rw [← cancel_mono F₂, iF₂, IsIso.inv_hom_id]
  have eX : Xi = inv X := by
    rw [← cancel_mono X, iX, IsIso.inv_hom_id]
  have eZ₁ : Z₁i = inv Z₁ := by
    rw [← cancel_mono Z₁, iZ₁, IsIso.inv_hom_id]
  have eG₁ : G₁i = inv G₁ := (IsIso.inv_eq_of_hom_inv_id iG₁).symm
  have eZ₂ : Z₂i = inv Z₂ := by
    rw [← cancel_mono Z₂, iZ₂, IsIso.inv_hom_id]
  have eE : E₁i = inv E₁ := (IsIso.inv_eq_of_hom_inv_id iE₁).symm
  have eN₁ : N₁ = inv S₁ ≫ Y₁ ≫ inv C₁ ≫ inv T₁ ≫ inv E₁ := by
    rw [← hm₁]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have eN₂ : N₂ = inv S₂ ≫ Y₂ ≫ inv C₂ ≫ inv T₂ ≫ inv E₂ := by
    rw [← hm₂]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have eY₁ : Y₁ = inv F₁ ≫ G₁ ≫ Z₁ := by rw [← hn₁, IsIso.inv_hom_id_assoc]
  have eY₂ : Y₂ = inv F₂ ≫ G₂ ≫ Z₂ := by rw [← hn₂, IsIso.inv_hom_id_assoc]
  have eG₂ : G₂ = inv X ≫ G₁ ≫ Z₁ ≫ inv C₁ ≫ inv T₁ ≫ inv Zt ≫ T₂ ≫ C₂ ≫ Z₂i := by
    rw [← hζ, eZ₁, eG₁]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
  rw [eS, eF, eX, eE, eN₁, eN₂, eY₁, eY₂, eG₂, eZ₂]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc,
    IsIso.inv_hom_id, Category.comp_id]

private theorem map_inverse {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {x y : C}
    {a : x ⟶ y} {b : y ⟶ x} (h : a ≫ b = 𝟙 x) : F.map a ≫ F.map b = 𝟙 (F.obj x) := by
  rw [← F.map_comp, h, F.map_id]

private theorem cellAt_natural {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : X.obj V} (m : x ⟶ y) :
    (a.app V).toFunctor.map m ≫ cellAt e.hom V y =
      cellAt e.hom V x ≫ (b.app V).toFunctor.map m :=
  (e.hom.as.app V).toNatTrans.naturality m

private theorem cellAt_hom_inv {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) :
    cellAt e.hom V x ≫ cellAt e.inv V x = 𝟙 _ :=
  congrArg (fun m => (m.as.app V).toNatTrans.app x) e.hom_inv_id

private theorem cellAt_inv_hom {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) :
    cellAt e.inv V x ≫ cellAt e.hom V x = 𝟙 _ :=
  congrArg (fun m => (m.as.app V).toNatTrans.app x) e.inv_hom_id

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- Two marked charts over one neutral square have one projection on a common
cover, compatibly with the two atlas squares, when the trivializations of the
two torsors agree there over the classifying stack. -/
theorem exists_commonProjection {X Q S BT Z Z₁ Z₂ P₁ P₂ U₁ U₂ C₁ C₂ W : StackInGroupoids.{0}}
    {i : St X ⟶ St Q} {q : St Q ⟶ St BT} {l : St X ⟶ St S} {n : St S ⟶ St BT}
    {neutral : i ≫ q ≅ l ≫ n}
    (hn : IsTwoCartesianWithCell (F := Q) (X := BT) (F' := X) (X' := S) q n i l neutral)
    {f₁ : St Z₁ ⟶ St Q} {cov₁ : St P₁ ⟶ St Z₁} {p₁ : St P₁ ⟶ St X} {w₁ : St P₁ ⟶ St U₁}
    {s₁ : St U₁ ⟶ St S} {π₁ : St U₁ ⟶ St C₁} {c₁ : St C₁ ⟶ St BT} {z₁ : St Z₁ ⟶ St C₁}
    {f₂ : St Z₂ ⟶ St Q} {cov₂ : St P₂ ⟶ St Z₂} {p₂ : St P₂ ⟶ St X} {w₂ : St P₂ ⟶ St U₂}
    {s₂ : St U₂ ⟶ St S} {π₂ : St U₂ ⟶ St C₂} {c₂ : St C₂ ⟶ St BT} {z₂ : St Z₂ ⟶ St C₂}
    {sq₁ : cov₁ ≫ f₁ ≅ p₁ ≫ i} {e₁ : p₁ ≫ l ≅ w₁ ≫ s₁} {triv₁ : s₁ ≫ n ≅ π₁ ≫ c₁}
    {cc₁ : cov₁ ≫ z₁ ≅ w₁ ≫ π₁} {mc₁ : f₁ ≫ q ≅ z₁ ≫ c₁}
    {sq₂ : cov₂ ≫ f₂ ≅ p₂ ≫ i} {e₂ : p₂ ≫ l ≅ w₂ ≫ s₂} {triv₂ : s₂ ≫ n ≅ π₂ ≫ c₂}
    {cc₂ : cov₂ ≫ z₂ ≅ w₂ ≫ π₂} {mc₂ : f₂ ≫ q ≅ z₂ ≫ c₂}
    (hm₁ : IsAtlasMarkedByTorsor sq₁ neutral e₁ triv₁ cc₁ mc₁)
    (hm₂ : IsAtlasMarkedByTorsor sq₂ neutral e₂ triv₂ cc₂ mc₂)
    {g₁ : St Z ⟶ St Z₁} {g₂ : St Z ⟶ St Z₂} (χ : g₁ ≫ f₁ ≅ g₂ ≫ f₂)
    {π : St W ⟶ St Z} {u₁ : St W ⟶ St P₁} {u₂ : St W ⟶ St P₂}
    (σ₁ : π ≫ g₁ ≅ u₁ ≫ cov₁) (σ₂ : π ≫ g₂ ≅ u₂ ≫ cov₂)
    (ζ : (u₂ ≫ w₂) ≫ s₂ ≅ (u₁ ≫ w₁) ≫ s₁)
    (hζ : ∀ V x, (n.app V).toFunctor.map (cellAt ζ.hom V x) ≫
        cellAt triv₁.hom V ((w₁.app V).toFunctor.obj ((u₁.app V).toFunctor.obj x)) ≫
        (c₁.app V).toFunctor.map (cellAt cc₁.inv V ((u₁.app V).toFunctor.obj x) ≫
          (z₁.app V).toFunctor.map (cellAt σ₁.inv V x)) ≫
        cellAt mc₁.inv V ((g₁.app V).toFunctor.obj ((π.app V).toFunctor.obj x)) ≫
        (q.app V).toFunctor.map (cellAt χ.hom V ((π.app V).toFunctor.obj x)) ≫
        cellAt mc₂.hom V ((g₂.app V).toFunctor.obj ((π.app V).toFunctor.obj x)) =
      cellAt triv₂.hom V ((w₂.app V).toFunctor.obj ((u₂.app V).toFunctor.obj x)) ≫
        (c₂.app V).toFunctor.map (cellAt cc₂.inv V ((u₂.app V).toFunctor.obj x) ≫
          (z₂.app V).toFunctor.map (cellAt σ₂.inv V x))) :
    ∃ κ : u₂ ≫ p₂ ≅ u₁ ≫ p₁, ∀ V x, (i.app V).toFunctor.map (cellAt κ.hom V x) =
      cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x) := by
  have gQ := Q.isGroupoid
  have gX := X.isGroupoid
  have gS := S.isGroupoid
  let α : (u₂ ≫ p₂) ≫ i ≅ (u₁ ≫ p₁) ≫ i :=
    Bicategory.associator u₂ p₂ i ≪≫ Bicategory.whiskerLeftIso u₂ sq₂.symm ≪≫
      (Bicategory.associator u₂ cov₂ f₂).symm ≪≫ Bicategory.whiskerRightIso σ₂.symm f₂ ≪≫
      Bicategory.associator π g₂ f₂ ≪≫ Bicategory.whiskerLeftIso π χ.symm ≪≫
      (Bicategory.associator π g₁ f₁).symm ≪≫ Bicategory.whiskerRightIso σ₁ f₁ ≪≫
      Bicategory.associator u₁ cov₁ f₁ ≪≫ Bicategory.whiskerLeftIso u₁ sq₁ ≪≫
      (Bicategory.associator u₁ p₁ i).symm
  let β : (u₂ ≫ p₂) ≫ l ≅ (u₁ ≫ p₁) ≫ l :=
    Bicategory.associator u₂ p₂ l ≪≫ Bicategory.whiskerLeftIso u₂ e₂ ≪≫
      (Bicategory.associator u₂ w₂ s₂).symm ≪≫ ζ ≪≫ Bicategory.associator u₁ w₁ s₁ ≪≫
      Bicategory.whiskerLeftIso u₁ e₁.symm ≪≫ (Bicategory.associator u₁ p₁ l).symm
  have hα (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj V) :
      cellAt α.hom V x = cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x) := by
    have h : 𝟙 _ ≫ cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫ 𝟙 _ ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫ 𝟙 _ ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x) ≫ 𝟙 _ =
        cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x) := by
      simp only [Category.id_comp, Category.comp_id]
    exact h
  have hβ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj V) :
      cellAt β.hom V x = cellAt e₂.hom V ((u₂.app V).toFunctor.obj x) ≫ cellAt ζ.hom V x ≫
        cellAt e₁.inv V ((u₁.app V).toFunctor.obj x) := by
    have h : 𝟙 _ ≫ cellAt e₂.hom V ((u₂.app V).toFunctor.obj x) ≫ 𝟙 _ ≫ cellAt ζ.hom V x ≫
        𝟙 _ ≫ cellAt e₁.inv V ((u₁.app V).toFunctor.obj x) ≫ 𝟙 _ =
        cellAt e₂.hom V ((u₂.app V).toFunctor.obj x) ≫ cellAt ζ.hom V x ≫
          cellAt e₁.inv V ((u₁.app V).toFunctor.obj x) := by
      simp only [Category.id_comp, Category.comp_id]
    exact h
  have compat (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj V) :
      (q.app V).toFunctor.map (cellAt α.hom V x) ≫
          cellAt neutral.hom V (((u₁ ≫ p₁).app V).toFunctor.obj x) =
        cellAt neutral.hom V (((u₂ ≫ p₂).app V).toFunctor.obj x) ≫
          (n.app V).toFunctor.map (cellAt β.hom V x) := by
    rw [hα, hβ]
    erw [(q.app V).toFunctor.map_comp, (q.app V).toFunctor.map_comp,
      (q.app V).toFunctor.map_comp, (q.app V).toFunctor.map_comp,
      (n.app V).toFunctor.map_comp, (n.app V).toFunctor.map_comp]
    have gBT : IsGroupoid (BT.toSchPseudofunctor.obj V) := BT.isGroupoid V.as.unop
    have h := hζ V x
    erw [(c₁.app V).toFunctor.map_comp, (c₂.app V).toFunctor.map_comp] at h
    simp only [Category.assoc]
    have key := projection_chase (A := BT.toSchPseudofunctor.obj V)
      ((q.app V).toFunctor.map (cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x))) _ _ _ _ _
      ((q.app V).toFunctor.map (cellAt sq₂.hom V ((u₂.app V).toFunctor.obj x))) _ _ _ _ _
      ((q.app V).toFunctor.map ((f₁.app V).toFunctor.map (cellAt σ₁.hom V x))) _ _ _ _
      ((q.app V).toFunctor.map ((f₂.app V).toFunctor.map (cellAt σ₂.hom V x))) _ _ _ _
      _ _ ((q.app V).toFunctor.map (cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x)))
      ((q.app V).toFunctor.map ((f₂.app V).toFunctor.map (cellAt σ₂.inv V x)))
      ((n.app V).toFunctor.map (cellAt e₁.inv V ((u₁.app V).toFunctor.obj x)))
      (hm₁.app V ((u₁.app V).toFunctor.obj x)) (hm₂.app V ((u₂.app V).toFunctor.obj x))
      (cellAt_natural mc₁ V (cellAt σ₁.hom V x)) (cellAt_natural mc₂ V (cellAt σ₂.hom V x)) h
      (map_inverse (q.app V).toFunctor (cellAt_inv_hom sq₂ V _))
      (map_inverse (q.app V).toFunctor (map_inverse (f₂.app V).toFunctor (cellAt_inv_hom σ₂ V x)))
      (map_inverse (q.app V).toFunctor (cellAt_inv_hom χ V _))
      (map_inverse (c₁.app V).toFunctor (map_inverse (z₁.app V).toFunctor (cellAt_inv_hom σ₁ V x)))
      (cellAt_hom_inv mc₁ V _)
      (map_inverse (c₂.app V).toFunctor (map_inverse (z₂.app V).toFunctor (cellAt_inv_hom σ₂ V x)))
      (map_inverse (n.app V).toFunctor (cellAt_hom_inv e₁ V _))
    simp only [Category.assoc] at key
    exact key
  obtain ⟨κ0, hκ0⟩ := exists_two_cell_of_withCell (B := Q) (D := BT) (C := S) (A := X)
    (top := i) (left := l) (right := q) (bottom := n) (cell := neutral) hn
    (v := u₂ ≫ p₂) (v' := u₁ ≫ p₁) α.hom β.hom compat
  exact ⟨κ0, fun V x => (hκ0 V x).1.trans (hα V x)⟩

end HodgeAtoms
