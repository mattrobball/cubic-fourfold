module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.first_vertices
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.transition.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- The two routes around the classifying squares of the two charts agree. -/
private theorem route_chase {A : Type 1} [Category.{0} A] [IsGroupoid A]
    {r₁ r₂ t₁ t₂ a₁ a₂ b₁ b₂ v₁ v₂ w₁ w₂ i₁ i₂ j₁ j₂ k₁ k₂ l₁ l₂ : A}
    (C₁ : r₁ ⟶ t₁) (C₂ : r₂ ⟶ t₂) (Qa₁ : r₁ ⟶ a₁) (Qa₂ : r₂ ⟶ a₂) (Qb₁ : t₁ ⟶ b₁)
    (Qb₂ : t₂ ⟶ b₂) (A₁ : v₁ ⟶ a₁) (A₂ : v₂ ⟶ a₂) (B₁ : w₁ ⟶ b₁) (B₂ : w₂ ⟶ b₂)
    (G₁ : v₁ ⟶ w₁) (G₂ : v₂ ⟶ w₂) (Xa : v₁ ⟶ v₂) (Xb : w₁ ⟶ w₂)
    (Sf₁ : r₁ ⟶ i₁) (Sf₂ : r₂ ⟶ i₂) (Ss₁ : t₁ ⟶ j₁) (Ss₂ : t₂ ⟶ j₂) (Sa₁ : a₁ ⟶ k₁)
    (Sa₂ : a₂ ⟶ k₂) (Sb₁ : b₁ ⟶ l₁) (Sb₂ : b₂ ⟶ l₂)
    (h₁ : Qa₁ ≫ inv A₁ ≫ G₁ ≫ B₁ = C₁ ≫ Qb₁) (h₂ : Qa₂ ≫ inv A₂ ≫ G₂ ≫ B₂ = C₂ ≫ Qb₂)
    (hX : G₁ ≫ Xb = Xa ≫ G₂) :
    (inv Ss₂ ≫ inv C₂ ≫ Sf₂) ≫ (inv Sf₂ ≫ Qa₂ ≫ Sa₂) ≫
        (inv Sa₂ ≫ inv A₂ ≫ inv Xa ≫ A₁ ≫ Sa₁) ≫ (inv Sa₁ ≫ inv Qa₁ ≫ Sf₁) =
      (inv Ss₂ ≫ Qb₂ ≫ Sb₂) ≫ (inv Sb₂ ≫ inv B₂ ≫ inv Xb ≫ B₁ ≫ Sb₁) ≫
        (inv Sb₁ ≫ inv Qb₁ ≫ Ss₁) ≫ (inv Ss₁ ≫ inv C₁ ≫ Sf₁) := by
  have e₂ : inv C₂ ≫ Qa₂ ≫ inv A₂ = Qb₂ ≫ inv B₂ ≫ inv G₂ := by
    rw [IsIso.inv_comp_eq]
    apply (cancel_mono (G₂ ≫ B₂)).1
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
    exact h₂
  have e₁ : A₁ ≫ inv Qa₁ = G₁ ≫ B₁ ≫ inv Qb₁ ≫ inv C₁ := by
    have h : A₁ = G₁ ≫ B₁ ≫ inv Qb₁ ≫ inv C₁ ≫ Qa₁ := by
      have h' : Qb₁ = inv C₁ ≫ Qa₁ ≫ inv A₁ ≫ G₁ ≫ B₁ := by rw [h₁, IsIso.inv_hom_id_assoc]
      rw [h']
      simp only [IsIso.inv_comp, IsIso.inv_inv, Category.assoc, IsIso.inv_hom_id_assoc,
        IsIso.hom_inv_id_assoc, IsIso.inv_hom_id, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp]
    rw [h]
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have e₃ : inv G₂ ≫ inv Xa ≫ G₁ = inv Xb := by
    rw [IsIso.eq_inv_of_hom_inv_id (show Xb ≫ inv G₂ ≫ inv Xa ≫ G₁ = 𝟙 _ by
      apply (cancel_epi G₁).1
      rw [reassoc_of% hX, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, Category.comp_id])]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [reassoc_of% e₂, reassoc_of% e₁, reassoc_of% e₃]

/-- The comparison of the two action transitions, from the two routes. -/
private theorem action_chase {A : Type 1} [Category.{0} A] [IsGroupoid A]
    {f₁ f₂ s₁ s₂ m₁ m₂ n₁ n₂ x₁ x₂ : A}
    (A₁ : s₁ ⟶ m₁) (A₂ : s₂ ⟶ m₂) (M : m₂ ⟶ m₁) (C₁ : m₁ ⟶ n₁) (C₂ : m₂ ⟶ n₂) (Th : n₂ ⟶ n₁)
    (B₁ : f₁ ⟶ n₁) (B₂ : f₂ ⟶ n₂) (B₁i : n₁ ⟶ f₁) (B₂i : n₂ ⟶ f₂) (Pa₂ : f₂ ⟶ x₂)
    (Ka : x₂ ⟶ x₁) (Pa₁ : x₁ ⟶ f₁) (W : s₂ ⟶ s₁) (ρ₁ : s₁ ⟶ f₁) (ρ₂ : s₂ ⟶ f₂)
    (hN : M ≫ C₁ = C₂ ≫ Th) (hB : B₂ ≫ Th = Pa₂ ≫ Ka ≫ Pa₁ ≫ B₁)
    (r₁ : A₁ ≫ C₁ ≫ B₁i = ρ₁) (r₂ : A₂ ≫ C₂ ≫ B₂i = ρ₂)
    (i₁ : B₁i ≫ B₁ = 𝟙 _) (i₂ : B₂i ≫ B₂ = 𝟙 _)
    (key : ρ₂ ≫ Pa₂ ≫ Ka ≫ Pa₁ = W ≫ ρ₁) :
    A₂ ≫ M = W ≫ A₁ := by
  apply (cancel_mono C₁).1
  have e₂ : A₂ ≫ C₂ = ρ₂ ≫ B₂ := by
    rw [← r₂, Category.assoc, Category.assoc, i₂, Category.comp_id]
  have e₁ : A₁ ≫ C₁ = ρ₁ ≫ B₁ := by
    rw [← r₁, Category.assoc, Category.assoc, i₁, Category.comp_id]
  rw [Category.assoc, Category.assoc, hN, reassoc_of% e₂, hB, e₁]
  have h := congrArg (fun k => k ≫ B₁) key
  simpa only [Category.assoc] using h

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

private theorem map_inverse {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {x y : C}
    {a : x ⟶ y} {b : y ⟶ x} (h : a ≫ b = 𝟙 x) : F.map a ≫ F.map b = 𝟙 (F.obj x) := by
  rw [← F.map_comp, h, F.map_id]

/-- The fibre product of two stacks is 2-Cartesian for its commutation cell. -/
private theorem product_cartesian {A B C : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom A C) (g : StackInGroupoids.Hom B C) :
    IsTwoCartesianWithCell (F := A) (X := C) (F' := twoFibreProductStack f g) (X' := B) f g
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) (twoFibreProductComm.{0, 1} f g) := by
  refine isTwoCartesianWithCell_iff_points.2 ⟨?_, ?_, ?_⟩
  · intro V x y m n h₁ h₂
    exact CategoryTheory.Limits.CategoricalPullback.hom_ext h₁ h₂
  · intro V x y a b h
    exact ⟨⟨a, b, h⟩, rfl, rfl⟩
  · intro V a b θ
    have : IsIso θ := by
      have := C.isGroupoid V.as.unop
      exact IsGroupoid.all_isIso θ
    refine ⟨⟨a, b, asIso θ⟩, 𝟙 _, 𝟙 _, ?_⟩
    erw [(f.app V).toFunctor.map_id, (g.app V).toFunctor.map_id, Category.id_comp,
      Category.comp_id]
    rfl

/-- The transitions of two marked covers agree on a common cover when their
group coordinates do, for charts over one quotient with a faithful atlas. -/
theorem transitionsAgree_of_groupCoordinates {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} {act : DmStackGroupAction (G := G) X.X X.toBase}
    {Q Z Z₁ Z₂ P₁ P₂ W : StackInGroupoids.{0}} {i : St X.X ⟶ St Q}
    (hi : ∀ V, (i.app V).toFunctor.Faithful)
    (actCell : (act.smul ≫ i : St (groupSchemeActionProduct G X).X ⟶ St Q) ≅
      groupSchemeActionProjectionPseudofunctor G X ≫ i)
    {g₁ : St Z ⟶ St Z₁} {g₂ : St Z ⟶ St Z₂} {f₁ : St Z₁ ⟶ St Q} {f₂ : St Z₂ ⟶ St Q}
    {q₁ : StackInGroupoids.Hom P₁ Z₁} {q₂ : StackInGroupoids.Hom P₂ Z₂}
    {p₁ : StackInGroupoids.Hom P₁ X.X} {p₂ : StackInGroupoids.Hom P₂ X.X}
    {π : StackInGroupoids.Hom W Z} {u₁ : St W ⟶ St P₁} {u₂ : St W ⟶ St P₂}
    (sq₁ : (q₁ ≫ f₁ : St P₁ ⟶ St Q) ≅ p₁ ≫ i) (sq₂ : (q₂ ≫ f₂ : St P₂ ⟶ St Q) ≅ p₂ ≫ i)
    (χ : g₁ ≫ f₁ ≅ g₂ ≫ f₂)
    (σ₁ : (π ≫ g₁ : St W ⟶ St Z₁) ≅ u₁ ≫ q₁) (σ₂ : (π ≫ g₂ : St W ⟶ St Z₂) ≅ u₂ ≫ q₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X.X) ≅ u₁ ≫ p₁)
    (hκ : ∀ V x, (i.app V).toFunctor.map (cellAt κ.hom V x) =
      cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x))
    (O₁ : DmTorsorActionOverlap q₁ p₁ act) (O₂ : DmTorsorActionOverlap q₂ p₂ act)
    (route₁ : ∀ V y, (i.app V).toFunctor.map (cellAt O₁.afterAction.hom V y) ≫
        cellAt actCell.hom V ((O₁.transition.app V).toFunctor.obj y) ≫
        (i.app V).toFunctor.map (cellAt O₁.before.inv V y) =
      cellAt sq₁.inv V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₁ q₁).app V).toFunctor.obj y) ≫
        (f₁.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} q₁ q₁).inv V y) ≫
        cellAt sq₁.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₁ q₁).app V).toFunctor.obj y))
    (route₂ : ∀ V y, (i.app V).toFunctor.map (cellAt O₂.afterAction.hom V y) ≫
        cellAt actCell.hom V ((O₂.transition.app V).toFunctor.obj y) ≫
        (i.app V).toFunctor.map (cellAt O₂.before.inv V y) =
      cellAt sq₂.inv V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₂ q₂).app V).toFunctor.obj y) ≫
        (f₂.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} q₂ q₂).inv V y) ≫
        cellAt sq₂.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₂ q₂).app V).toFunctor.obj y))
    (coord : ∀ (l₁ : St (twoFibreProductStack π π) ⟶ St (twoFibreProductStack q₁ q₁))
      (l₂ : St (twoFibreProductStack π π) ⟶ St (twoFibreProductStack q₂ q₂))
      (a₁ : l₁ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₁ q₁ ≅
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π ≫ u₁)
      (b₁ : l₁ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₁ q₁ ≅
        TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π ≫ u₁)
      (a₂ : l₂ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₂ q₂ ≅
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π ≫ u₂)
      (b₂ : l₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₂ q₂ ≅
        TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π ≫ u₂),
      (∀ V y, (q₁.app V).toFunctor.map (cellAt a₁.hom V y) ≫
          cellAt σ₁.inv V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
          (g₁.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
          cellAt σ₁.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) =
        cellAt (twoFibreProductComm.{0, 1} q₁ q₁).hom V ((l₁.app V).toFunctor.obj y) ≫
          (q₁.app V).toFunctor.map (cellAt b₁.hom V y)) →
      (∀ V y, (q₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫
          cellAt σ₂.inv V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
          (g₂.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
          cellAt σ₂.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) =
        cellAt (twoFibreProductComm.{0, 1} q₂ q₂).hom V ((l₂.app V).toFunctor.obj y) ≫
          (q₂.app V).toFunctor.map (cellAt b₂.hom V y)) →
      (l₂.vcomp O₂.transition).vcomp (actFst X.toBase) =
        (l₁.vcomp O₁.transition).vcomp (actFst X.toBase)) :
    TransitionsAgree σ₁ σ₂ κ O₁ O₂ := by
  have gZ := Z.isGroupoid
  have gZ₁ := Z₁.isGroupoid
  have gZ₂ := Z₂.isGroupoid
  have gX := X.X.isGroupoid
  have gQ := Q.isGroupoid
  have gP₁ := P₁.isGroupoid
  have gP₂ := P₂.isGroupoid
  have lifts : ∀ {P Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom P Y) (g : St Z ⟶ St Y)
      (u : St W ⟶ St P) (σ : π ≫ g ≅ u ≫ q),
      ∃ (l : St (twoFibreProductStack π π) ⟶ St (twoFibreProductStack q q))
        (a : l ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} q q ≅
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π ≫ u)
        (b : l ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} q q ≅
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π ≫ u),
        ∀ V y, (q.app V).toFunctor.map (cellAt a.hom V y) ≫
            cellAt σ.inv V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
            (g.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
            cellAt σ.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) =
          cellAt (twoFibreProductComm.{0, 1} q q).hom V ((l.app V).toFunctor.obj y) ≫
            (q.app V).toFunctor.map (cellAt b.hom V y) := by
    intro P Y q g u σ
    let a := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π
    let b := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π
    let θ : (a ≫ u) ≫ q ≅ (b ≫ u) ≫ q :=
      Bicategory.associator a u q ≪≫ Bicategory.whiskerLeftIso a σ.symm ≪≫
        (Bicategory.associator a π g).symm ≪≫
        Bicategory.whiskerRightIso (twoFibreProductComm.{0, 1} π π) g ≪≫
        Bicategory.associator b π g ≪≫ Bicategory.whiskerLeftIso b σ ≪≫
        (Bicategory.associator b u q).symm
    have hθ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y) : cellAt θ.hom V y =
        cellAt σ.inv V ((a.app V).toFunctor.obj y) ≫
          (g.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
          cellAt σ.hom V ((b.app V).toFunctor.obj y) := by
      have h : 𝟙 _ ≫ cellAt σ.inv V ((a.app V).toFunctor.obj y) ≫ 𝟙 _ ≫
          (g.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫ 𝟙 _ ≫
          cellAt σ.hom V ((b.app V).toFunctor.obj y) ≫ 𝟙 _ =
          cellAt σ.inv V ((a.app V).toFunctor.obj y) ≫
          (g.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
          cellAt σ.hom V ((b.app V).toFunctor.obj y) := by
        simp only [Category.id_comp, Category.comp_id]
      exact h
    refine ⟨twoFibreProductLift.{0, 1} q q (a ≫ u) (b ≫ u) θ,
      twoFibreProductLift_fstIso q q (a ≫ u) (b ≫ u) θ,
      twoFibreProductLift_sndIso q q (a ≫ u) (b ≫ u) θ, fun V y => ?_⟩
    have h := congrArg (fun n => (n.as.app V).toNatTrans.app y)
      (twoFibreProductLift_comm.{0, 1} q q (a ≫ u) (b ≫ u) θ)
    have w : ∀ {C : Type 1} [Category.{0} C] {x₀ x₁ x₂ x₃ : C} (e₁ : x₀ ⟶ x₁) (e₂ : x₁ ⟶ x₃)
        (e₃ : x₀ ⟶ x₂) (e₄ : x₂ ⟶ x₃),
        e₁ ≫ e₂ = 𝟙 _ ≫ e₃ ≫ 𝟙 _ ≫ e₄ → e₁ ≫ e₂ = e₃ ≫ e₄ := by
      intro C _ x₀ x₁ x₂ x₃ e₁ e₂ e₃ e₄ e
      simpa only [Category.id_comp] using e
    rw [← hθ]
    exact w _ _ _ _ h
  obtain ⟨l₁, a₁, b₁, c₁⟩ := lifts q₁ g₁ u₁ σ₁
  obtain ⟨l₂, a₂, b₂, c₂⟩ := lifts q₂ g₂ u₂ σ₂
  have hco := coord l₁ l₂ a₁ b₁ a₂ b₂ c₁ c₂
  let R := twoFibreProductStack π π
  let a : St R ⟶ St W := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π
  let b : St R ⟶ St W := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π
  let pr : St (groupSchemeActionProduct G X).X ⟶ St X.X :=
    groupSchemeActionProjectionPseudofunctor G X
  let v : St R ⟶ St (groupSchemeActionProduct G X).X := l₂ ≫ O₂.transition
  let v' : St R ⟶ St (groupSchemeActionProduct G X).X := l₁ ≫ O₁.transition
  let β : v ≫ pr ≅ v' ≫ pr :=
    Bicategory.associator l₂ O₂.transition pr ≪≫
      Bicategory.whiskerLeftIso l₂ O₂.before.symm ≪≫
      (Bicategory.associator l₂ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₂ q₂) p₂).symm ≪≫
      Bicategory.whiskerRightIso a₂ p₂ ≪≫ Bicategory.associator a u₂ p₂ ≪≫
      Bicategory.whiskerLeftIso a κ ≪≫ (Bicategory.associator a u₁ p₁).symm ≪≫
      Bicategory.whiskerRightIso a₁.symm p₁ ≪≫
      Bicategory.associator l₁ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₁ q₁) p₁ ≪≫
      Bicategory.whiskerLeftIso l₁ O₁.before ≪≫
      (Bicategory.associator l₁ O₁.transition pr).symm
  have hβ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : R.toSchPseudofunctor.obj V) :
      cellAt β.hom V y = cellAt O₂.before.inv V ((l₂.app V).toFunctor.obj y) ≫
        (p₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫ cellAt κ.hom V ((a.app V).toFunctor.obj y) ≫
        (p₁.app V).toFunctor.map (cellAt a₁.inv V y) ≫
        cellAt O₁.before.hom V ((l₁.app V).toFunctor.obj y) := by
    have h : 𝟙 _ ≫ cellAt O₂.before.inv V ((l₂.app V).toFunctor.obj y) ≫ 𝟙 _ ≫
        (p₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫ 𝟙 _ ≫
        cellAt κ.hom V ((a.app V).toFunctor.obj y) ≫ 𝟙 _ ≫
        (p₁.app V).toFunctor.map (cellAt a₁.inv V y) ≫ 𝟙 _ ≫
        cellAt O₁.before.hom V ((l₁.app V).toFunctor.obj y) ≫ 𝟙 _ =
        cellAt O₂.before.inv V ((l₂.app V).toFunctor.obj y) ≫
        (p₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫ cellAt κ.hom V ((a.app V).toFunctor.obj y) ≫
        (p₁.app V).toFunctor.map (cellAt a₁.inv V y) ≫
        cellAt O₁.before.hom V ((l₁.app V).toFunctor.obj y) := by
      simp only [Category.id_comp, Category.comp_id]
    exact h
  have thin (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {x y : (schemeStack S).toSchPseudofunctor.obj V} (m n : x ⟶ y) : m = n :=
    Discrete.hom_eq (X := x.down) (Y := y.down)
  obtain ⟨θ, hθ⟩ := exists_two_cell_of_withCell
    (B := schemeStack G.left) (D := schemeStack S) (C := X.X) (A := (groupSchemeActionProduct G X).X)
    (h := product_cartesian (groupToBase (G := G)) X.toBase) (v := v) (v' := v')
    (eqToHom hco) β.hom (fun V x => thin V _ _)
  have third : ∀ V y, cellAt O₂.before.hom V ((l₂.app V).toFunctor.obj y) ≫
      (pr.app V).toFunctor.map (cellAt θ.hom V y) =
      (p₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫ cellAt κ.hom V ((a.app V).toFunctor.obj y) ≫
        (p₁.app V).toFunctor.map (cellAt a₁.inv V y) ≫
        cellAt O₁.before.hom V ((l₁.app V).toFunctor.obj y) := by
    intro V y
    refine (congrArg (fun k => _ ≫ k) ((hθ V y).2.trans (hβ V y))).trans ?_
    erw [reassoc_of% (cellAt_hom_inv O₂.before V)]
  refine TransitionsAgree.intro _ _ _ _ _ ⟨l₁, l₂, a₁, b₁, a₂, b₂, θ, c₁, c₂, third, fun V y => ?_⟩
  have := hi V
  apply (i.app V).toFunctor.map_injective
  have gQV : IsGroupoid (Q.toSchPseudofunctor.obj V) := Q.isGroupoid V.as.unop
  have gZ₁V : IsGroupoid (Z₁.toSchPseudofunctor.obj V) := Z₁.isGroupoid V.as.unop
  have gZ₂V : IsGroupoid (Z₂.toSchPseudofunctor.obj V) := Z₂.isGroupoid V.as.unop
  let cπ := cellAt (twoFibreProductComm.{0, 1} π π).hom V y
  let ay := (a.app V).toFunctor.obj y
  let by' := (b.app V).toFunctor.obj y
  let y₁ := (l₁.app V).toFunctor.obj y
  let y₂ := (l₂.app V).toFunctor.obj y
  have hX : (f₁.app V).toFunctor.map ((g₁.app V).toFunctor.map cπ) ≫
        cellAt χ.hom V ((π.app V).toFunctor.obj by') =
      cellAt χ.hom V ((π.app V).toFunctor.obj ay) ≫
        (f₂.app V).toFunctor.map ((g₂.app V).toFunctor.map cπ) :=
    cellAt_natural χ V cπ
  have h₁ := congrArg (fun k => (f₁.app V).toFunctor.map k) (c₁ V y)
  have h₂ := congrArg (fun k => (f₂.app V).toFunctor.map k) (c₂ V y)
  erw [(f₁.app V).toFunctor.map_comp, (f₁.app V).toFunctor.map_comp,
    (f₁.app V).toFunctor.map_comp, (f₁.app V).toFunctor.map_comp] at h₁
  erw [(f₂.app V).toFunctor.map_comp, (f₂.app V).toFunctor.map_comp,
    (f₂.app V).toFunctor.map_comp, (f₂.app V).toFunctor.map_comp] at h₂
  have iv : ∀ {P Y : StackInGroupoids.{0}} {q : StackInGroupoids.Hom P Y} {g : St Z ⟶ St Y}
      {u : St W ⟶ St P} (σ : π ≫ g ≅ u ≫ q) (f : St Y ⟶ St Q) (w),
      (f.app V).toFunctor.map (cellAt σ.inv V w) =
        inv ((f.app V).toFunctor.map (cellAt σ.hom V w)) := by
    intro P Y q g u σ f w
    exact IsIso.eq_inv_of_hom_inv_id (map_inverse (f.app V).toFunctor (cellAt_hom_inv σ V w))
  erw [iv σ₁ f₁] at h₁
  erw [iv σ₂ f₂] at h₂
  have key := route_chase (A := Q.toSchPseudofunctor.obj V)
    _ _ _ _ _ _
    ((f₁.app V).toFunctor.map (cellAt σ₁.hom V ay))
    ((f₂.app V).toFunctor.map (cellAt σ₂.hom V ay))
    ((f₁.app V).toFunctor.map (cellAt σ₁.hom V by'))
    ((f₂.app V).toFunctor.map (cellAt σ₂.hom V by')) _ _
    (cellAt χ.hom V ((π.app V).toFunctor.obj ay)) (cellAt χ.hom V ((π.app V).toFunctor.obj by'))
    (cellAt sq₁.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₁ q₁).app V).toFunctor.obj y₁))
    (cellAt sq₂.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₂ q₂).app V).toFunctor.obj y₂))
    (cellAt sq₁.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₁ q₁).app V).toFunctor.obj y₁))
    (cellAt sq₂.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₂ q₂).app V).toFunctor.obj y₂))
    (cellAt sq₁.hom V ((u₁.app V).toFunctor.obj ay))
    (cellAt sq₂.hom V ((u₂.app V).toFunctor.obj ay))
    (cellAt sq₁.hom V ((u₁.app V).toFunctor.obj by'))
    (cellAt sq₂.hom V ((u₂.app V).toFunctor.obj by'))
    h₁ h₂ hX
  have sqi : ∀ {P Y : StackInGroupoids.{0}} {q : StackInGroupoids.Hom P Y} {f : St Y ⟶ St Q}
      {p : StackInGroupoids.Hom P X.X} (sq : (q ≫ f : St P ⟶ St Q) ≅ p ≫ i)
      {x x' : P.toSchPseudofunctor.obj V} (m : x ⟶ x'),
      (i.app V).toFunctor.map ((p.app V).toFunctor.map m) =
        inv (cellAt sq.hom V x) ≫ (f.app V).toFunctor.map ((q.app V).toFunctor.map m) ≫
          cellAt sq.hom V x' := by
    intro P Y q f p sq x x' m
    exact (IsIso.eq_inv_comp _).2 (cellAt_natural sq V m).symm
  have sqinv : ∀ {P Y : StackInGroupoids.{0}} {q : StackInGroupoids.Hom P Y} {f : St Y ⟶ St Q}
      {p : StackInGroupoids.Hom P X.X} (sq : (q ≫ f : St P ⟶ St Q) ≅ p ≫ i)
      (x : P.toSchPseudofunctor.obj V), cellAt sq.inv V x = inv (cellAt sq.hom V x) := by
    intro P Y q f p sq x
    exact IsIso.eq_inv_of_hom_inv_id (cellAt_hom_inv sq V x)
  have κat : ∀ w, (i.app V).toFunctor.map (cellAt κ.hom V w) =
      inv (cellAt sq₂.hom V ((u₂.app V).toFunctor.obj w)) ≫
        inv ((f₂.app V).toFunctor.map (cellAt σ₂.hom V w)) ≫
        inv (cellAt χ.hom V ((π.app V).toFunctor.obj w)) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V w) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj w) := by
    intro w
    have ic : cellAt χ.inv V ((π.app V).toFunctor.obj w) =
        inv (cellAt χ.hom V ((π.app V).toFunctor.obj w)) :=
      IsIso.eq_inv_of_hom_inv_id (cellAt_hom_inv χ V _)
    refine (hκ V w).trans ?_
    erw [sqinv sq₂, iv σ₂ f₂, ic]
  simp only [← sqinv sq₁, ← sqinv sq₂] at key
  have ρ₁e := route₁ V y₁
  have ρ₂e := route₂ V y₂
  have Pa : ∀ {P Y : StackInGroupoids.{0}} {q : StackInGroupoids.Hom P Y} {f : St Y ⟶ St Q}
      {p : StackInGroupoids.Hom P X.X} (sq : (q ≫ f : St P ⟶ St Q) ≅ p ≫ i)
      {x x' : P.toSchPseudofunctor.obj V} (m : x ⟶ x'),
      (i.app V).toFunctor.map ((p.app V).toFunctor.map m) =
        cellAt sq.inv V x ≫ (f.app V).toFunctor.map ((q.app V).toFunctor.map m) ≫
          cellAt sq.hom V x' := by
    intro P Y q f p sq x x' m
    rw [sqinv sq]
    exact sqi sq m
  have qinv : ∀ {P Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom P Y) (f : St Y ⟶ St Q)
      {x x' : P.toSchPseudofunctor.obj V} {m : x ⟶ x'} {m' : x' ⟶ x} (h : m ≫ m' = 𝟙 _),
      (f.app V).toFunctor.map ((q.app V).toFunctor.map m') =
        inv ((f.app V).toFunctor.map ((q.app V).toFunctor.map m)) := by
    intro P Y q f x x' m m' h
    exact IsIso.eq_inv_of_hom_inv_id
      (map_inverse (f.app V).toFunctor (map_inverse (q.app V).toFunctor h))
  have cinv : ∀ {P Y : StackInGroupoids.{0}} (q : StackInGroupoids.Hom P Y) (f : St Y ⟶ St Q)
      (w), (f.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} q q).inv V w) =
        inv ((f.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} q q).hom V w)) := by
    intro P Y q f w
    exact IsIso.eq_inv_of_hom_inv_id
      (map_inverse (f.app V).toFunctor (cellAt_hom_inv (twoFibreProductComm.{0, 1} q q) V w))
  have a₁m : (i.app V).toFunctor.map ((p₁.app V).toFunctor.map (cellAt a₁.inv V y)) =
      cellAt sq₁.inv V ((u₁.app V).toFunctor.obj ay) ≫
        inv ((f₁.app V).toFunctor.map ((q₁.app V).toFunctor.map (cellAt a₁.hom V y))) ≫
        cellAt sq₁.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₁ q₁).app V).toFunctor.obj y₁) := by
    refine (Pa sq₁ (cellAt a₁.inv V y)).trans ?_
    erw [qinv q₁ f₁ (cellAt_hom_inv a₁ V y)]
    rfl
  have b₁m : (i.app V).toFunctor.map ((p₁.app V).toFunctor.map (cellAt b₁.inv V y)) =
      cellAt sq₁.inv V ((u₁.app V).toFunctor.obj by') ≫
        inv ((f₁.app V).toFunctor.map ((q₁.app V).toFunctor.map (cellAt b₁.hom V y))) ≫
        cellAt sq₁.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₁ q₁).app V).toFunctor.obj y₁) := by
    refine (Pa sq₁ (cellAt b₁.inv V y)).trans ?_
    erw [qinv q₁ f₁ (cellAt_hom_inv b₁ V y)]
    rfl
  have a₂m := Pa sq₂ (cellAt a₂.hom V y)
  have b₂m := Pa sq₂ (cellAt b₂.hom V y)
  have κa := hκ V ay
  have κb := hκ V by'
  have ic : ∀ w, cellAt χ.inv V ((π.app V).toFunctor.obj w) =
      inv (cellAt χ.hom V ((π.app V).toFunctor.obj w)) :=
    fun w => IsIso.eq_inv_of_hom_inv_id (cellAt_hom_inv χ V _)
  erw [iv σ₂ f₂, ic] at κa κb
  erw [cinv q₁ f₁] at ρ₁e
  erw [cinv q₂ f₂] at ρ₂e
  erw [← ρ₂e, ← ρ₁e, ← a₂m, ← b₂m, ← κa, ← κb, ← a₁m, ← b₁m] at key
  have hN := cellAt_natural actCell V (cellAt θ.hom V y)
  have hB := congrArg (fun k => (i.app V).toFunctor.map k) (third V y)
  erw [(i.app V).toFunctor.map_comp, (i.app V).toFunctor.map_comp,
    (i.app V).toFunctor.map_comp, (i.app V).toFunctor.map_comp] at hB
  have fin := action_chase (A := Q.toSchPseudofunctor.obj V)
    _ _ _ _ _ _ _ _ _ _ _ _ _
    ((i.app V).toFunctor.map ((p₂.app V).toFunctor.map (cellAt b₂.hom V y)) ≫
      (i.app V).toFunctor.map (cellAt κ.hom V by') ≫
      (i.app V).toFunctor.map ((p₁.app V).toFunctor.map (cellAt b₁.inv V y))) _ _
    hN hB rfl rfl
    (map_inverse (i.app V).toFunctor (cellAt_inv_hom O₁.before V y₁))
    (map_inverse (i.app V).toFunctor (cellAt_inv_hom O₂.before V y₂))
    (by
      simp only [Category.assoc] at key ⊢
      exact key)
  erw [(i.app V).toFunctor.map_comp, (i.app V).toFunctor.map_comp,
    (i.app V).toFunctor.map_comp, (i.app V).toFunctor.map_comp]
  simp only [Category.assoc] at fin
  exact fin

end HodgeAtoms
