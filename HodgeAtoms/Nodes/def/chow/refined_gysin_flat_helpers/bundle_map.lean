module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.fibre_cartesian

/-!
# A map of bundles compatible with two cones

Let `N ⟶ W` be the pullback of `M ⟶ Y` along `s : W ⟶ Y`, let `N₁ ⟶ W₁` be its pullback along
`s₁ : W₁ ⟶ Y`, and let `q : W₁ ⟶ W` with `s₁ ≅ q ≫ s`. Let `C ⟶ N` and `C₁ ⟶ N₁` be maps over `W`
and `W₁`, with `C₁` the pullback of `C` along `q`, whose composites with the maps to `M` are
isomorphic. If every automorphism of the composite `C₁ ⟶ W₁ ⟶ Y` comes from an automorphism of
`s₁`, then there is a map `N₁ ⟶ N` for which both squares are 2-Cartesian.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

private theorem cellAt_hom_inv {X Y : SchPseudofunctor.{u}} {a b : X ⟶ Y} (γ : a ≅ b)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.obj V) :
    cellAt γ.hom V x ≫ cellAt γ.inv V x = 𝟙 _ :=
  congrArg (fun m => cellAt m V x) γ.hom_inv_id

private theorem map_cellAt_hom_inv {X Y Z : SchPseudofunctor.{u}} {a b : X ⟶ Y} (f : Y ⟶ Z)
    (γ : a ≅ b) (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.obj V) :
    (f.app V).toFunctor.map (cellAt γ.hom V x) ≫ (f.app V).toFunctor.map (cellAt γ.inv V x) =
      𝟙 _ :=
  (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg (f.app V).toFunctor.map (cellAt_hom_inv γ V x)).trans (CategoryTheory.Functor.map_id _ _))

private theorem map_map_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B)
    (G : B ⥤ C) {x y : A} {f : x ⟶ y} {g : y ⟶ x} (h : f ≫ g = 𝟙 _) :
    G.map (F.map f) ≫ G.map (F.map g) = 𝟙 _ := by
  rw [← G.map_comp, ← F.map_comp, h, F.map_id, G.map_id]

private theorem map_identities {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {p q r s t : A} (a : p ⟶ q) (b : q ⟶ r) (c : r ⟶ s) (d : s ⟶ t) :
    F.map (𝟙 _ ≫ a ≫ b ≫ c ≫ 𝟙 _ ≫ d ≫ 𝟙 _) = F.map a ≫ F.map b ≫ F.map c ≫ F.map d := by
  simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_comp]

private theorem comp_identities {A B : Type*} [Category* A] [Category* B] {p q r s : B}
    (a : p ⟶ q) (b : q ⟶ r) (c : r ⟶ s) {x y z : A} (F : A ⥤ B) (d : s ⟶ F.obj x) (f : x ⟶ y)
    (g : y ⟶ z) {t : B} (h : F.obj z ⟶ t) :
    a ≫ 𝟙 _ ≫ b ≫ 𝟙 _ ≫ c ≫ 𝟙 _ ≫ d ≫ 𝟙 _ ≫ F.map (𝟙 _ ≫ f ≫ g) ≫ 𝟙 _ ≫ h =
      a ≫ b ≫ c ≫ d ≫ F.map f ≫ F.map g ≫ h := by
  simp only [Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc]

/-- The Cartesian condition on every fibre. -/
private theorem withCell_iff_fibre {A B C D : StackInGroupoids.{u}}
    {top : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {left : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {right : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {bottom : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {cell : top ≫ right ≅ left ≫ bottom} :
    IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell ↔
      ∀ V, FibreCartesian (top.app V).toFunctor (left.app V).toFunctor (right.app V).toFunctor
        (bottom.app V).toFunctor (cell.hom.as.app V).toNatTrans := by
  refine isTwoCartesianWithCell_iff_points.trans ⟨fun h V => ?_, fun h => ?_⟩
  · exact (fibreCartesian_iff _ _ _ _ _).2 ⟨h.1 V, h.2.1 V, h.2.2 V⟩
  · exact ⟨fun V => ((fibreCartesian_iff _ _ _ _ _).1 (h V)).1,
      fun V => ((fibreCartesian_iff _ _ _ _ _).1 (h V)).2.1,
      fun V => ((fibreCartesian_iff _ _ _ _ _).1 (h V)).2.2⟩

section Squares

variable {A B C D : StackInGroupoids.{u}}
  {top : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
  {left : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
  {right : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {bottom bottom' : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {cell : top ≫ right ≅ left ≫ bottom}

/-- The square with its two factors exchanged, for the inverse cell. -/
theorem withCell_symm
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell) :
    IsTwoCartesianWithCell (F := C) (X := D) (F' := A) (X' := B) bottom right left top cell.symm := by
  have := B.isGroupoid
  have := C.isGroupoid
  have := D.isGroupoid
  exact withCell_iff_fibre.2 fun V => (withCell_iff_fibre.1 h V).swap _
    (fun x => cellAt_hom_inv cell V x) (fun x => cellAt_hom_inv cell.symm V x)

/-- The square with its lower map replaced by an isomorphic one. -/
theorem withCell_of_bottom
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell)
    (cell' : top ≫ right ≅ left ≫ bottom')
    (σ : bottom ≅ bottom') (hσ : ∀ V x, cellAt cell'.hom V x =
      cellAt cell.hom V x ≫ cellAt σ.hom V ((left.app V).toFunctor.obj x)) :
    IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom' top left cell' := by
  have := D.isGroupoid
  exact withCell_iff_fibre.2 fun V => (withCell_iff_fibre.1 h V).of_bottom _
    (σ.hom.as.app V).toNatTrans (hσ V)

end Squares

/-- Cancellation of Cartesian squares, for compatible cells. -/
theorem withCell_cancel {C₁ C N N₁ W W₁ : StackInGroupoids.{u}}
    {u : N₁.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    {p₁ : N₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {p : N.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {q : W₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor} {β : u ≫ p ≅ p₁ ≫ q}
    (hβ : IsTwoCartesianWithCell (F := N) (X := W) (F' := N₁) (X' := W₁) p q u p₁ β)
    {c : C₁.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {k : C₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {r : C.toSchPseudofunctor ⟶ W.toSchPseudofunctor} {ρ : c ≫ r ≅ k ≫ q}
    (hρ : IsTwoCartesianWithCell (F := C) (X := W) (F' := C₁) (X' := W₁) r q c k ρ)
    {e : C.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    {e₁ : C₁.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor}
    (ε : e ≫ p ⟶ r) (ε₁ : e₁ ≫ p₁ ⟶ k) (γ : c ≫ e ≅ e₁ ≫ u)
    (h : ∀ V x, (p.app V).toFunctor.map (cellAt γ.hom V x) ≫
        cellAt β.hom V ((e₁.app V).toFunctor.obj x) ≫ (q.app V).toFunctor.map (cellAt ε₁ V x) =
      cellAt ε V ((c.app V).toFunctor.obj x) ≫ cellAt ρ.hom V x) :
    IsTwoCartesianWithCell (F := C) (X := N) (F' := C₁) (X' := N₁) e u c e₁ γ := by
  have := N.isGroupoid
  have := N₁.isGroupoid
  have := W.isGroupoid
  have := W₁.isGroupoid
  exact withCell_iff_fibre.2 fun V => (withCell_iff_fibre.1 hβ V).cancel
    (withCell_iff_fibre.1 hρ V) (ε.as.app V).toNatTrans (ε₁.as.app V).toNatTrans _ (h V)

/-- The map of bundles attached to a map of cones over a map of the centres. The square of the cones
only has to commute. The cell of the cones over the bundles is compatible with the given cells. -/
theorem exists_bundle_map_withCell {C C₁ N N₁ M Y W W₁ : StackInGroupoids.{u}}
    {t : N.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {pN : N.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {pM : M.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {s : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hN : IsTwoCartesian (A := N) (B := M) (C := W) (D := Y) t pN pM s)
    {t₁ : N₁.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {pN₁ : N₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {s₁ : W₁.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hN₁ : IsTwoCartesian (A := N₁) (B := M) (C := W₁) (D := Y) t₁ pN₁ pM s₁)
    {q : W₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor} (σ : s₁ ≅ q ≫ s)
    {c : C₁.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {k : C₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {r : C.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (cC : c ≫ r ≅ k ≫ q)
    {e : C.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    {e₁ : C₁.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor}
    (ε : e ≫ pN ≅ r) (ε₁ : e₁ ≫ pN₁ ≅ k) (ζ : e₁ ≫ t₁ ≅ (c ≫ e) ≫ t)
    (haut : ∀ τ : k ≫ s₁ ⟶ k ≫ s₁, ∃ τ₀ : s₁ ≅ s₁, ∀ V x,
      cellAt τ V x = cellAt τ₀.hom V ((k.app V).toFunctor.obj x)) :
    ∃ (u : N₁.toSchPseudofunctor ⟶ N.toSchPseudofunctor) (β : u ≫ pN ≅ pN₁ ≫ q)
      (γ : c ≫ e ≅ e₁ ≫ u),
      IsTwoCartesianWithCell (F := N) (X := W) (F' := N₁) (X' := W₁) pN q u pN₁ β ∧
      ∀ V x, (pN.app V).toFunctor.map (cellAt γ.hom V x) ≫
          cellAt β.hom V ((e₁.app V).toFunctor.obj x) ≫ (q.app V).toFunctor.map (cellAt ε₁.hom V x) =
        cellAt ε.hom V ((c.app V).toFunctor.obj x) ≫ cellAt cC.hom V x := by
  have := N.isGroupoid
  have := W.isGroupoid
  have := W₁.isGroupoid
  have := M.isGroupoid
  have := Y.isGroupoid
  obtain ⟨cN, hcN⟩ := exists_twoCartesianCell hN
  obtain ⟨cN₁, hcN₁⟩ := exists_twoCartesianCell hN₁
  -- the comparison of the two cells over `Y`, an automorphism of `C₁ ⟶ Y`
  let τ : k ≫ s₁ ≅ k ≫ s₁ :=
    (Bicategory.whiskerRightIso ε₁ s₁).symm ≪≫ α_ e₁ pN₁ s₁ ≪≫
      Bicategory.whiskerLeftIso e₁ cN₁.symm ≪≫ (α_ e₁ t₁ pM).symm ≪≫
      Bicategory.whiskerRightIso ζ pM ≪≫ α_ (c ≫ e) t pM ≪≫
      Bicategory.whiskerLeftIso (c ≫ e) cN ≪≫ (α_ (c ≫ e) pN s).symm ≪≫
      Bicategory.whiskerRightIso (α_ c e pN ≪≫ Bicategory.whiskerLeftIso c ε ≪≫ cC) s ≪≫
      α_ k q s ≪≫ Bicategory.whiskerLeftIso k σ.symm
  obtain ⟨τ₀, hτ₀⟩ := haut τ.hom
  let θ : t₁ ≫ pM ≅ (pN₁ ≫ q) ≫ s :=
    cN₁ ≪≫ Bicategory.whiskerLeftIso pN₁ (τ₀ ≪≫ σ) ≪≫ (α_ pN₁ q s).symm
  let θ₁ : t₁ ≫ pM ≅ pN₁ ≫ (q ≫ s) := cN₁ ≪≫ Bicategory.whiskerLeftIso pN₁ (τ₀ ≪≫ σ)
  have hθ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (n : N₁.toSchPseudofunctor.obj V) :
      cellAt θ.hom V n = cellAt cN₁.hom V n ≫ cellAt τ₀.hom V ((pN₁.app V).toFunctor.obj n) ≫
        cellAt σ.hom V ((pN₁.app V).toFunctor.obj n) := by
    change cellAt cN₁.hom V n ≫ (cellAt τ₀.hom V ((pN₁.app V).toFunctor.obj n) ≫
      cellAt σ.hom V ((pN₁.app V).toFunctor.obj n)) ≫ 𝟙 _ = _
    exact congrArg (fun m => cellAt cN₁.hom V n ≫ m) (Category.comp_id _)
  have hθ₁ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (n : N₁.toSchPseudofunctor.obj V) :
      cellAt θ₁.hom V n = cellAt cN₁.hom V n ≫ cellAt τ₀.hom V ((pN₁.app V).toFunctor.obj n) ≫
        cellAt σ.hom V ((pN₁.app V).toFunctor.obj n) := rfl
  have hcθ₁ : IsTwoCartesianWithCell (F := M) (X := Y) (F' := N₁) (X' := W₁) pM (q ≫ s) t₁ pN₁ θ₁ :=
    withCell_of_bottom hcN₁ θ₁ (τ₀ ≪≫ σ) fun V n => hθ₁ V n
  obtain ⟨u, α, β, hu⟩ := exists_lift_of_withCell hcN t₁ (pN₁ ≫ q) θ
  have hcβ : IsTwoCartesianWithCell (F := N) (X := W) (F' := N₁) (X' := W₁) pN q u pN₁ β := by
    have h := withCell_cancel (withCell_symm hcN) (withCell_symm hcθ₁) (e := q) (e₁ := u) (𝟙 _) α.hom β.symm ?_
    · exact withCell_symm h
    · intro V n
      have h₁ : (pM.app V).toFunctor.map (cellAt α.hom V n) ≫ cellAt θ₁.hom V n =
          cellAt cN.hom V ((u.app V).toFunctor.obj n) ≫
            (s.app V).toFunctor.map (cellAt β.hom V n) :=
        (congrArg (fun m => (pM.app V).toFunctor.map (cellAt α.hom V n) ≫ m)
          ((hθ₁ V n).trans (hθ V n).symm)).trans (hu V n)
      exact (inverse_square h₁ (cellAt_hom_inv cN.symm V _)
        (map_cellAt_hom_inv s β.symm V n) (cellAt_hom_inv θ₁ V n)).trans (Category.id_comp _).symm
  let α' : (c ≫ e) ≫ t ≅ (e₁ ≫ u) ≫ t :=
    ζ.symm ≪≫ Bicategory.whiskerLeftIso e₁ α.symm ≪≫ (α_ e₁ u t).symm
  let β' : (c ≫ e) ≫ pN ≅ (e₁ ≫ u) ≫ pN :=
    α_ c e pN ≪≫ Bicategory.whiskerLeftIso c ε ≪≫ cC ≪≫
      (Bicategory.whiskerRightIso ε₁ q).symm ≪≫ α_ e₁ pN₁ q ≪≫
      Bicategory.whiskerLeftIso e₁ β.symm ≪≫ (α_ e₁ u pN).symm
  have hα' (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : C₁.toSchPseudofunctor.obj V) :
      cellAt α'.hom V x = cellAt ζ.inv V x ≫ cellAt α.inv V ((e₁.app V).toFunctor.obj x) := by
    change cellAt ζ.inv V x ≫ cellAt α.inv V ((e₁.app V).toFunctor.obj x) ≫ 𝟙 _ = _
    exact congrArg (fun m => cellAt ζ.inv V x ≫ m) (Category.comp_id _)
  have hβ' (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : C₁.toSchPseudofunctor.obj V) :
      cellAt β'.hom V x = 𝟙 _ ≫ cellAt ε.hom V ((c.app V).toFunctor.obj x) ≫ cellAt cC.hom V x ≫
        (q.app V).toFunctor.map (cellAt ε₁.inv V x) ≫ 𝟙 _ ≫
          cellAt β.inv V ((e₁.app V).toFunctor.obj x) ≫ 𝟙 _ := rfl
  have hτ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : C₁.toSchPseudofunctor.obj V) :
      cellAt τ₀.hom V ((k.app V).toFunctor.obj x) =
        (s₁.app V).toFunctor.map (cellAt ε₁.inv V x) ≫
          cellAt cN₁.inv V ((e₁.app V).toFunctor.obj x) ≫
          (pM.app V).toFunctor.map (cellAt ζ.hom V x) ≫
          cellAt cN.hom V ((e.app V).toFunctor.obj ((c.app V).toFunctor.obj x)) ≫
          (s.app V).toFunctor.map (cellAt ε.hom V ((c.app V).toFunctor.obj x)) ≫
          (s.app V).toFunctor.map (cellAt cC.hom V x) ≫
          cellAt σ.inv V ((k.app V).toFunctor.obj x) := by
    refine (hτ₀ V x).symm.trans ?_
    change (s₁.app V).toFunctor.map (cellAt ε₁.inv V x) ≫ 𝟙 _ ≫
      cellAt cN₁.inv V ((e₁.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
      (pM.app V).toFunctor.map (cellAt ζ.hom V x) ≫ 𝟙 _ ≫
      cellAt cN.hom V ((e.app V).toFunctor.obj ((c.app V).toFunctor.obj x)) ≫ 𝟙 _ ≫
      (s.app V).toFunctor.map (𝟙 _ ≫ cellAt ε.hom V ((c.app V).toFunctor.obj x) ≫
        cellAt cC.hom V x) ≫ 𝟙 _ ≫ cellAt σ.inv V ((k.app V).toFunctor.obj x) = _
    exact comp_identities _ _ _ (s.app V).toFunctor _ _ _ _
  obtain ⟨γ, hγ⟩ := exists_two_cell_of_withCell hcN (v := c ≫ e) (v' := e₁ ≫ u) α'.hom β'.hom (by
    intro V x
    have h₁ : (pM.app V).toFunctor.map (cellAt α.hom V ((e₁.app V).toFunctor.obj x)) ≫
        cellAt cN₁.hom V ((e₁.app V).toFunctor.obj x) ≫
          cellAt τ₀.hom V ((pN₁.app V).toFunctor.obj ((e₁.app V).toFunctor.obj x)) ≫
            cellAt σ.hom V ((pN₁.app V).toFunctor.obj ((e₁.app V).toFunctor.obj x)) =
        cellAt cN.hom V ((u.app V).toFunctor.obj ((e₁.app V).toFunctor.obj x)) ≫
          (s.app V).toFunctor.map (cellAt β.hom V ((e₁.app V).toFunctor.obj x)) :=
      (congrArg (fun m => (pM.app V).toFunctor.map
        (cellAt α.hom V ((e₁.app V).toFunctor.obj x)) ≫ m) (hθ V _)).symm.trans (hu V _)
    have h₂ := (τ₀.hom.as.app V).toNatTrans.naturality (cellAt ε₁.hom V x)
    have h₃ := (σ.hom.as.app V).toNatTrans.naturality (cellAt ε₁.hom V x)
    have h := bundle_cell_eq_of_inverses (map_cellAt_hom_inv pM α V _)
      (map_cellAt_hom_inv s β V _) (cellAt_hom_inv cN₁ V _) (cellAt_hom_inv σ V _)
      (map_cellAt_hom_inv s₁ ε₁ V x)
      ((map_map_comp (q.app V).toFunctor (s.app V).toFunctor (cellAt_hom_inv ε₁ V x)))
      (map_cellAt_hom_inv pM ζ V x) h₁ h₂ h₃ (hτ V x)
    refine (congrArg (fun m => m ≫ cellAt cN.hom V _) ((congrArg (pM.app V).toFunctor.map
      (hα' V x)).trans (CategoryTheory.Functor.map_comp _ _ _))).trans (h.trans ?_)
    refine congrArg (fun m => cellAt cN.hom V _ ≫ m) ?_
    exact (map_identities (s.app V).toFunctor _ _ _ _).symm.trans
      (congrArg (s.app V).toFunctor.map (hβ' V x)).symm)
  refine ⟨u, β, γ, hcβ, fun V x => ?_⟩
  refine (congrArg (fun m => m ≫ cellAt β.hom V _ ≫ (q.app V).toFunctor.map (cellAt ε₁.hom V x))
    ((hγ V x).2.trans (hβ' V x))).trans ?_
  exact comp_inverses _ _ (cellAt_hom_inv β.symm V _) (map_cellAt_hom_inv q ε₁.symm V x)

/-- The map of bundles compatible with two cones. -/
theorem exists_bundle_map {C C₁ N N₁ M Y W W₁ : StackInGroupoids.{u}}
    {t : N.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {pN : N.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {pM : M.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {s : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hN : IsTwoCartesian (A := N) (B := M) (C := W) (D := Y) t pN pM s)
    {t₁ : N₁.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {pN₁ : N₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {s₁ : W₁.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hN₁ : IsTwoCartesian (A := N₁) (B := M) (C := W₁) (D := Y) t₁ pN₁ pM s₁)
    {q : W₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor} (σ : s₁ ≅ q ≫ s)
    {c : C₁.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {k : C₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {r : C.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (hC : IsTwoCartesian (A := C₁) (B := C) (C := W₁) (D := W) c k r q)
    {e : C.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    {e₁ : C₁.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor}
    (ε : e ≫ pN ≅ r) (ε₁ : e₁ ≫ pN₁ ≅ k) (ζ : e₁ ≫ t₁ ≅ (c ≫ e) ≫ t)
    (haut : ∀ τ : k ≫ s₁ ⟶ k ≫ s₁, ∃ τ₀ : s₁ ≅ s₁, ∀ V x,
      cellAt τ V x = cellAt τ₀.hom V ((k.app V).toFunctor.obj x)) :
    ∃ u : N₁.toSchPseudofunctor ⟶ N.toSchPseudofunctor,
      IsTwoCartesian (A := N₁) (B := N) (C := W₁) (D := W) u pN₁ pN q ∧
      IsTwoCartesian (A := C₁) (B := C) (C := N₁) (D := N) c e₁ e u := by
  obtain ⟨cC, hcC⟩ := exists_twoCartesianCell hC
  obtain ⟨u, β, γ, hβ, h⟩ := exists_bundle_map_withCell hN hN₁ σ cC ε ε₁ ζ haut
  exact ⟨u, isTwoCartesian_of_withCell hβ, isTwoCartesian_of_withCell
    (withCell_cancel hβ hcC ε.hom ε₁.hom γ h)⟩

end HodgeAtoms.Stack
