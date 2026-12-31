module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Maps into a 2-Cartesian square, with their cells

The universal property of a 2-Cartesian square of stacks, with the equations of cells read at every
point. A map into the apex is given by two maps and a cell between their images, and an isomorphism
of two maps into the apex is given by isomorphisms of the two projections that agree in the base.
The converse direction is also recorded: a square is 2-Cartesian for a cell if the points and
arrows of the apex are given by those of the two factors.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- A functor into a categorical pullback of groupoids is an equivalence if and only if the arrows
of the source are the compatible pairs of arrows and every point of the pullback is reached. -/
private theorem isEquivalence_pullback_iff {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [IsGroupoid B] [IsGroupoid C] [IsGroupoid D] {R : B ⥤ D}
    {L : C ⥤ D} (F : A ⥤ CategoricalPullback R L) : F.IsEquivalence ↔
      (∀ (x y : A) (f g : x ⟶ y), (F.map f).fst = (F.map g).fst →
        (F.map f).snd = (F.map g).snd → f = g) ∧
      (∀ (x y : A) (a : (F.obj x).fst ⟶ (F.obj y).fst) (b : (F.obj x).snd ⟶ (F.obj y).snd),
        R.map a ≫ (F.obj y).iso.hom = (F.obj x).iso.hom ≫ L.map b →
          ∃ f : x ⟶ y, (F.map f).fst = a ∧ (F.map f).snd = b) ∧
      ∀ (a : B) (b : C) (θ : R.obj a ⟶ L.obj b),
        ∃ (x : A) (f : (F.obj x).fst ⟶ a) (g : (F.obj x).snd ⟶ b),
          R.map f ≫ θ = (F.obj x).iso.hom ≫ L.map g := by
  constructor
  · intro h
    refine ⟨fun x y f g h₁ h₂ => F.map_injective (CategoricalPullback.hom_ext h₁ h₂),
      fun x y a b w => ?_, fun a b θ => ?_⟩
    · obtain ⟨f, hf⟩ := F.map_surjective (⟨a, b, w⟩ : F.obj x ⟶ F.obj y)
      exact ⟨f, congrArg CategoricalPullback.Hom.fst hf,
        congrArg CategoricalPullback.Hom.snd hf⟩
    · let z : CategoricalPullback R L := ⟨a, b, asIso θ⟩
      let e := F.objObjPreimageIso z
      exact ⟨F.objPreimage z, e.hom.fst, e.hom.snd, e.hom.w⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact
      { faithful := ⟨fun {x y f g} h => h₁ x y f g (congrArg CategoricalPullback.Hom.fst h)
          (congrArg CategoricalPullback.Hom.snd h)⟩
        full := ⟨fun {x y} m => by
          obtain ⟨f, hf, hf'⟩ := h₂ x y m.fst m.snd m.w
          exact ⟨f, CategoricalPullback.hom_ext hf hf'⟩⟩
        essSurj := ⟨fun z => by
          obtain ⟨x, f, g, w⟩ := h₃ z.fst z.snd z.iso.hom
          exact ⟨x, ⟨CategoricalPullback.mkIso (asIso f) (asIso g) w⟩⟩⟩ }

/-- The component of a two-cell at a point. -/
abbrev cellAt {X Y : SchPseudofunctor.{u}} {a b : X ⟶ Y} (γ : a ⟶ b)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.obj V) :
    (a.app V).toFunctor.obj x ⟶ (b.app V).toFunctor.obj x :=
  (γ.as.app V).toNatTrans.app x

section

variable {A B C D : StackInGroupoids.{u}}
  {top : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
  {left : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
  {right : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {bottom : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}

/-- A square is 2-Cartesian for a cell exactly if on every scheme the comparison with the
categorical pullback given by the cell is an equivalence. -/
private theorem isTwoCartesianWithCell_iff_lift {cell : top ≫ right ≅ left ≫ bottom} :
    IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell ↔
      ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        right bottom top left cell).app ⟨b⟩).toFunctor.IsEquivalence := by
  have hi {P : SchPseudofunctor.{u}} {k : P ⟶ B.toSchPseudofunctor} {l : P ⟶ C.toSchPseudofunctor}
      (c : k ≫ right ≅ l ≫ bottom) (b : Scheme.{u}ᵒᵖ) :
      Pseudofunctor.StrongTrans.isoApp c ⟨b⟩ =
        Iso.mk (c.hom.as.app ⟨b⟩) (c.inv.as.app ⟨b⟩)
          (congrArg (fun m => m.as.app ⟨b⟩) c.hom_inv_id)
          (congrArg (fun m => m.as.app ⟨b⟩) c.inv_hom_id) :=
    Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom _ _)
  constructor
  · intro h b
    obtain ⟨⟨hB, hD, hC, P, k, l, c, hc⟩, hP, hk, hl, hcell⟩ := h.exists_square
    change P = A.toSchPseudofunctor at hP
    subst P
    change HEq k top at hk
    change HEq l left at hl
    cases eq_of_heq hk
    cases eq_of_heq hl
    change HEq c cell at hcell
    cases eq_of_heq hcell
    have h' := hc b
    rw [hi] at h'
    exact h'
  · intro h
    refine IsTwoCartesianWithCell.of_square
      { isGroupoidValued_source := fun b => B.isGroupoid b
        isGroupoidValued_target := fun b => D.isGroupoid b
        isGroupoidValued_base := fun b => C.isGroupoid b
        apex := A.toSchPseudofunctor
        fst := top
        snd := left
        comm := cell
        isEquivalence := fun b => ?_ } rfl HEq.rfl HEq.rfl HEq.rfl
    rw [hi]
    exact h b

/-- A 2-Cartesian square is 2-Cartesian for some cell. -/
theorem exists_twoCartesianCell
    (h : IsTwoCartesian (A := A) (B := B) (C := C) (D := D) top left right bottom) :
    ∃ cell : top ≫ right ≅ left ≫ bottom,
      IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell := by
  obtain ⟨cell, hcell⟩ := h.exists_lift_isEquivalence
  exact ⟨cell, isTwoCartesianWithCell_iff_lift.2 hcell⟩

variable {cell : top ≫ right ≅ left ≫ bottom}

/-- A square that is 2-Cartesian for a cell is 2-Cartesian. -/
theorem isTwoCartesian_of_withCell
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell) :
    IsTwoCartesian (A := A) (B := B) (C := C) (D := D) top left right bottom :=
  isTwoCartesian_of_lift_isEquivalence top left right bottom cell
    (isTwoCartesianWithCell_iff_lift.1 h)

/-- The points and arrows of the apex, from those of the factors. -/
theorem isTwoCartesianWithCell_iff_points :
    IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell ↔
    (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : A.toSchPseudofunctor.obj V) (f g : x ⟶ y),
      (top.app V).toFunctor.map f = (top.app V).toFunctor.map g →
      (left.app V).toFunctor.map f = (left.app V).toFunctor.map g → f = g) ∧
    (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : A.toSchPseudofunctor.obj V)
      (a : (top.app V).toFunctor.obj x ⟶ (top.app V).toFunctor.obj y)
      (b : (left.app V).toFunctor.obj x ⟶ (left.app V).toFunctor.obj y),
      (right.app V).toFunctor.map a ≫ cellAt cell.hom V y =
        cellAt cell.hom V x ≫ (bottom.app V).toFunctor.map b →
      ∃ f : x ⟶ y, (top.app V).toFunctor.map f = a ∧ (left.app V).toFunctor.map f = b) ∧
    (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (a : B.toSchPseudofunctor.obj V)
      (b : C.toSchPseudofunctor.obj V)
      (θ : (right.app V).toFunctor.obj a ⟶ (bottom.app V).toFunctor.obj b),
      ∃ (x : A.toSchPseudofunctor.obj V) (f : (top.app V).toFunctor.obj x ⟶ a)
        (g : (left.app V).toFunctor.obj x ⟶ b),
        (right.app V).toFunctor.map f ≫ θ =
          cellAt cell.hom V x ≫ (bottom.app V).toFunctor.map g) := by
  have := B.isGroupoid
  have := C.isGroupoid
  have := D.isGroupoid
  have key (V : LocallyDiscrete Scheme.{u}ᵒᵖ) := isEquivalence_pullback_iff
    (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} right bottom top left cell V)
  refine isTwoCartesianWithCell_iff_lift.trans ?_
  constructor
  · intro h
    exact ⟨fun V => ((key V).1 (h V.as)).1, fun V => ((key V).1 (h V.as)).2.1,
      fun V => ((key V).1 (h V.as)).2.2⟩
  · rintro ⟨h₁, h₂, h₃⟩ b
    exact (key ⟨b⟩).2 ⟨h₁ ⟨b⟩, h₂ ⟨b⟩, h₃ ⟨b⟩⟩

/-- A two-cell between maps into a stack in groupoids is invertible. -/
theorem exists_iso_of_two_cell {X : SchPseudofunctor.{u}} {Y : StackInGroupoids.{u}}
    {a b : X ⟶ Y.toSchPseudofunctor} (γ : a ⟶ b) : ∃ e : a ≅ b, e.hom = γ := by
  have := Y.isGroupoid
  have hi (V : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsIso (γ.as.app V).toNatTrans := by
    have : ∀ x, IsIso ((γ.as.app V).toNatTrans.app x) := fun x => inferInstance
    exact NatIso.isIso_of_isIso_app _
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (asIso (γ.as.app V).toNatTrans)) (fun f => γ.as.naturality f), rfl⟩

variable {X : SchPseudofunctor.{u}}

/-- A two-cell of maps into the apex, from two-cells of the two projections that agree in the
base. -/
theorem exists_two_cell_of_withCell
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell)
    {v v' : X ⟶ A.toSchPseudofunctor} (α : v ≫ top ⟶ v' ≫ top) (β : v ≫ left ⟶ v' ≫ left)
    (hαβ : ∀ V x, (right.app V).toFunctor.map (cellAt α V x) ≫
        cellAt cell.hom V ((v'.app V).toFunctor.obj x) =
      cellAt cell.hom V ((v.app V).toFunctor.obj x) ≫
        (bottom.app V).toFunctor.map (cellAt β V x)) :
    ∃ γ : v ≅ v', ∀ V x, (top.app V).toFunctor.map (cellAt γ.hom V x) = cellAt α V x ∧
      (left.app V).toFunctor.map (cellAt γ.hom V x) = cellAt β V x := by
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell
  have hL (V : LocallyDiscrete Scheme.{u}ᵒᵖ) : (L.app V).toFunctor.IsEquivalence :=
    isTwoCartesianWithCell_iff_lift.1 h V.as
  let m : Pseudofunctor.StrongTrans.Modification (v ≫ L) (v' ≫ L) :=
    { app := fun V => Cat.Hom₂.ofNatTrans
        { app := fun x => ⟨cellAt α V x, cellAt β V x, hαβ V x⟩
          naturality := fun x y f => CategoricalPullback.hom_ext
            ((α.as.app V).toNatTrans.naturality f) ((β.as.app V).toNatTrans.naturality f) }
      naturality := fun {V V'} f => by
        apply Cat.Hom₂.ext
        ext x
        have h₁ := modification_naturality_app α.as f x
        have h₂ := modification_naturality_app β.as f x
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h₁ h₂
        refine Eq.trans (congrArg (fun k => _ ≫ k)
          (Pseudofunctor.StrongTrans.comp_naturality_hom_app v' L f x)) (Eq.trans ?_
            (congrArg (fun k => k ≫ _)
              (Pseudofunctor.StrongTrans.comp_naturality_hom_app v L f x)).symm)
        exact CategoricalPullback.hom_ext h₁ h₂ }
  obtain ⟨e, he⟩ := exists_modification_of_vcomp (a := v) (b := v') (k := L)
    (fun V => (hL V).full) (fun V => (hL V).faithful) m
  obtain ⟨γ, hγ⟩ := exists_iso_of_two_cell (Y := A) (show v ⟶ v' from ⟨e⟩)
  refine ⟨γ, fun V x => ?_⟩
  rw [hγ]
  exact ⟨congrArg CategoricalPullback.Hom.fst (he V x),
    congrArg CategoricalPullback.Hom.snd (he V x)⟩

/-- A map into the apex, from two maps to the factors and a cell in the base. -/
theorem exists_lift_of_withCell
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell)
    (a : X ⟶ B.toSchPseudofunctor)
    (b : X ⟶ C.toSchPseudofunctor) (θ : a ≫ right ≅ b ≫ bottom) :
    ∃ (v : X ⟶ A.toSchPseudofunctor) (α : v ≫ top ≅ a) (β : v ≫ left ≅ b),
      ∀ V x, (right.app V).toFunctor.map (cellAt α.hom V x) ≫ cellAt θ.hom V x =
        cellAt cell.hom V ((v.app V).toFunctor.obj x) ≫
          (bottom.app V).toFunctor.map (cellAt β.hom V x) := by
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell
  have hL (V : LocallyDiscrete Scheme.{u}ᵒᵖ) : (L.app V).toFunctor.IsEquivalence :=
    isTwoCartesianWithCell_iff_lift.1 h V.as
  let E := L.equivalenceOfIsEquivalence
  let l := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom a b θ
  let δ : (l ≫ E.inv) ≫ L ≅ l :=
    α_ l E.inv L ≪≫ Bicategory.whiskerLeftIso l E.counit ≪≫ ρ_ l
  let f := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom
  let g := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} right bottom
  let α : (l ≫ E.inv) ≫ top ≅ a :=
    Bicategory.whiskerLeftIso (l ≫ E.inv)
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} right bottom top left cell).symm ≪≫
      (α_ (l ≫ E.inv) L f).symm ≪≫ Bicategory.whiskerRightIso δ f ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} right bottom a b θ
  let β : (l ≫ E.inv) ≫ left ≅ b :=
    Bicategory.whiskerLeftIso (l ≫ E.inv)
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} right bottom top left cell).symm ≪≫
      (α_ (l ≫ E.inv) L g).symm ≪≫ Bicategory.whiskerRightIso δ g ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} right bottom a b θ
  refine ⟨l ≫ E.inv, α, β, fun V x => ?_⟩
  have hα : cellAt α.hom V x = (cellAt δ.hom V x).fst := by
    change 𝟙 _ ≫ 𝟙 _ ≫ (cellAt δ.hom V x).fst ≫ 𝟙 _ = _
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))
  have hβ : cellAt β.hom V x = (cellAt δ.hom V x).snd := by
    change 𝟙 _ ≫ 𝟙 _ ≫ (cellAt δ.hom V x).snd ≫ 𝟙 _ = _
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))
  refine (congrArg (fun k => (right.app V).toFunctor.map k ≫ cellAt θ.hom V x) hα).trans
    (Eq.trans ?_ (congrArg (fun k => _ ≫ (bottom.app V).toFunctor.map k) hβ).symm)
  exact (cellAt δ.hom V x).w

end

end HodgeAtoms.Stack
