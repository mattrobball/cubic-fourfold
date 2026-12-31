module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.vertical_label
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.isom_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.trivial_loops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.groupoid_of_translation
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells

/-!
# The loops at the fixed points of a chart
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- An arrow of a total category which lies over the identity of an object has a base which is
vertical over its scheme. -/
theorem vertical_base_of_forget {S : Scheme.{u}}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {x y : Z.CoGrothendieck} (m : x ⟶ y)
    (b : Over S) (h : (CoGrothendieck.forget Z).IsHomLift (𝟙 b) m) (V : Scheme.{u})
    (hb : b.left = V) : (Over.forget S).IsHomLift (𝟙 V) m.base := by
  have h₁ : x.base = b := IsHomLift.domain_eq (CoGrothendieck.forget Z) (𝟙 b) m
  have h₂ : y.base = b := IsHomLift.codomain_eq (CoGrothendieck.forget Z) (𝟙 b) m
  have h₃ : m.base = eqToHom h₁ ≫ 𝟙 b ≫ eqToHom h₂.symm :=
    IsHomLift.fac' (CoGrothendieck.forget Z) (𝟙 b) m
  have h₄ : x.base.left = V := by rw [h₁, hb]
  have h₅ : y.base.left = V := by rw [h₂, hb]
  refine IsHomLift.of_fac' (Over.forget S) (𝟙 V) m.base h₄ h₅ ?_
  change m.base.left = _
  rw [h₃]
  simp only [Over.comp_left, Over.eqToHom_left, Over.id_left, Category.id_comp, eqToHom_trans]

/-- The left part of a vertical arrow of a slice is an identification. -/
theorem left_eq_of_vertical {S : Scheme.{u}} {x y : Over S} (b : x ⟶ y) (V : Scheme.{u})
    (h : (Over.forget S).IsHomLift (𝟙 V) b) :
    ∃ e : x.left = y.left, b.left = eqToHom e := by
  have h₁ : x.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) b
  have h₂ : y.left = V := IsHomLift.codomain_eq (Over.forget S) (𝟙 V) b
  have h₃ : b.left = eqToHom h₁ ≫ 𝟙 V ≫ eqToHom h₂.symm :=
    IsHomLift.fac' (Over.forget S) (𝟙 V) b
  exact ⟨h₁.trans h₂.symm, h₃.trans (by rw [Category.id_comp, eqToHom_trans])⟩

private theorem eq_of_eqToHom_conj {C : Type*} [Category* C] {X Y X' Y' : C} (a : X' = X)
    (b : Y = Y') (u : X ⟶ Y) (v : X' ⟶ Y') (h : eqToHom a ≫ u ≫ eqToHom b = v) :
    u = eqToHom a.symm ≫ v ≫ eqToHom b.symm := by
  subst a b h
  simp

private theorem loop_nat_of_squares {C : Type*} [Category* C] {X X' Y Y' : C} {e' : X' ⟶ Y'}
    {σ' : Y' ⟶ Y'} {e'i : Y' ⟶ X'} {m : X' ⟶ X} {e : X ⟶ Y} {σ : Y ⟶ Y} {ei : Y ⟶ X} {b : Y' ⟶ Y}
    (h₁ : e'i ≫ m = b ≫ ei) (h₂ : σ' ≫ b = b ≫ σ) (h₃ : e' ≫ b = m ≫ e) :
    (e' ≫ σ' ≫ e'i) ≫ m = m ≫ e ≫ σ ≫ ei := by
  rw [Category.assoc, Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]

/-- A map of an action from a trivial action, a chart of the fixed points and the maps of charts
give, at every point of the fixed points and for every group point, a loop of the image point of the
chart. -/
theorem exists_translated_loops {S : Scheme.{u}} (G : Grp (Over S))
    {Z K K₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {E : Type*} [Category* E]
    (J : Z.CoGrothendieck ⥤ E)
    (Lab : ∀ {T : Over S} (_ : T ⟶ G.X) {x y : Z.CoGrothendieck}, (J.obj x ⟶ J.obj y) → Prop)
    (β : K₁ ⟶ Z)
    (σ₀ : ∀ (x : K₁.CoGrothendieck), (yonedaGrp.obj G).obj (op x.base) →
      (J.obj ((CoGrothendieck.map β).obj x) ⟶ J.obj ((CoGrothendieck.map β).obj x)))
    (σ₀_lab : ∀ (x : K₁.CoGrothendieck) (h : (yonedaGrp.obj G).obj (op x.base)) {T : Over S}
      (δ : ((CoGrothendieck.map β).obj x).base ⟶ T)
      (_ : (Over.forget S).IsHomLift (𝟙 T.left) δ) (g : T ⟶ G.X),
      h = (yonedaGrp.obj G).map δ.op g → Lab (T := T) g (σ₀ x h))
    (Lab_conj : ∀ {T : Over S} {g : T ⟶ G.X} {x y : Z.CoGrothendieck} {φ : J.obj y ⟶ J.obj y},
      Lab g φ → ∀ e : x ≅ y, (Over.forget S).IsHomLift (𝟙 T.left) e.hom.base →
        (Over.forget S).IsHomLift (𝟙 T.left) e.inv.base → Lab g (J.map e.hom ≫ φ ≫ J.map e.inv))
    (σ₀_one : ∀ x, σ₀ x 1 = 𝟙 _)
    (σ₀_mul : ∀ x g g', σ₀ x g ≫ σ₀ x g' = σ₀ x (g * g'))
    (σ₀_nat : ∀ (x x' : K₁.CoGrothendieck) (f : x ⟶ x') (g : (yonedaGrp.obj G).obj (op x'.base)),
      σ₀ x ((yonedaGrp.obj G).map f.base.op g) ≫ J.map ((CoGrothendieck.map β).map f) =
        J.map ((CoGrothendieck.map β).map f) ≫ σ₀ x' g)
    {U W : Over S} (incl : U ⟶ W)
    (a : (schemeStack W.left).toSchPseudofunctor ⟶ sliceExtension Z)
    (y : (schemeStack U.left).toSchPseudofunctor ⟶ sliceExtension K₁)
    (i : sliceExtension K₁ ⟶ sliceExtension Z)
    (s : (schemeStack U.left).toSchPseudofunctor ⟶ (schemeStack W.left).toSchPseudofunctor)
    (hs : s = ofPresheafHom (yoneda.map incl.left))
    (θ : s ≫ a ≅ y ≫ i)
    (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison Z ≅
      sliceExtensionTotalComparison K₁ ⋙ CoGrothendieck.map β)
    (vertical : ∀ z, (CoGrothendieck.forget Z).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison K₁).obj z).base) (e.hom.app z))
    (hbase : ∀ (T : Over S) (z : T ⟶ W), ∃ δ : ((sliceExtensionTotalComparison Z).obj
        ((CoGrothendieck.map a).obj ⟨T.left, mapObj z.left⟩)).base ⟶ T,
      (Over.forget S).IsHomLift (𝟙 T.left) δ) :
    ∃ σ : ∀ {T : Over S} (_ : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W}, x ≫ incl = c →
        ((totalAfter J a).obj ⟨T.left, mapObj c.left⟩ ⟶
          (totalAfter J a).obj ⟨T.left, mapObj c.left⟩),
      (∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c),
        IsIso (σ g x h)) ∧
      (∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c),
        Lab (T := T) g (x := (sliceExtensionTotalComparison Z).obj
            ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩))
          (y := (sliceExtensionTotalComparison Z).obj
            ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩)) (σ g x h)) ∧
      (∀ {T : Over S} (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c), σ 1 x h = 𝟙 _) ∧
      (∀ {T : Over S} (g g' : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c),
        σ g x h ≫ σ g' x h = σ (g * g') x h) ∧
      ∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W}
        (h : x ≫ incl = c) {g' : T' ⟶ G.X} {x' : T' ⟶ U} (_ : f ≫ g = g') (_ : f ≫ x = x')
        {c' : T' ⟶ W} (h' : x' ≫ incl = c') (hf : f.left ≫ c.left = c'.left),
        σ g' x' h' ≫ (totalAfter J a).map (stackArrow f.left c'.left c.left hf) =
          (totalAfter J a).map (stackArrow f.left c'.left c.left hf) ≫ σ g x h := by
  obtain ⟨Θ, hΘ⟩ := exists_natIso_cellTotal (𝟭 Z.CoGrothendieck) θ
  obtain ⟨Θ₁, hΘ₁⟩ := exists_natIso_totalAfter_comp (𝟭 Z.CoGrothendieck) y i
  let Ψ := Θ ≪≫ Θ₁ ≪≫ Functor.isoWhiskerLeft (CoGrothendieck.map y) e
  -- the identification of the two names of a point
  have hobj : ∀ (T : Over S) (x : T ⟶ U),
      (sliceExtensionTotalComparison Z).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj (x ≫ incl).left⟩) =
        (totalAfter (𝟭 Z.CoGrothendieck) (s ≫ a)).obj
          ⟨T.left, mapObj x.left⟩ := fun T x =>
    congrArg (sliceExtensionTotalComparison Z).obj
      (coGrothendieck_obj_vcomp_sch incl.left s hs a x.left).symm
  let κ : ∀ (T : Over S), (T ⟶ U) → K₁.CoGrothendieck := fun T x =>
    (sliceExtensionTotalComparison K₁).obj ((CoGrothendieck.map y).obj ⟨T.left, mapObj x.left⟩)
  let ε : ∀ (T : Over S) (x : T ⟶ U),
      (sliceExtensionTotalComparison Z).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj (x ≫ incl).left⟩) ≅
        (CoGrothendieck.map β).obj (κ T x) := fun T x =>
    eqToIso (hobj T x) ≪≫ Ψ.app ⟨T.left, mapObj x.left⟩
  have hε : ∀ (T : Over S) (x : T ⟶ U),
      (Over.forget S).IsHomLift (𝟙 T.left) (ε T x).hom.base ∧
        (Over.forget S).IsHomLift (𝟙 T.left) (ε T x).inv.base := by
    intro T x
    have hom : (Over.forget S).IsHomLift (𝟙 T.left) (ε T x).hom.base := by
      have h₁ : (Over.forget S).IsHomLift (𝟙 T.left) (eqToHom (hobj T x)).base := by
        have key : ∀ {p q : Z.CoGrothendieck} (h : p = q), p.base.left = T.left →
            (Over.forget S).IsHomLift (𝟙 T.left) (eqToHom h).base := by
          intro p q h hp
          subst h
          exact IsHomLift.id (p := Over.forget S) hp
        exact key _ ((CoGrothendieck.map a).obj ⟨T.left, mapObj (x ≫ incl).left⟩).fiber.2
      have h₂ : (Over.forget S).IsHomLift (𝟙 T.left)
          (Θ.hom.app ⟨T.left, mapObj x.left⟩).base := by
        rw [hΘ, cellTotal_eq_map_ι]
        exact sliceExtensionFibreArrow_vertical _
      have h₃ : (Over.forget S).IsHomLift (𝟙 T.left)
          (Θ₁.hom.app ⟨T.left, mapObj x.left⟩).base := by
        rw [hΘ₁]
        exact IsHomLift.id (p := Over.forget S)
          ((CoGrothendieck.map (y ≫ i)).obj ⟨T.left, mapObj x.left⟩).fiber.2
      have h₄ : (Over.forget S).IsHomLift (𝟙 T.left)
          (e.hom.app ((CoGrothendieck.map y).obj ⟨T.left, mapObj x.left⟩)).base :=
        vertical_base_of_forget _ _ (vertical _) T.left
          ((CoGrothendieck.map y).obj ⟨T.left, mapObj x.left⟩).fiber.2
      exact over_vertical_comp _ _ h₁ (over_vertical_comp _ _ h₂ (over_vertical_comp _ _ h₃ h₄))
    refine ⟨hom, ?_⟩
    obtain ⟨b', hb', -, h₂⟩ := over_vertical_exists_inv _ hom
    have k : (ε T x).hom.base ≫ (ε T x).inv.base = 𝟙 _ :=
      congrArg (fun m : _ ⟶ _ => CoGrothendieck.Hom.base m) (ε T x).hom_inv_id
    have : (ε T x).inv.base = b' := by
      rw [← Category.id_comp (ε T x).inv.base, ← h₂, Category.assoc, k, Category.comp_id]
    rw [this]
    exact hb'
  have hδ : ∀ (T : Over S) (x : T ⟶ U), ∃ δ : ((CoGrothendieck.map β).obj (κ T x)).base ⟶ T,
      (Over.forget S).IsHomLift (𝟙 T.left) δ := by
    intro T x
    obtain ⟨δ, hδ⟩ := hbase T (x ≫ incl)
    exact ⟨(ε T x).inv.base ≫ δ, over_vertical_comp _ _ (hε T x).2 hδ⟩
  choose δ hδ using hδ
  -- the loops
  let τ : ∀ {T : Over S} (_ : T ⟶ G.X) (x : T ⟶ U),
      J.obj ((sliceExtensionTotalComparison Z).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj (x ≫ incl).left⟩)) ⟶
        J.obj ((sliceExtensionTotalComparison Z).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj (x ≫ incl).left⟩)) := fun {T} g x =>
    J.map (ε T x).hom ≫ σ₀ (κ T x) ((yonedaGrp.obj G).map (δ T x).op g) ≫ J.map (ε T x).inv
  have τ_one : ∀ {T : Over S} (x : T ⟶ U), τ 1 x = 𝟙 _ := by
    intro T x
    have h : (yonedaGrp.obj G).map (δ T x).op (1 : T ⟶ G.X) = 1 := map_one _
    refine (congrArg (fun k => J.map (ε T x).hom ≫ σ₀ (κ T x) k ≫ J.map (ε T x).inv) h).trans ?_
    rw [σ₀_one, Category.id_comp, ← J.map_comp, Iso.hom_inv_id, J.map_id]
  have τ_mul : ∀ {T : Over S} (g g' : T ⟶ G.X) (x : T ⟶ U), τ g x ≫ τ g' x = τ (g * g') x := by
    intro T g g' x
    have h : (yonedaGrp.obj G).map (δ T x).op (g * g') =
        (yonedaGrp.obj G).map (δ T x).op g * (yonedaGrp.obj G).map (δ T x).op g' :=
      map_mul _ _ _
    refine Eq.trans ?_ (congrArg (fun k => J.map (ε T x).hom ≫ σ₀ (κ T x) k ≫ J.map (ε T x).inv)
      h).symm
    have h₁ : J.map (ε T x).inv ≫ J.map (ε T x).hom = 𝟙 _ := by
      rw [← J.map_comp, Iso.inv_hom_id, J.map_id]
    dsimp only [τ]
    rw [← σ₀_mul]
    simp only [Category.assoc]
    rw [reassoc_of% h₁]
  have τ_nat : ∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G.X) (x : T ⟶ U)
      (hf : f.left ≫ (x ≫ incl).left = ((f ≫ x) ≫ incl).left),
      τ (f ≫ g) (f ≫ x) ≫ (totalAfter J a).map
          (stackArrow f.left ((f ≫ x) ≫ incl).left (x ≫ incl).left hf) =
        (totalAfter J a).map
          (stackArrow f.left ((f ≫ x) ≫ incl).left (x ≫ incl).left hf) ≫ τ g x := by
    intro T T' f g x hf
    let m := stackArrow f.left (f ≫ x).left x.left rfl
    let k : κ T' (f ≫ x) ⟶ κ T x :=
      (sliceExtensionTotalComparison K₁).map ((CoGrothendieck.map y).map m)
    let ma := (sliceExtensionTotalComparison Z).map ((CoGrothendieck.map a).map
      (stackArrow f.left ((f ≫ x) ≫ incl).left (x ≫ incl).left hf))
    have nat : (ε T' (f ≫ x)).hom ≫ (CoGrothendieck.map β).map k = ma ≫ (ε T x).hom := by
      have θn := Ψ.hom.naturality m
      have es : (totalAfter (𝟭 Z.CoGrothendieck) (s ≫ a)).map m =
          eqToHom (hobj T' (f ≫ x)).symm ≫ ma ≫ eqToHom (hobj T x) := by
        refine (congrArg (fun q => (sliceExtensionTotalComparison Z).map q)
          (map_sch_vcomp_stackArrow incl.left s hs a f.left (f ≫ x).left x.left rfl)).trans ?_
        simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
        rfl
      refine (Category.assoc _ _ _).trans ((congrArg (fun q => eqToHom (hobj T' (f ≫ x)) ≫ q)
        θn.symm).trans ?_)
      rw [es]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl
    have nat' : (ε T' (f ≫ x)).inv ≫ ma = (CoGrothendieck.map β).map k ≫ (ε T x).inv := by
      have h := congrArg (fun q => (ε T' (f ≫ x)).inv ≫ q ≫ (ε T x).inv) nat
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
      exact h.symm
    have hk : (yonedaGrp.obj G).map (δ T' (f ≫ x)).op (f ≫ g) =
        (yonedaGrp.obj G).map k.base.op ((yonedaGrp.obj G).map (δ T x).op g) := by
      have h₀ : δ T' (f ≫ x) ≫ f = k.base ≫ δ T x := by
        refine Over.OverMorphism.ext ?_
        obtain ⟨e₁, h₁⟩ := left_eq_of_vertical _ _ (hδ T' (f ≫ x))
        obtain ⟨e₂, h₂⟩ := left_eq_of_vertical _ _ (hδ T x)
        have h₃ := sliceExtensionTotalComparison_map_base_left K₁
          ((CoGrothendieck.map y).map m)
        have h₄ : ((CoGrothendieck.map y).map m).base = f.left := stackArrow_base _ _ _ _
        rw [h₄] at h₃
        have h₅ := eq_of_eqToHom_conj _ _ _ _ h₃
        change (δ T' (f ≫ x)).left ≫ f.left = k.base.left ≫ (δ T x).left
        change k.base.left = _ at h₅
        rw [h₁, h₂, h₅]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id]
      change (δ T' (f ≫ x)) ≫ f ≫ g = k.base ≫ (δ T x) ≫ g
      rw [← Category.assoc, h₀, Category.assoc]
    have n₀ := σ₀_nat _ _ k ((yonedaGrp.obj G).map (δ T x).op g)
    rw [← hk] at n₀
    change (J.map (ε T' (f ≫ x)).hom ≫ σ₀ (κ T' (f ≫ x))
        ((yonedaGrp.obj G).map (δ T' (f ≫ x)).op (f ≫ g)) ≫ J.map (ε T' (f ≫ x)).inv) ≫ J.map ma =
      J.map ma ≫ J.map (ε T x).hom ≫ σ₀ (κ T x) ((yonedaGrp.obj G).map (δ T x).op g) ≫
        J.map (ε T x).inv
    exact loop_nat_of_squares
      ((J.map_comp _ _).symm.trans ((congrArg J.map nat').trans (J.map_comp _ _))) n₀
      ((J.map_comp _ _).symm.trans ((congrArg J.map nat).trans (J.map_comp _ _)))
  refine ⟨fun {T} g x {c} h => eqToHom (congrArg (fun z : T ⟶ W => (totalAfter J a).obj ⟨T.left, mapObj z.left⟩) h.symm) ≫ τ g x ≫
      eqToHom (congrArg (fun z : T ⟶ W => (totalAfter J a).obj ⟨T.left, mapObj z.left⟩) h),
    fun {T} g x {c} h => ?_, fun {T} g x {c} h => ?_, fun {T} x {c} h => ?_,
    fun {T} g g' x {c} h => ?_, fun {T T'} f g x {c} h {g' x'} hg hx {c'} h' hf => ?_⟩
  · subst h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have h₁ : τ g x ≫ τ g⁻¹ x = 𝟙 _ := by rw [τ_mul, mul_inv_cancel, τ_one]
    have h₂ : τ g⁻¹ x ≫ τ g x = 𝟙 _ := by rw [τ_mul, inv_mul_cancel, τ_one]
    exact ⟨τ g⁻¹ x, h₁, h₂⟩
  · subst h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Lab_conj (σ₀_lab _ _ (δ T x) (hδ T x) g rfl) (ε T x) (hε T x).1 (hε T x).2
  · subst h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact τ_one x
  · subst h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact τ_mul g g' x
  · subst h h' hg hx
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact τ_nat f g x hf

end HodgeAtoms
