module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_of_point_classification
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# Space representations from terminal arrows of test points
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A terminal arrow over the object classified by `t` gives a representation of the fibre of `f`
along `t` by the base of the source of that arrow. -/
@[blueprint "space_rep_of_terminal_arrow"]
theorem exists_spaceRep_of_isTerminal_arrow {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Y)
    {d : X.toSchPseudofunctor.CoGrothendieck}
    (c : (Pseudofunctor.CoGrothendieck.map f).obj d ⟶ schemePointObject t)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c))) :
    ∃ R : SpaceRep f t, ∃ e : R.space ≅ yoneda.obj d.base,
      R.toBase = e.hom ≫ yoneda.map (show d.base ⟶ T from c.base) := by
  let F := Pseudofunctor.CoGrothendieck.map f
  let G := Pseudofunctor.CoGrothendieck.map t
  let c₀ : d.base ⟶ T := c.base
  have hex : ∀ (d' : X.toSchPseudofunctor.CoGrothendieck) (γ : F.obj d' ⟶ schemePointObject t),
      ∃ δ : d' ⟶ d, F.map δ ≫ c = γ := by
    intro d' γ
    let m := hc.some.from (CostructuredArrow.mk γ)
    exact ⟨m.left, CostructuredArrow.w m⟩
  have huniq : ∀ (d' : X.toSchPseudofunctor.CoGrothendieck) (δ δ' : d' ⟶ d),
      F.map δ ≫ c = F.map δ' ≫ c → δ = δ' := by
    intro d' δ δ' h
    exact congrArg (fun m : CostructuredArrow.mk (F.map δ' ≫ c) ⟶ CostructuredArrow.mk c => m.left)
      (hc.some.hom_ext (CostructuredArrow.homMk δ h) (CostructuredArrow.homMk δ' rfl))
  -- Test points of the scheme stack of `T` and their arrows to the universal one.
  let pt : ∀ {W : Scheme.{u}}, (W ⟶ T) → (schemeStack T).toSchPseudofunctor.CoGrothendieck :=
    fun {W} w => ⟨W, show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩⟩
  have harr : ∀ {W : Scheme.{u}} (w : W ⟶ T), ∃ k : pt w ⟶ pt (𝟙 T), k.base = w :=
    fun w => exists_schemeStack_arrow w (𝟙 T) w (Category.comp_id _)
  let lam : ∀ {W : Scheme.{u}} (w : W ⟶ T), G.obj (pt w) ⟶ schemePointObject t :=
    fun w => G.map (harr w).choose
  have hlam_base : ∀ {W : Scheme.{u}} (w : W ⟶ T), (lam w).base = w :=
    fun w => (harr w).choose_spec
  have hlam : ∀ {W W' : Scheme.{u}} {w : W ⟶ T} {w' : W' ⟶ T} (k : pt w ⟶ pt w'),
      G.map k ≫ lam w' = lam w := by
    intro W W' w w' k
    refine (G.map_comp _ _).symm.trans (congrArg G.map (schemeStack_arrow_ext _ _ ?_))
    change k.base ≫ (harr w').choose.base = (harr w).choose.base
    rw [(harr w').choose_spec, (harr w).choose_spec]
    exact schemeStack_arrow_base k
  -- The two composition rules of the total category that are used.
  have compι : ∀ (Z : SchPseudofunctor.{u}) {V W : Scheme.{u}} (g : V ⟶ W)
      {z : Z.obj ⟨op V⟩} {y y' : Z.obj ⟨op W⟩} (h : z ⟶ (Z.map g.op.toLoc).toFunctor.obj y)
      (φ : y ⟶ y'),
      (⟨g, h⟩ : (⟨V, z⟩ : Z.CoGrothendieck) ⟶ ⟨W, y⟩) ≫ (Pseudofunctor.CoGrothendieck.ι Z W).map φ =
        ⟨g, h ≫ (Z.map g.op.toLoc).toFunctor.map φ⟩ := by
    intro Z V W g z y y' h φ
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) ?_
    change (h ≫ (Z.map g.op.toLoc).toFunctor.map
          (φ ≫ (Z.mapId ⟨op W⟩).inv.toNatTrans.app y') ≫
        (Z.mapComp (𝟙 ⟨op W⟩) g.op.toLoc).inv.toNatTrans.app y') =
      (h ≫ (Z.map g.op.toLoc).toFunctor.map φ) ≫ eqToHom _
    have e : (Z.map g.op.toLoc).toFunctor.map ((Z.mapId ⟨op W⟩).inv.toNatTrans.app y') ≫
        (Z.mapComp (𝟙 ⟨op W⟩) g.op.toLoc).inv.toNatTrans.app y' = eqToHom (by simp) := by
      rw [Pseudofunctor.whiskerRight_mapId_inv_app]
      simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) (Cat.Hom.hom_inv_id_toNatTrans_app _ _)).trans ?_
      simp [Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
      exact congrArg (fun m => m.toNatTrans.app y') (Z.map₂_id (𝟙 ⟨op W⟩ ≫ g.op.toLoc))
    rw [Functor.map_comp, Category.assoc, e]
    simp
  have ιcomp : ∀ (Z : SchPseudofunctor.{u}) {V W : Scheme.{u}} (g : V ⟶ W)
      {z z' : Z.obj ⟨op V⟩} {y : Z.obj ⟨op W⟩} (θ : z ⟶ z')
      (h : z' ⟶ (Z.map g.op.toLoc).toFunctor.obj y),
      (Pseudofunctor.CoGrothendieck.ι Z V).map θ ≫
          (⟨g, h⟩ : (⟨V, z'⟩ : Z.CoGrothendieck) ⟶ ⟨W, y⟩) = ⟨g, θ ≫ h⟩ := by
    intro Z V W g z z' y θ h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp _) ?_
    change ((θ ≫ (Z.mapId ⟨op V⟩).inv.toNatTrans.app z') ≫
        (Z.map (𝟙 (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).toFunctor.map h ≫
        (Z.mapComp g.op.toLoc (𝟙 (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).inv.toNatTrans.app y) =
      (θ ≫ h) ≫ eqToHom _
    have n := (Z.mapId ⟨op V⟩).inv.toNatTrans.naturality h
    simp only [Cat.Hom.id_toFunctor, Functor.id_map] at n
    have e : (Z.mapId ⟨op V⟩).inv.toNatTrans.app ((Z.map g.op.toLoc).toFunctor.obj y) ≫
        (Z.mapComp g.op.toLoc (𝟙 (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ))).inv.toNatTrans.app y =
          eqToHom (by simp) := by
      rw [Pseudofunctor.whiskerLeft_mapId_inv_app]
      simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) (Cat.Hom.hom_inv_id_toNatTrans_app _ _)).trans ?_
      simp [Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
      exact congrArg (fun m => m.toNatTrans.app y)
        (Z.map₂_id (g.op.toLoc ≫ 𝟙 (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)))
    rw [Category.assoc θ, ← Category.assoc ((Z.mapId ⟨op V⟩).inv.toNatTrans.app z'), ← n,
      Category.assoc h, e]
    simp
  -- The object of the fibre product attached to a test point of the representing scheme.
  let x : ∀ {W : Scheme.{u}}, (W ⟶ d.base) → X.toSchPseudofunctor.obj ⟨op W⟩ :=
    fun a => (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj d.fiber
  let κ : ∀ {W : Scheme.{u}} (a : W ⟶ d.base),
      (⟨W, x a⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ d := fun a => ⟨a, 𝟙 _⟩
  let s : ∀ {W : Scheme.{u}}, (W ⟶ T) → (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ :=
    fun {W} w => show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩
  have hφ : ∀ (W : Scheme.{u}) (a : W ⟶ d.base),
      ∃ φ : (f.app ⟨op W⟩).toFunctor.obj (x a) ⟶ (t.app ⟨op W⟩).toFunctor.obj (s (a ≫ c₀)),
        (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor W).map φ ≫ lam (a ≫ c₀) =
          F.map (κ a) ≫ c := by
    intro W a
    obtain ⟨e, heb, he⟩ := StackBigFlatSite.factor_over Y.toSchPseudofunctor Y.isGroupoid
      (W := F.obj ⟨W, x a⟩) (Y := G.obj (pt (a ≫ c₀))) (F.map (κ a) ≫ c) (lam (a ≫ c₀)) (𝟙 W)
      ((Category.id_comp _).trans (hlam_base _))
    obtain ⟨φ, rfl⟩ := exists_ι_map_of_base_eq_id e heb
    exact ⟨φ, he⟩
  choose φ hφ using hφ
  have hgY : ∀ W : Scheme.{u}, IsGroupoid (Y.toSchPseudofunctor.obj ⟨op W⟩) := Y.isGroupoid
  let Φ : ∀ b : Scheme.{u}ᵒᵖ, (yoneda.obj d.base).obj b →
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b a =>
    have := hgY b.unop
    { fst := x (W := b.unop) a
      snd := s ((show b.unop ⟶ d.base from a) ≫ c₀)
      iso := asIso (φ b.unop a) }
  have hσ : ∀ {W : Scheme.{u}} {w w' : W ⟶ T} (σ : s w ⟶ s w'),
      (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor W).map
          ((t.app ⟨op W⟩).toFunctor.map σ) ≫ lam w' = lam w := by
    intro W w w' σ
    rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι t W σ]
    exact hlam _
  have hthinT : ∀ {W : Scheme.{u}} (p q : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩)
      (k l : p ⟶ q), k = l := by
    intro W p q k l
    let p' : ULift.{u + 1} (Discrete (W ⟶ T)) := p
    let q' : ULift.{u + 1} (Discrete (W ⟶ T)) := q
    exact Subsingleton.elim (α := p'.down ⟶ q'.down) k l
  -- The arrow to `d` determined by an object of the fibre product.
  have key : ∀ {W : Scheme.{u}} (z : X.toSchPseudofunctor.obj ⟨op W⟩) (a : W ⟶ d.base)
      (ψ : z ⟶ x a),
      F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor W).map ψ ≫ κ a) ≫ c =
        (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor W).map
          ((f.app ⟨op W⟩).toFunctor.map ψ ≫ φ _ a) ≫ lam (a ≫ c₀) := by
    intro W z a ψ
    have h₁ : F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor W).map ψ) =
        (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor W).map
          ((f.app ⟨op W⟩).toFunctor.map ψ) :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι f W ψ
    rw [F.map_comp, h₁, Category.assoc, ← hφ _ a, Functor.map_comp, Category.assoc]
  have hsurj : ∀ (b : Scheme.{u}ᵒᵖ)
      (P : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ∃ a, Nonempty (Φ b a ≅ P) := by
    intro b P
    obtain ⟨z, sP, χ⟩ := P
    let w : b.unop ⟶ T := (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from sP).down.as
    obtain ⟨δ, hδ⟩ := hex ⟨b.unop, z⟩
      ((Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor b.unop).map χ.hom ≫ lam w)
    let a : b.unop ⟶ d.base := δ.base
    have ha : a ≫ c₀ = w := by
      have h := congrArg (fun k => k.base) hδ
      change a ≫ c₀ = 𝟙 _ ≫ (lam w).base at h
      rw [hlam_base, Category.id_comp] at h
      exact h
    obtain ⟨e, heb, he⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
      (W := ⟨b.unop, z⟩) (Y := ⟨b.unop, x a⟩) δ (κ a) (𝟙 _) (Category.id_comp _)
    obtain ⟨ψ, rfl⟩ := exists_ι_map_of_base_eq_id e heb
    have hgX : IsGroupoid (X.toSchPseudofunctor.obj ⟨op b.unop⟩) := X.isGroupoid b.unop
    have hs : s (a ≫ c₀) = sP := by
      rw [ha]
      rfl
    have hψ : (f.app ⟨b⟩).toFunctor.map ψ ≫ φ _ a ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hs) =
        χ.hom := by
      have := hgY b.unop
      apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
        (F := Y.toSchPseudofunctor) b.unop).map_injective
      refine eq_of_comp_eq_of_base_eq Y.toSchPseudofunctor Y.isGroupoid _ _ (lam w) rfl ?_
      refine Eq.trans ?_ ((key z a ψ).symm.trans ((congrArg (fun k => F.map k ≫ c) he).trans hδ))
      rw [← Category.assoc ((f.app ⟨b⟩).toFunctor.map ψ), Functor.map_comp, Category.assoc]
      exact congrArg (_ ≫ ·) (hσ (w := a ≫ c₀) (w' := w) (eqToHom hs))
    refine ⟨a, ⟨CategoricalPullback.mkIso (asIso ψ).symm (eqToIso hs) ?_⟩⟩
    change (f.app ⟨b⟩).toFunctor.map (inv ψ) ≫ χ.hom =
      φ _ a ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hs)
    rw [← hψ, ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hmor : ∀ (b : Scheme.{u}ᵒᵖ) (a a' : b.unop ⟶ d.base) (m : Φ b a ⟶ Φ b a'),
      (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor b.unop).map m.fst ≫ κ a' = κ a := by
    intro b a a' m
    refine huniq _ _ _ ?_
    have hw : (f.app ⟨b⟩).toFunctor.map m.fst ≫ φ _ a' =
        φ _ a ≫ (t.app ⟨b⟩).toFunctor.map m.snd := m.w
    refine (key (x a) a' m.fst).trans (Eq.trans ?_ (hφ _ a))
    rw [hw, Functor.map_comp, Category.assoc, hσ]
  have hinj : ∀ (b : Scheme.{u}ᵒᵖ) (a a' : (yoneda.obj d.base).obj b),
      Nonempty (Φ b a ⟶ Φ b a') → a = a' := by
    rintro b a a' ⟨m⟩
    have h := congrArg (fun k => k.base) (hmor b a a' m)
    change 𝟙 _ ≫ (show b.unop ⟶ d.base from a') = (show b.unop ⟶ d.base from a) at h
    rw [Category.id_comp] at h
    exact h.symm
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ) (a : (yoneda.obj d.base).obj b),
      Subsingleton (Φ b a ⟶ Φ b a) := by
    intro b a
    have hfst : ∀ m : Φ b a ⟶ Φ b a, m.fst = 𝟙 _ := by
      intro m
      apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
        (F := X.toSchPseudofunctor) b.unop).map_injective
      refine eq_of_comp_eq_of_base_eq X.toSchPseudofunctor X.isGroupoid _ _
        (κ (W := b.unop) a) rfl ?_
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact hmor b a a m
    exact ⟨fun m n => CategoricalPullback.hom_ext ((hfst m).trans (hfst n).symm)
      (hthinT _ _ _ _)⟩
  have hres : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (a : (yoneda.obj d.base).obj b),
      Nonempty (Φ b' ((yoneda.obj d.base).map v a) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (Φ b a)) := by
    intro b b' v a
    let a₀ : b.unop ⟶ d.base := a
    obtain ⟨a', ⟨e⟩⟩ := hsurj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (Φ b a))
    suffices h : a' = v.unop ≫ a₀ by
      subst h
      exact ⟨e⟩
    let P := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (Φ b a)
    let r : (⟨b'.unop, P.fst⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨b.unop, x a₀⟩ :=
      ⟨v.unop, 𝟙 _⟩
    let rT : pt (v.unop ≫ a₀ ≫ c₀) ⟶ pt (a₀ ≫ c₀) := ⟨v.unop, 𝟙 _⟩
    have hP : F.map (r ≫ κ a₀) ≫ c =
        (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor b'.unop).map P.iso.hom ≫
          lam (v.unop ≫ a₀ ≫ c₀) := by
      have h₁ : F.map r = ⟨v.unop, (f.naturality v.unop.op.toLoc).hom.toNatTrans.app (x a₀)⟩ := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        simp [F, r, Pseudofunctor.CoGrothendieck.map]
      have h₂ : G.map rT =
          ⟨v.unop, (t.naturality v.unop.op.toLoc).hom.toNatTrans.app (s (a₀ ≫ c₀))⟩ := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        simp [G, rT, s, pt, Pseudofunctor.CoGrothendieck.map]
      have h₃ : P.iso.hom ≫ (t.naturality v.unop.op.toLoc).hom.toNatTrans.app (s (a₀ ≫ c₀)) =
          (f.naturality v.unop.op.toLoc).hom.toNatTrans.app (x a₀) ≫
            (Y.toSchPseudofunctor.map v.unop.op.toLoc).toFunctor.map (φ _ a₀) := by
        change ((f.naturality v.unop.op.toLoc).hom.toNatTrans.app (x a₀) ≫
            (Y.toSchPseudofunctor.map v.unop.op.toLoc).toFunctor.map (φ _ a₀) ≫
            (t.naturality v.unop.op.toLoc).inv.toNatTrans.app (s (a₀ ≫ c₀))) ≫
          (t.naturality v.unop.op.toLoc).hom.toNatTrans.app (s (a₀ ≫ c₀)) = _
        rw [Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
        exact congrArg (_ ≫ ·) (Category.comp_id _)
      have h₄ : F.map r ≫ (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor b.unop).map (φ _ a₀) =
          (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor b'.unop).map P.iso.hom ≫
            G.map rT := by
        rw [h₁, h₂]
        exact (compι _ _ _ _).trans ((congrArg (fun k => (⟨v.unop, k⟩ :
          (⟨b'.unop, _⟩ : Y.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨b.unop, _⟩)) h₃.symm).trans
            (ιcomp _ _ _ _).symm)
      calc F.map (r ≫ κ a₀) ≫ c = F.map r ≫ F.map (κ a₀) ≫ c := by
            rw [F.map_comp, Category.assoc]
        _ = F.map r ≫ (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor b.unop).map (φ _ a₀) ≫
            lam (a₀ ≫ c₀) := by rw [hφ _ a₀]
        _ = (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor b'.unop).map P.iso.hom ≫
            G.map rT ≫ lam (a₀ ≫ c₀) := by
              rw [← Category.assoc, h₄, Category.assoc]
        _ = _ := by rw [hlam]
    have hw : (f.app ⟨b'⟩).toFunctor.map e.hom.fst ≫ P.iso.hom =
        φ _ a' ≫ (t.app ⟨b'⟩).toFunctor.map e.hom.snd := e.hom.w
    have h : (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor b'.unop).map e.hom.fst ≫
        r ≫ κ a₀ = κ (W := b'.unop) a' := by
      refine huniq _ _ _ (Eq.trans ?_ (hφ _ a'))
      have h₁ : F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor b'.unop).map
          e.hom.fst) = (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor b'.unop).map
          ((f.app ⟨b'⟩).toFunctor.map e.hom.fst) :=
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι f b'.unop e.hom.fst
      rw [F.map_comp, Category.assoc, hP, h₁, ← Category.assoc, ← Functor.map_comp, hw,
        Functor.map_comp, Category.assoc, hσ]
    have hb := congrArg (fun k => k.base) h
    change 𝟙 _ ≫ v.unop ≫ a₀ = a' at hb
    rw [Category.id_comp] at hb
    exact hb.symm
  obtain ⟨R, e, he⟩ := spaceRep_of_pointClassification f t (yoneda.obj d.base)
    (Spaces.IsAlgebraicSpace.yoneda_obj d.base) (yoneda.map c₀) Φ hsurj hinj hthin hres
    (fun b a => rfl)
  exact ⟨R, e, he⟩

end HodgeAtoms.Stack
