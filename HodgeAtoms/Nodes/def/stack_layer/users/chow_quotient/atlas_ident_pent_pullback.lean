module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The compatibility over `W` of two atlas identifications (the pentagon equation) holds for
their transports along `f` exactly when the two sides of the original equation agree after
pullback along `f`. -/
@[blueprint "atlas_ident_pent_pullback"]
theorem atlasIdent_pent_pullback
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (S : StackOver (Spec (CommRingCat.of K))) (νproj : StackOver.Hom S (W.W.toStackOver X))
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    (hGnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'), Nonempty
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map u.toLoc).toFunctor ⋙ G b' ≅
        G b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p u))
    (A : SmoothAtlas S.X.toSchPseudofunctor)
    {M M' : Scheme.{u}} (f : M' ⟶ M) (x y : M ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin) (a₁ a₂ : M ⟶ A.U)
    (γ₁ : ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst ≅ ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₁⟩⟩)))
    (γ₂ : ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).fst ≅ ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₂⟩⟩)))
    (θ : ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₁⟩⟩)) ⟶ ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₂⟩⟩)))
    (s : ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).snd ⟶ ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd)
    (γ₁' : ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).fst ≅ ((A.map.app (.mk (op M'))).toFunctor.obj (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a₁⟩⟩)))
    (γ₂' : ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ y⟩⟩)).fst ≅ ((A.map.app (.mk (op M'))).toFunctor.obj (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a₂⟩⟩)))
    (θ' : ((A.map.app (.mk (op M'))).toFunctor.obj (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a₁⟩⟩)) ⟶ ((A.map.app (.mk (op M'))).toFunctor.obj (show ULift.{u + 1} (Discrete (M' ⟶ A.U)) from ⟨⟨f ≫ a₂⟩⟩)))
    (s' : ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).snd ⟶ ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ y⟩⟩)).snd)
    (h₁ : γ₁'.hom =
      ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst ≫
        (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ₁.hom ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₁⟩⟩)).inv)
    (h₂ : γ₂'.hom =
      ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom.fst ≫
        (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ₂.hom ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₂⟩⟩)).inv)
    (hθ : θ' =
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₁⟩⟩)).hom ≫
        (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map θ ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₂⟩⟩)).inv) :
    (νproj.left.app (.mk (op M'))).toFunctor.map (γ₁'.hom ≫ θ' ≫ γ₂'.inv) ≫ ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ y⟩⟩)).iso.hom =
        ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).iso.hom ≫ (p.app (.mk (op M'))).toFunctor.map s' ↔
      ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((νproj.left.app (.mk (op M))).toFunctor.map (γ₁.hom ≫ θ ≫ γ₂.inv) ≫ ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).iso.hom) =
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).iso.hom ≫ (p.app (.mk (op M))).toFunctor.map s) := by
  have hw_x := ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.w
  have hw_y_inv := ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.w
  have hmap_x : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).obj ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩))).iso.hom) =
      (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).iso.hom) ≫
        (p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).snd) :=
    TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} _ _ _ _
  have hmap_y : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).obj ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩))).iso.hom) =
      (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).iso.hom) ≫
        (p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) :=
    TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} _ _ _ _
  have hνcomp : (νproj.left.app (.mk (op M'))).toFunctor.map ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (γ₁.hom ≫ θ ≫ γ₂.inv)) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).fst) =
      (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((νproj.left.app (.mk (op M))).toFunctor.map (γ₁.hom ≫ θ ≫ γ₂.inv)) :=
    (νproj.left.naturality f.op.toLoc).hom.toNatTrans.naturality _
  have hνcomp2 : (νproj.left.app (.mk (op M'))).toFunctor.map ((S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (γ₁.hom ≫ θ ≫ γ₂.inv)) =
      (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((νproj.left.app (.mk (op M))).toFunctor.map (γ₁.hom ≫ θ ≫ γ₂.inv)) ≫
        (νproj.left.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).fst) := by
    have h := congrArg (· ≫ (νproj.left.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).fst)) hνcomp
    erw [Category.assoc, Category.assoc, CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id] at h
    exact h
  have hpcomp : (p.app (.mk (op M'))).toFunctor.map (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.map s) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) =
      (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).snd) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((p.app (.mk (op M))).toFunctor.map s) :=
    (p.naturality f.op.toLoc).hom.toNatTrans.naturality s
  have hs' : s' = ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.snd ≫
        ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.map s ≫
        ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd := by
    haveI : Subsingleton (((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).snd ⟶ ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ y⟩⟩)).snd) :=
      inferInstanceAs (Subsingleton ((show ULift.{u + 1} (Discrete ((yoneda.obj U).obj (op M'))) from ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).snd).down ⟶
        (show ULift.{u + 1} (Discrete ((yoneda.obj U).obj (op M'))) from ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ y⟩⟩)).snd).down))
    exact Subsingleton.elim _ _
  have hηy_fst : ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom.fst ≫
        ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.fst = 𝟙 _ := by
    have h := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom_inv_id
    erw [TauCeti.Stack.twoFiberProduct.comp_fst', TauCeti.Stack.twoFiberProduct.id_fst'] at h
    exact h
  have hγ₂inv : γ₂'.inv =
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₂⟩⟩)).hom ≫
        (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ₂.inv ≫
        ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.fst := by
    have key : γ₂'.hom ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a₂⟩⟩)).hom ≫
          (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map γ₂.inv ≫
          ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.fst = 𝟙 _ := by
      erw [h₂]
      repeat erw [Category.assoc]
      erw [Iso.inv_hom_id_assoc]
      erw [← CategoryTheory.Functor.map_comp_assoc]
      erw [Iso.hom_inv_id]
      erw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
      erw [hηy_fst]
      exact rfl
    haveI : CategoryTheory.IsIso γ₂'.hom := CategoryTheory.Iso.isIso_hom γ₂'
    exact (CategoryTheory.IsIso.Iso.inv_hom γ₂').symm.trans (CategoryTheory.IsIso.eq_inv_of_hom_inv_id key).symm
  have hEqX : (νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).iso.hom) =
      ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).iso.hom ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.snd) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).snd) := by
    have h := congrArg (· ≫ (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).snd)) hw_x
    erw [hmap_x] at h
    repeat erw [Category.assoc] at h
    erw [CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id] at h
    exact h
  have hL : (νproj.left.app (.mk (op M'))).toFunctor.map (γ₁'.hom ≫ θ' ≫ γ₂'.inv) ≫ ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ y⟩⟩)).iso.hom =
      ((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst)) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((νproj.left.app (.mk (op M))).toFunctor.map (γ₁.hom ≫ θ ≫ γ₂.inv) ≫ ((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).iso.hom) ≫
        ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
          (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd)) := by
    rw [h₁, hθ, hγ₂inv]
    repeat erw [Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [← CategoryTheory.Functor.map_comp_assoc]
    erw [← CategoryTheory.Functor.map_comp_assoc]
    erw [Category.assoc γ₁.hom θ γ₂.inv]
    erw [CategoryTheory.Functor.map_comp]
    erw [CategoryTheory.Functor.map_comp]
    erw [reassoc_of% hνcomp2]
    repeat erw [Category.assoc]
    erw [hw_y_inv]
    erw [hmap_y]
    repeat erw [Category.assoc]
    erw [CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    erw [CategoryTheory.Functor.map_comp ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor ((νproj.left.app (.mk (op M))).toFunctor.map (γ₁.hom ≫ θ ≫ γ₂.inv)) (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).iso.hom)]
    repeat erw [Category.assoc]
    exact rfl
  have hR : ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).iso.hom ≫ (p.app (.mk (op M'))).toFunctor.map s' =
      ((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst)) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).iso.hom ≫ (p.app (.mk (op M))).toFunctor.map s) ≫
        ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
          (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd)) := by
    rw [hs']
    erw [CategoryTheory.Functor.map_comp]
    erw [CategoryTheory.Functor.map_comp]
    erw [CategoryTheory.Functor.map_comp]
    repeat erw [Category.assoc]
    have hEqXs : (((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).iso.hom)) ≫
        (((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((p.app (.mk (op M))).toFunctor.map s) ≫
        (p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd))) =
        (((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨f ≫ x⟩⟩)).iso.hom ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.snd) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).snd)) ≫
        (((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((p.app (.mk (op M))).toFunctor.map s) ≫
        (p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd)) :=
      congrArg (· ≫ (((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((p.app (.mk (op M))).toFunctor.map s) ≫
        (p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd))) hEqX
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hEqXs
    erw [hEqXs]
    have hps : ((p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).snd) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((p.app (.mk (op M))).toFunctor.map s)) ≫
        ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd)) =
        ((p.app (.mk (op M'))).toFunctor.map (((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.map s) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd)) ≫
        ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd)) :=
      congrArg (· ≫ ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd))) hpcomp.symm
    erw [Category.assoc, Category.assoc] at hps
    erw [hps]
    erw [CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
    exact rfl
  have hηx_fst_inv_hom : ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).inv.fst ≫
        ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst = 𝟙 _ := by
    have h := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).inv_hom_id
    erw [TauCeti.Stack.twoFiberProduct.comp_fst', TauCeti.Stack.twoFiberProduct.id_fst'] at h
    exact h
  have hηy_snd_inv_hom : ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd ≫
        ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom.snd = 𝟙 _ := by
    have h := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd ((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv_hom_id
    erw [TauCeti.Stack.twoFiberProduct.comp_snd'] at h
    exact h
  haveI : Epi ((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
      (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst)) := ⟨by
    intro Z g h hg
    have hainv : ((νproj.left.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        (νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).inv.fst)) ≫
        ((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst)) = 𝟙 _ := by
      repeat erw [Category.assoc]
      erw [← CategoryTheory.Functor.map_comp_assoc]
      erw [hηx_fst_inv_hom]
      erw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
      erw [CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app]
    have h2 := congrArg (((νproj.left.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        (νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).inv.fst)) ≫ ·) hg
    erw [← Category.assoc ((νproj.left.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        (νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).inv.fst))
        ((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst)) g,
      ← Category.assoc ((νproj.left.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst) ≫
        (νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).inv.fst))
        ((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫
        (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst)) h,
      hainv, Category.id_comp, Category.id_comp] at h2
    exact h2⟩
  haveI : Mono ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
      (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd)) := ⟨by
    intro Z g h hg
    have hbinv : ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd)) ≫
        ((p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom.snd) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd)) = 𝟙 _ := by
      repeat erw [Category.assoc]
      erw [← CategoryTheory.Functor.map_comp_assoc]
      erw [hηy_snd_inv_hom]
      erw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
      erw [CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app]
    have h2 := congrArg (· ≫ ((p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom.snd) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd))) hg
    erw [Category.assoc g ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd))
        ((p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom.snd) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd)),
      Category.assoc h ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫
        (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd))
        ((p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).hom.snd) ≫
        (p.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd)),
      hbinv, Category.comp_id, Category.comp_id] at h2
    exact h2⟩
  rw [hL, hR]
  constructor
  · intro h
    exact (cancel_mono ((p.naturality f.op.toLoc).inv.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).snd) ≫ (p.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨y⟩⟩)).inv.snd))).mp
      ((cancel_epi ((νproj.left.app (.mk (op M'))).toFunctor.map (((Classical.choice (hGnat f.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).hom.fst) ≫ (νproj.left.naturality f.op.toLoc).hom.toNatTrans.app (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨x⟩⟩)).fst))).mp h)
  · intro h
    rw [h]

end HodgeAtoms.Stack.IntegralSubstack
