module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.map_comp_iso_assoc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation
import StacksFrontier.AlgebraicGeometry.Gluing.AffineCompatible
import StacksFrontier.AlgebraicGeometry.Limits.ContainingRangeAtStep
public import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Decomposition step of the atlas-lifted essential surjectivity gluing lemma: with the
universal object `ξ` over the normalization scheme, the canonical identification `C` along a
morphism, defined from `hGobj` and `ξ`, is coherent under composition. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.glue_affine_coh_c"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_glue_affine_coh_c
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    (ξ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj
      ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩)
    (hGobj : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          (show b.unop ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op).obj ξ)
    (C : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G (op S1)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S1)))
          from ⟨⟨t ≫ m⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj
          ((G (op S2)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op S2)))
            from ⟨⟨m⟩⟩)))
    (hCform : ∀ {S1 S2 : Scheme.{u}} (t : S1 ⟶ S2)
      (m : S2 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      C t m = eqToIso (hGobj (op S1) (t ≫ m)) ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          (show S2 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op t.op
          (show S1 ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op rfl).app
          ξ ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).mapIso
          (eqToIso (hGobj (op S2) m).symm)) :
    ∀ {R1 R2 R3 : Scheme.{u}} (r : R1 ⟶ R2) (t : R2 ⟶ R3)
      (m : R3 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      eqToIso (congrArg (fun v : R1 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op R1)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R1)))
            from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc r t m)) ≪≫ C r (t ≫ m) ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).mapIso (C t m) =
      C (r ≫ t) m ≪≫
        (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          t.op r.op (r ≫ t).op rfl).app
          ((G (op R3)).obj (show ULift.{u + 1}
            (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R3)))
            from ⟨⟨m⟩⟩)) := by
  intro R₁ R₂ R₃ r t m
  rw [hCform r (t ≫ m), hCform t m, hCform (r ≫ t) m]
  set Fr := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op with hFr
  set Ft := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op with hFt
  set Fm := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
    (show R₃ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op with hFm
  set Frt := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (r ≫ t).op with hFrt
  set eAssoc := eqToIso (congrArg (fun v : R₁ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
      (G (op R₁)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₁)))
        from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc r t m)) with heAssoc
  set eR := eqToIso (hGobj (op R₁) (r ≫ (t ≫ m))) with heR
  set eT := eqToIso (hGobj (op R₂) (t ≫ m)) with heT
  set eRT := eqToIso (hGobj (op R₁) ((r ≫ t) ≫ m)) with heRT
  set eM := eqToIso (hGobj (op R₃) m) with heM
  set A2iso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    (show R₂ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op r.op
    (show R₁ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from r ≫ (t ≫ m)).op rfl).app ξ) with hA2iso
  set M2iso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    (show R₃ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op t.op
    (show R₂ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op rfl).app ξ) with hM2iso
  set M3iso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    (show R₃ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op (r ≫ t).op
    (show R₁ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from (r ≫ t) ≫ m).op rfl).app ξ) with hM3iso
  set A1iso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    (show R₂ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op r.op
    (show R₁ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from (r ≫ t) ≫ m).op
    (congrArg Opposite.op (CategoryTheory.Category.assoc r t m)).symm).app ξ) with hA1iso
  set Eiso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    t.op r.op (r ≫ t).op rfl).app
      ((G (op R₃)).obj (show ULift.{u + 1}
        (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₃)))
        from ⟨⟨m⟩⟩))) with hEiso
  set E'iso := ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
    t.op r.op (r ≫ t).op rfl).app (Fm.obj ξ)) with hE'iso
  set eqCast := eqToHom (congrArg
    (fun uu => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p uu).obj ξ)
    (congrArg Opposite.op (CategoryTheory.Category.assoc r t m))) with heqCast
  have hEqTrans : ∀ {D : Type (u + 1)} [Category.{u} D] {A B C₁ C₂ : D}
      (p : A = B) (q : B = C₁) (r : A = C₂) (s : C₂ = C₁),
      eqToHom p ≫ eqToHom q = eqToHom r ≫ eqToHom s := by
    intro D _ A B C₁ C₂ p q r s
    rw [eqToHom_trans, eqToHom_trans]
  have hCancelGen : ∀ {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E]
      (F : D ⥤ E) {A B : D} (h : A = B),
      F.map (eqToHom h.symm) ≫ F.map (eqToHom h) = 𝟙 (F.obj B) := by
    intro D E _ _ F A B h
    rw [eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_refl]
  have hcast : ∀ {X₀ X₁ X₂ : Scheme.{u}ᵒᵖ} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
      (fg₁ fg₂ : X₀ ⟶ X₂) (e : fg₁ = fg₂) (h₁ : f ≫ g = fg₁) (h₂ : f ≫ g = fg₂)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj (.mk X₀)),
      eqToHom (congrArg (fun uu : X₀ ⟶ X₂ =>
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p uu).obj w) e) ≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          f g fg₂ h₂).app w).hom =
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
          f g fg₁ h₁).app w).hom := by
    intro X₀ X₁ X₂ f g fg₁ fg₂ e h₁ h₂ w
    subst e
    simp
  have hcancel : Fr.map eT.symm.hom ≫ Fr.map eT.hom = 𝟙 _ :=
    hCancelGen Fr (hGobj (op R₂) (t ≫ m))
  have houter : eAssoc.hom ≫ eR.hom = eRT.hom ≫ eqCast :=
    hEqTrans (congrArg (fun v : R₁ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        (G (op R₁)).obj (show ULift.{u + 1}
          (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op R₁)))
          from ⟨⟨v⟩⟩)) (CategoryTheory.Category.assoc r t m))
      (hGobj (op R₁) (r ≫ (t ≫ m))) (hGobj (op R₁) ((r ≫ t) ≫ m))
      (congrArg (fun uu => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p uu).obj ξ)
        (congrArg Opposite.op (CategoryTheory.Category.assoc r t m)))
  have hcastA : eqCast ≫ A2iso.hom = A1iso.hom :=
    hcast (show R₂ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op r.op
      (show R₁ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from (r ≫ t) ≫ m).op
      (show R₁ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from r ≫ (t ≫ m)).op
      (congrArg Opposite.op (CategoryTheory.Category.assoc r t m))
      (congrArg Opposite.op (CategoryTheory.Category.assoc r t m)).symm rfl ξ
  have hassoc : A1iso.hom ≫ Fr.map M2iso.hom = M3iso.hom ≫ E'iso.hom :=
    HodgeAtoms.Stack.twoFiberProduct_mapCompIso_assoc.{u, u + 1, u, u + 1} νproj.left p
      (show R₃ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op t.op r.op
      (show R₂ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from t ≫ m).op (r ≫ t).op
      (show R₁ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from (r ≫ t) ≫ m).op rfl rfl
      (congrArg Opposite.op (CategoryTheory.Category.assoc r t m)).symm rfl ξ
  have hnat : Frt.map eM.symm.hom ≫ Eiso.hom =
      E'iso.hom ≫ Fr.map (Ft.map eM.symm.hom) :=
    (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
      t.op r.op (r ≫ t).op rfl).hom.naturality eM.symm.hom
  apply Iso.ext
  show eAssoc.hom ≫ ((eR.hom ≫ A2iso.hom ≫ Fr.map eT.symm.hom) ≫
        Fr.map (eT.hom ≫ M2iso.hom ≫ Ft.map eM.symm.hom)) =
      (eRT.hom ≫ M3iso.hom ≫ Frt.map eM.symm.hom) ≫ Eiso.hom
  erw [Functor.map_comp]
  erw [Functor.map_comp]
  erw [Category.assoc eR.hom (A2iso.hom ≫ Fr.map eT.symm.hom) _]
  erw [Category.assoc A2iso.hom (Fr.map eT.symm.hom) _]
  erw [← Category.assoc (Fr.map eT.symm.hom) (Fr.map eT.hom) _]
  erw [hcancel]
  erw [Category.id_comp (Fr.map M2iso.hom ≫ Fr.map (Ft.map eM.symm.hom))]
  erw [← Category.assoc eAssoc.hom eR.hom _]
  erw [houter]
  erw [Category.assoc eRT.hom eqCast _]
  erw [← Category.assoc eqCast A2iso.hom _]
  erw [hcastA]
  erw [← Category.assoc A1iso.hom (Fr.map M2iso.hom) _]
  erw [hassoc]
  erw [Category.assoc M3iso.hom E'iso.hom _]
  erw [Category.assoc eRT.hom (M3iso.hom ≫ Frt.map eM.symm.hom) Eiso.hom]
  erw [Category.assoc M3iso.hom (Frt.map eM.symm.hom) Eiso.hom]
  erw [hnat]

end HodgeAtoms.Stack.IntegralSubstack
