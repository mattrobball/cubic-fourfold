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

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
  AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Descent of the isomorphism along a smooth surjective cover: if `q : Z ⟶ T` is smooth and
surjective, `xT : T ⟶ U^ν` and `mZ : Z ⟶ U^ν` satisfy `q ≫ xT = mZ`, `y` is a point of
`S ×_W h_U` over `T`, and `φ` is an isomorphism over `Z` between the image of `mZ` under the
forward functor and the pullback of `y` along `q`, compatible along `q` in the sense that its
two pullbacks to every scheme over `Z` over `T` agree (after the canonical identifications
from `hGobj` and the composition comparisons of the 2-fibre product), then `φ` descends along
`q` and the image of `xT` under the forward functor is isomorphic to `y` over `T`.
This is sheaf descent for morphisms in a stack (Stacks Project Tag 026F) applied to the
2-fibre product, which is a stack with sheaf morphism presheaves (Tag 026G), along the
single smooth surjective morphism `q`, a smooth covering (Tag 021Z) hence an fppf covering
(Tag 021N); stacks over a scheme here are fppf stacks. For `q` the identity the descended
isomorphism is `φ` itself. Tag 0GMJ is background only for the parent's normalization
hypotheses, not for this descent statement. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_descend_iso"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_descend_iso
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (hbU : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      (W.W.toStackOver X).str ((p.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ bU)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (hV : Stacks.AlgebraicGeometry.IsAlgebraicSpace B _ hS V)
    (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (hpleft : pHom.left = p)
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    (hFsnd : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
        (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            (StackOver.twoFibreProduct νproj pHom)).obj
            ((F T).obj (Discrete.mk v)).val).fiber :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj
            ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              (StackOver.twoFibreProduct νproj pHom)).obj
              ((F T).obj (Discrete.mk v)).val).base).left.obj⟩).snd.down.as =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U))
            ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans
              ((F T).obj (Discrete.mk v)).property).symm)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
              ((eIso.hom.app (op T) v) ≫
                Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS
                  (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)))
    (hFnat : ∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) ≅
          (F T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k)))
    (G : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨b⟩)
    (hGsnd : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b
        (((G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).snd) =
          x ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin)
    (hGnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'), Nonempty
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map u.toLoc).toFunctor ⋙ G b' ≅
        G b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p u))
    (hGobj : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin),
      (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
          (show b.unop ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from x).op).obj
          (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))))

    {T Z : Scheme.{u}} (q : Z ⟶ T) (hqsm : Smooth q) (hqsurj : Surjective q)
    (xT : T ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (mZ : Z ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin) (hm : q ≫ xT = mZ)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (φ : (G (op Z)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op Z))) from ⟨⟨mZ⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).obj y)
    (hcompat : ∀ {W : Scheme.{u}} (f g : W ⟶ Z) (hfgq : f ≫ q = g ≫ q) (hfgm : f ≫ mZ = g ≫ mZ),
      (eqToIso (hGobj (op W) (f ≫ mZ)) ≪≫
          (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (show Z ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from mZ).op f.op
            (show W ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from f ≫ mZ).op rfl).app
            (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).mapIso
            (eqToIso (hGobj (op Z) mZ).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).map
            φ.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p q.op f.op
            (f ≫ q).op rfl).app y).inv =
        eqToHom (congrArg (fun t : W ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op W)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W)))
              from ⟨⟨t⟩⟩)) hfgm) ≫
          (eqToIso (hGobj (op W) (g ≫ mZ)) ≪≫
            (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              (show Z ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from mZ).op g.op
              (show W ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from g ≫ mZ).op rfl).app
              (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))) ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).mapIso
              (eqToIso (hGobj (op Z) mZ).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).map
            φ.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p q.op g.op
            (g ≫ q).op rfl).app y).inv ≫
          eqToHom (congrArg (fun t : W ⟶ T =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj y)
            hfgq).symm) :
    Nonempty ((G (op T)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op T))) from ⟨⟨xT⟩⟩) ≅ y) := by
  classical
  have leadGlue {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)
      (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u,u+1}) [P.IsPrestack J]
      {N T Z : C} (M : P.obj (.mk (op N))) (Y : P.obj (.mk (op T)))
      (q : Z ⟶ T) (x : T ⟶ N) (m : Z ⟶ N) (hm : q ≫ x = m)
      (hcov : Sieve.generate (Presieve.singleton q) ∈ J T)
      (δ : (P.map m.op.toLoc).toFunctor.obj M ⟶ (P.map q.op.toLoc).toFunctor.obj Y)
      (hc : ∀ {W : C} (f g : W ⟶ Z) (hq : f ≫ q = g ≫ q) (hm' : f ≫ m = g ≫ m),
        pullHom δ f (f ≫ m) (f ≫ q) rfl rfl =
          eqToHom (congrArg (fun t : W ⟶ N => (P.map t.op.toLoc).toFunctor.obj M) hm') ≫
          pullHom δ g (g ≫ m) (g ≫ q) rfl rfl ≫
          eqToHom (congrArg (fun t : W ⟶ T => (P.map t.op.toLoc).toFunctor.obj Y) hq.symm)) :
      Nonempty ((P.map x.op.toLoc).toFunctor.obj M ⟶ Y) := by
    classical
    have transport {W : C} (f : W ⟶ Z) (a : W ⟶ N) (b : W ⟶ T)
        (ha : f ≫ m = a) (hb : f ≫ q = b) :
        pullHom δ f a b ha hb =
          eqToHom (congrArg (fun t : W ⟶ N => (P.map t.op.toLoc).toFunctor.obj M) ha.symm) ≫
          pullHom δ f (f ≫ m) (f ≫ q) rfl rfl ≫
          eqToHom (congrArg (fun t : W ⟶ T => (P.map t.op.toLoc).toFunctor.obj Y) hb) := by
      subst a b
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have indep {W : C} (f g : W ⟶ Z) (a : W ⟶ N) (b : W ⟶ T)
        (fa : f ≫ m = a) (fb : f ≫ q = b) (ga : g ≫ m = a) (gb : g ≫ q = b) :
        pullHom δ f a b fa fb = pullHom δ g a b ga gb := by
      rw [transport f a b fa fb, transport g a b ga gb, hc f g (fb.trans gb.symm) (fa.trans ga.symm)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have lift {W : C} (a : W ⟶ T) (ha : Sieve.generate (Presieve.singleton q) a) :
        ∃ l : W ⟶ Z, l ≫ q = a := by
      obtain ⟨_, l, _, h, hl⟩ := ha
      cases h
      exact ⟨l, hl⟩
    let s : ∀ ⦃W : C⦄ (a : W ⟶ T) (u : W ⟶ N) (v : W ⟶ T), a ≫ x = u → a ≫ 𝟙 T = v →
        Sieve.generate (Presieve.singleton q) a →
        ((P.map u.op.toLoc).toFunctor.obj M ⟶ (P.map v.op.toLoc).toFunctor.obj Y) :=
      fun W a u v hu hv ha => pullHom δ (lift a ha).choose u v
        (by rw [← hm, ← Category.assoc, (lift a ha).choose_spec, hu])
        (by rw [(lift a ha).choose_spec, ← hv, Category.comp_id])
    refine ⟨Pseudofunctor.IsPrestack.glue (F := P) (M₁ := M) (M₂ := Y) (f₁ := x)
      (f₂ := 𝟙 T) hcov s ?_ ≫ (Cat.Hom.toNatIso (P.mapId (.mk (op T)))).hom.app Y⟩
    intro W a u v hu hv ha W' b a' u' v' hu' hv' ha' e
    dsimp only [s]
    rw [pullHom_pullHom]
    apply indep
  have : Smooth q := hqsm
  have : Surjective q := hqsurj
  have probeGF : ∀ T₀ : Scheme.{u}, IsGroupoid (S.X.toSchPseudofunctor.obj ⟨op T₀⟩) := by
    intro T₀
    infer_instance
  have probeGG : ∀ T₀ : Scheme.{u}, IsGroupoid ((schemeStack U).toSchPseudofunctor.obj ⟨op T₀⟩) := by
    intro T₀
    infer_instance
  have hstack : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsStack
      Scheme.fppfTopology :=
    TauCeti.Stack.twoFiberProduct.isStack νproj.left p
  have hpre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack
      Scheme.fppfTopology := hstack.toIsPrestack
  have hcov : Sieve.generate (Presieve.singleton q) ∈ Scheme.fppfTopology T := by
    have hR_mem : Presieve.singleton q ∈ Scheme.fppfPrecoverage T := by
      refine ⟨?_, ?_⟩
      · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro t
        obtain ⟨w, hw⟩ := q.surjective t
        exact ⟨Z, q, Presieve.singleton_self q, w, hw⟩
      · intro Z₀ g hg; cases hg; exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hR_mem
  let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p
  let M :=
          (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj
            (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩)))
  let δ := (eqToIso (hGobj (op Z) mZ)).inv ≫ φ.hom
  have hh := leadGlue Scheme.fppfTopology P M y q xT mZ hm hcov δ
  have step : Nonempty ((P.map xT.op.toLoc).toFunctor.obj M ⟶ y) := by
    apply hh
    intro W f g hq he
    have H := hcompat f g hq he
    apply (cancel_epi (eqToIso (hGobj (op W) (f ≫ mZ))).hom).mp
    simp only [pullHom, δ, CategoryTheory.Functor.map_comp, Iso.trans_hom,
      CategoryTheory.Functor.mapIso_hom, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc] at H ⊢
    erw [P.mapComp'_eq_mapComp mZ.op.toLoc f.op.toLoc,
      P.mapComp'_eq_mapComp q.op.toLoc f.op.toLoc,
      P.mapComp'_eq_mapComp mZ.op.toLoc g.op.toLoc,
      P.mapComp'_eq_mapComp q.op.toLoc g.op.toLoc]
    exact H
  let m := (eqToIso (hGobj (op T) xT)).hom ≫ Classical.choice step
  have hgroup : IsGroupoid ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩) :=
    HodgeAtoms.Stack.twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1} νproj.left p probeGF probeGG T
  have : IsIso m := hgroup.all_isIso m
  exact ⟨asIso m⟩
end HodgeAtoms.Stack.IntegralSubstack
