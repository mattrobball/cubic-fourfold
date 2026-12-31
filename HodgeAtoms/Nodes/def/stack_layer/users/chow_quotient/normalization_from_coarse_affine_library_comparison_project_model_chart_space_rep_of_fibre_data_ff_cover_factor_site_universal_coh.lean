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
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ff_cover_factor_site_site
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory


/-- Coherence of the universal atlas identifications: with the context, the atlas chart
`(q, τ, α', β', hφeq)`, a site scheme `Z0` with its classifying morphism `r0 : T' ⟶ Z0`, a
site scheme `Z` over `Z0` with universal identifications `γ1 γ2 s` compatible over `W`, a
tuple `γ1T' γ2T' sT'` over `T'` heterogeneously matching `α' β'` and the second component
of the pullback of `φ`, a smooth cover `c : M' ⟶ T'` and a morphism `r : M' ⟶ Z` pulling
the universal tuple back to the pullback of the `T'` tuple, the first component of the
pullback of `φ` along `c ≫ q`, read through the naturality isomorphisms for `G` at
`c ≫ q`, is heterogeneously equal to the first component of the pullback along `r` of the
morphism over `Z` built from `γ1`, the universal atlas isomorphism and `γ2` inverse. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ff_cover_factor_site_universal_coh"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ff_cover_factor_site_universal_coh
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

    (hEssSurj : ∀ b : Scheme.{u}ᵒᵖ, (G b).EssSurj)
    (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
    (π : EtalePresentation R.space) (hAU : B.Contains A.U) (hπU : B.Contains π.U) :
    ∀ (b : Scheme.{u}ᵒᵖ) (x y : b.unop ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ : (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) ⟶ (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩))
      (T' : Scheme.{u}) (q : T' ⟶ b.unop) (τ : T' ⟶ π.U)
      (α' : ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).fst ≅
        (A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨(((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).fst.down.as)⟩⟩))
      (β' : ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ y⟩⟩)).fst ≅
        (A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨(((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).snd.down.as)⟩⟩)),
      (((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).map φ ≫ ((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv).fst =
        α'.hom ≫ (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ β'.inv →
    ∀ (Z0 : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
        (zπ0 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ π.U)
        (x00 y00 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
        (u00 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ U),
        x00 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = u00 → y00 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = u00 →
        ∀ (r0 : T' ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0)),
          r0 ≫ zπ0 = τ → r0 ≫ x00 = q ≫ x → r0 ≫ y00 = q ≫ y →
        ∀ (Z : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
          (w : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0))
          (γ1 : (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).fst ≅ ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.obj (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).fst.down.as⟩⟩)))
          (γ2 : (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst ≅ ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.obj (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).snd.down.as⟩⟩)))
          (s : (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).snd ⟶ (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).snd)
          (pent : ((νproj.left.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.map (γ1.hom ≫ ((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).iso.hom ≫ γ2.inv)) ≫ ((((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).iso).hom = ((((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).iso).hom ≫ ((p.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.map s))
          (γ1T' : (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ x00⟩⟩))).fst ≅ ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨((((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') (τ)⟩⟩)))).fst.down.as⟩⟩)))
          (γ2T' : (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ y00⟩⟩))).fst ≅ ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨((((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') (τ)⟩⟩)))).snd.down.as⟩⟩)))
          (sT' : (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ x00⟩⟩))).snd ⟶ (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ y00⟩⟩))).snd)
          (pentT' : ((νproj.left.app (.mk (op T'))).toFunctor.map (γ1T'.hom ≫ ((((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') (τ)⟩⟩)))).iso.hom ≫ γ2T'.inv)) ≫ ((((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ y00⟩⟩))).iso).hom = ((((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ x00⟩⟩))).iso).hom ≫ ((p.app (.mk (op T'))).toFunctor.map sT'))
          (M' : Scheme.{u}) (c : M' ⟶ T') (r : M' ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)),
          r ≫ w = c ≫ r0 → r ≫ (w ≫ zπ0) = c ≫ τ →
          r ≫ (w ≫ x00) = (c ≫ q) ≫ x → r ≫ (w ≫ y00) = (c ≫ q) ≫ y →
          HEq γ1T'.hom α'.hom → HEq γ2T'.hom β'.hom → HEq sT' ((((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).map φ ≫ ((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv)).snd →
          HEq ((((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ x00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map γ1T'.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality c.op.toLoc)).app (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨((((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') (τ)⟩⟩)))).fst.down.as⟩⟩)).inv) ((((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map γ1.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality r.op.toLoc)).app (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).fst.down.as⟩⟩)).inv) →
          HEq ((((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ y00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map γ2T'.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality c.op.toLoc)).app (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨((((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') (τ)⟩⟩)))).snd.down.as⟩⟩)).inv) ((((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map γ2.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality r.op.toLoc)).app (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).snd.down.as⟩⟩)).inv) →
          HEq ((((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ x00⟩⟩))).hom.snd ≫ (((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.map sT') ≫ (((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ y00⟩⟩))).inv.snd) ((((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).hom.snd ≫ (((schemeStack U).toSchPseudofunctor.map r.op.toLoc).toFunctor.map s) ≫ (((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).inv.snd) →
        HEq ((((Classical.choice (hGnat (c ≫ q).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (c ≫ q).op).map φ ≫ ((Classical.choice (hGnat (c ≫ q).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv)).fst ((((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map (⟨γ1.hom ≫ ((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).iso.hom ≫ γ2.inv, s, pent⟩ : ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩)) ⟶ ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))) ≫ ((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩)).inv)).fst := by
  intro b x y φ T' q τ α' β' hφeq Z0 zπ0 x00 y00 u00 hx00 hy00 r0 hr0τ hr0x hr0y
    Z w γ1 γ2 s pent γ1T' γ2T' sT' pentT' M' c r hrw hrτ hrx hry hγ1T' hγ2T' hsT'
    hγ1M hγ2M hsM
  -- Uniqueness of arrows over `M'` between the two `G`-images, proved after
  -- restriction to the affine cover of `M'` via the affine-unique sibling.
  have huniq : ∀ ψ₁ ψ₂ : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩), ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂
    have hpre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack Scheme.fppfTopology := by
      have : S.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := S.X.isStack
      have : (schemeStack U).toSchPseudofunctor.IsStack Scheme.fppfTopology :=
        (schemeStack U).isStack
      have : W.W.toStack.toSchPseudofunctor.IsStack Scheme.fppfTopology :=
        W.W.toStack.isStack
      exact TauCeti.Stack.twoFiberProduct.isPrestack νproj.left p
    have hcover : Sieve.ofArrows M'.affineCover.X M'.affineCover.f ∈
        Scheme.fppfTopology M' := by
      obtain ⟨hsurj, hopen⟩ :=
        (Scheme.ofArrows_mem_precoverage_iff
          (P := (@IsOpenImmersion : MorphismProperty Scheme.{u}))).mp
          M'.affineCover.mem₀
      have hsmCov : Presieve.ofArrows M'.affineCover.X M'.affineCover.f ∈
          Scheme.precoverage (@Smooth : MorphismProperty Scheme.{u}) M' :=
        (Scheme.ofArrows_mem_precoverage_iff
          (P := (@Smooth : MorphismProperty Scheme.{u}))).mpr
          ⟨hsurj, fun i => by
            haveI : AlgebraicGeometry.IsOpenImmersion (M'.affineCover.f i) := hopen i
            exact AlgebraicGeometry.instSmoothOfIsOpenImmersion _⟩
      have hfppf : Presieve.ofArrows M'.affineCover.X M'.affineCover.f ∈
          Scheme.fppfPrecoverage M' :=
        Stacks.AlgebraicGeometry.Scheme.smoothPrecoverage_le_fppfPrecoverage M' hsmCov
      exact Precoverage.generate_mem_toGrothendieck hfppf
    refine HodgeAtoms.Stack.hom_ext_of_cover
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p) Scheme.fppfTopology hpre
      M'.affineCover.X M'.affineCover.f hcover ψ₁ ψ₂ ?_
    intro i
    have hs : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)).op).obj ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst ≅ (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.obj (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)).snd.down.as⟩⟩)) :=
      ⟨{ hom := ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).hom.app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst ≫ γ2.hom
         inv := γ2.inv ≫ ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).inv.app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst
         hom_inv_id := by
           have h1 : ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).hom.app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst ≫ ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).inv.app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst = 𝟙 _ :=
             congrArg (fun φ => φ.fst) (CategoryTheory.Iso.hom_inv_id ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))))
           rw [CategoryTheory.Category.assoc _ γ2.hom (γ2.inv ≫ _),
             ← CategoryTheory.Category.assoc γ2.hom γ2.inv _, γ2.hom_inv_id]
           simp only [CategoryTheory.Category.id_comp]
           exact h1
         inv_hom_id := by
           have h1 : ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).inv.app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst ≫ ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).hom.app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst = 𝟙 _ :=
             congrArg (fun φ => φ.fst) (CategoryTheory.Iso.inv_hom_id ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))))
           rw [CategoryTheory.Category.assoc γ2.inv _ (_ ≫ γ2.hom),
             ← CategoryTheory.Category.assoc _ _ γ2.hom,
             ← CategoryTheory.Category.assoc γ2.inv _ γ2.hom, h1]
           exact (congrArg (· ≫ γ2.hom) (CategoryTheory.Category.comp_id γ2.inv)).trans γ2.inv_hom_id }⟩
    have preIso : (G (op (M'.affineCover.X i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (M'.affineCover.X i)))) from ⟨⟨M'.affineCover.f i ≫ (r ≫ (w ≫ x00))⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).obj ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩)) :=
      (Classical.choice (hGnat (M'.affineCover.f i).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩)
    have postIso : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).obj ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩)) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (((M'.affineCover.f i ≫ r) ≫ 𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)).op)).obj ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩)) :=
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).mapIso ((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))) ≪≫
        ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p r.op (M'.affineCover.f i).op (((M'.affineCover.f i ≫ r) ≫ 𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)).op) (by simp)).app ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).symm
    let mkIso : ∀ ψ : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩),
        (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ≅ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩) := by
      intro ψ
      haveI : IsGroupoid (S.X.toSchPseudofunctor.obj (.mk (op M'))) := S.X.isGroupoid M'
      haveI : IsGroupoid ((schemeStack U).toSchPseudofunctor.obj (.mk (op M'))) :=
        (schemeStack U).isGroupoid M'
      haveI : IsIso ψ.fst := IsGroupoid.all_isIso ψ.fst
      haveI : IsIso ψ.snd := IsGroupoid.all_isIso ψ.snd
      exact Limits.CategoricalPullback.mkIso (asIso ψ.fst) (asIso ψ.snd) ψ.w
    let mkφ : ∀ ψ : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩),
        (G (op (M'.affineCover.X i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (M'.affineCover.X i)))) from ⟨⟨M'.affineCover.f i ≫ (r ≫ (w ≫ x00))⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (((M'.affineCover.f i ≫ r) ≫ 𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)).op)).obj ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩)) :=
      fun ψ => preIso ≪≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).mapIso (mkIso ψ)) ≪≫ postIso
    have mkIsohom : ∀ ψ : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩), (mkIso ψ).hom = ψ :=
      fun ψ => rfl
    obtain ⟨hx, hEq⟩ := normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj A R π hAU hπU
      (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))
      ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))
      ((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)).snd.down.as
      hs
      (M'.affineCover.f i ≫ r)
      (M'.affineCover.f i ≫ (r ≫ (w ≫ x00))) (M'.affineCover.f i ≫ (r ≫ (w ≫ x00)))
      (mkφ ψ₁) (mkφ ψ₂)
    have hEq2 : (mkφ ψ₂).hom = (mkφ ψ₁).hom := by
      have hxr : hx = rfl := Subsingleton.elim _ _
      have heqto : eqToHom (congrArg (fun t : M'.affineCover.X i ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op (M'.affineCover.X i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (M'.affineCover.X i)))) from ⟨⟨t⟩⟩)) hx) =
          𝟙 ((G (op (M'.affineCover.X i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (M'.affineCover.X i)))) from ⟨⟨M'.affineCover.f i ≫ (r ≫ (w ≫ x00))⟩⟩)) := by
        subst hxr
        rfl
      rw [heqto] at hEq
      exact (CategoryTheory.Category.id_comp _).symm.trans hEq
    have hiso : mkφ ψ₂ = mkφ ψ₁ := Iso.ext hEq2
    have h2 : (preIso ≪≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).mapIso (mkIso ψ₂)) ≪≫ postIso) =
        (preIso ≪≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).mapIso (mkIso ψ₁)) ≪≫ postIso) := hiso
    have h3 := congrArg Iso.hom h2
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, mkIsohom] at h3
    show (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).map ψ₁ = (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (M'.affineCover.f i).op).map ψ₂
    haveI : IsIso preIso.hom := ⟨⟨preIso.inv, preIso.hom_inv_id, preIso.inv_hom_id⟩⟩
    haveI : IsIso postIso.hom := ⟨⟨postIso.inv, postIso.hom_inv_id, postIso.inv_hom_id⟩⟩
    haveI : Epi preIso.hom := IsIso.epi_of_iso preIso.hom
    haveI : Mono postIso.hom := IsIso.mono_of_iso postIso.hom
    exact ((cancel_mono postIso.hom).mp ((cancel_epi preIso.hom).mp h3)).symm
  -- Cast the left-hand arrow to the `r`-endpoints and compare `.fst` components.
  have key : ∀ {a b a' b' : M' ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin}
      (ea : a = a') (eb : b = b')
      (ψ : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨a⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨b⟩⟩))
      (ψ' : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨a'⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨b'⟩⟩)),
      cast (congrArg₂ (fun x y : M' ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
        ((G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨x⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨y⟩⟩))) ea eb) ψ = ψ' →
      HEq ψ.fst ψ'.fst := by
    intro a b a' b' ea eb ψ ψ' hcast
    subst ea
    subst eb
    have h' : ψ = ψ' := hcast
    rw [h']
  refine key hrx.symm hry.symm _ _ (huniq _ _)

end HodgeAtoms.Stack.IntegralSubstack
