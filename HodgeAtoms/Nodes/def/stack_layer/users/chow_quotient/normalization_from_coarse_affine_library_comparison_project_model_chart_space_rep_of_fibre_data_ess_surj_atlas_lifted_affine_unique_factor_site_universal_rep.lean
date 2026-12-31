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
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_site
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_agree_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_transport_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_pent_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory


/-- Universal scheme of atlas identifications over a site scheme: with the context and a
scheme `Z0` of the big site `B` equipped with `zπ0`, `x00`, `y00` (the last two having the
same composite `u00` with the normalisation morphism), there is a scheme `Z` of `B` with a
morphism `w : Z ⟶ Z0`, isomorphisms `γ1 γ2` between the first components of the images of
`w ≫ x00` and `w ≫ y00` under `G` and the atlas points classified by `w ≫ zπ0`, and a
morphism `s` between the second components compatible over `W` (the equation `pent`), such
that every tuple of the same form over a scheme `M` over `Z0` is, after a smooth surjective
cover of `M`, pulled back from the universal tuple over `Z`: the pullbacks of `γ1`, `γ2`
and `s` along a morphism `r` to `Z` are heterogeneously equal to the pullbacks of the given
tuple along the cover. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_rep"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_rep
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

    (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
    (π : EtalePresentation R.space) (hAU : B.Contains A.U) (hπU : B.Contains π.U) :
    ∀ (Z0 : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
        (zπ0 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ π.U)
        (x00 y00 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
        (u00 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ U),
        x00 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = u00 → y00 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = u00 →
    ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
      (w : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0))
      (γ1 : (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).fst ≅ ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.obj (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).fst.down.as⟩⟩)))
      (γ2 : (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).fst ≅ ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.obj (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).snd.down.as⟩⟩)))
      (s : (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).snd ⟶ (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).snd)
      (pent : ((νproj.left.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.map (γ1.hom ≫ ((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).iso.hom ≫ γ2.inv)) ≫ ((((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).iso).hom = ((((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).iso).hom ≫ ((p.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.map s)),
    ∀ (M : Scheme.{u}) (wM : M ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0)) (zπM : M ⟶ π.U), zπM = wM ≫ zπ0 →
      ∀ (γ1M : (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ x00⟩⟩))).fst ≅ ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨((((R.equiv (op M)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M))) from ⟨⟨π.a.app (op M) (zπM)⟩⟩)))).fst.down.as⟩⟩)))
        (γ2M : (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ y00⟩⟩))).fst ≅ ((A.map.app (.mk (op M))).toFunctor.obj (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨((((R.equiv (op M)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M))) from ⟨⟨π.a.app (op M) (zπM)⟩⟩)))).snd.down.as⟩⟩)))
        (sM : (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ x00⟩⟩))).snd ⟶ (((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ y00⟩⟩))).snd)
        (pentM : ((νproj.left.app (.mk (op M))).toFunctor.map (γ1M.hom ≫ ((((R.equiv (op M)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M))) from ⟨⟨π.a.app (op M) (zπM)⟩⟩)))).iso.hom ≫ γ2M.inv)) ≫ ((((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ y00⟩⟩))).iso).hom = ((((G (op M)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ x00⟩⟩))).iso).hom ≫ ((p.app (.mk (op M))).toFunctor.map sM)),
      ∃ (M' : Scheme.{u}) (c : M' ⟶ M), AlgebraicGeometry.Smooth c ∧ Surjective c ∧
      ∃ r : M' ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z), r ≫ w = c ≫ wM ∧ r ≫ (w ≫ zπ0) = c ≫ zπM ∧
        HEq ((((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ x00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map γ1M.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality c.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨((((R.equiv (op M)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M))) from ⟨⟨π.a.app (op M) (zπM)⟩⟩)))).fst.down.as⟩⟩)).inv) ((((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map γ1.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality r.op.toLoc)).app (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).fst.down.as⟩⟩)).inv) ∧
        HEq ((((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ y00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map γ2M.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality c.op.toLoc)).app (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨((((R.equiv (op M)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M))) from ⟨⟨π.a.app (op M) (zπM)⟩⟩)))).snd.down.as⟩⟩)).inv) ((((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).hom.fst ≫ ((S.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map γ2.hom) ≫ ((Cat.Hom.toNatIso (A.map.naturality r.op.toLoc)).app (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨((((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) (w ≫ zπ0)⟩⟩)))).snd.down.as⟩⟩)).inv) ∧
        HEq ((((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ x00⟩⟩))).hom.snd ≫ (((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.map sM) ≫ (((Classical.choice (hGnat c.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M))) from ⟨⟨wM ≫ y00⟩⟩))).inv.snd) ((((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))).hom.snd ≫ (((schemeStack U).toSchPseudofunctor.map r.op.toLoc).toFunctor.map s) ≫ (((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩))).inv.snd) := by
  intro Z0 zπ0 x00 y00 u00 hx hy
  have hT0 : B.Contains ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) := Z0.left.2
  generalize (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0 = T0
    at zπ0 x00 y00 u00 hx hy hT0 ⊢
  let Nm := Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin
  let ptx : ∀ {M : Scheme.{u}}, (M ⟶ Nm) →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Nm)).obj ⟨op M⟩ :=
    fun {M} x => (show ULift.{u + 1} (Discrete ((yoneda.obj Nm).obj (op M))) from ⟨⟨x⟩⟩)
  let Gx : ∀ {M : Scheme.{u}}, (M ⟶ Nm) →
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op M⟩ :=
    fun {M} x => (G (op M)).obj (ptx x)
  let Aa : ∀ {M : Scheme.{u}}, (M ⟶ A.U) → S.X.toSchPseudofunctor.obj ⟨op M⟩ :=
    fun {M} a => (A.map.app (.mk (op M))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (M ⟶ A.U)) from ⟨⟨a⟩⟩)
  -- transport of an atlas identification along a morphism
  let Ti : ∀ {M M' : Scheme.{u}} (f : M' ⟶ M) (x : M ⟶ Nm) (a : M ⟶ A.U),
      ((Gx x).fst ≅ Aa a) → ((Gx (f ≫ x)).fst ≅ Aa (f ≫ a)) := fun f x a γ =>
    (Limits.CategoricalPullback.π₁ _ _).mapIso ((Classical.choice (hGnat f.op)).app (ptx x)) ≪≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso γ ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (_ ⟶ A.U)) from ⟨⟨a⟩⟩)).symm
  let T : ∀ {M M' : Scheme.{u}} (f : M' ⟶ M) (x : M ⟶ Nm) (a : M ⟶ A.U),
      ((Gx x).fst ⟶ Aa a) → ((Gx (f ≫ x)).fst ⟶ Aa (f ≫ a)) := fun f x a g =>
    ((Classical.choice (hGnat f.op)).app (ptx x)).hom.fst ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map g ≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (_ ⟶ A.U)) from ⟨⟨a⟩⟩)).inv
  have Tcongr : ∀ {M M' : Scheme.{u}} {f f' : M' ⟶ M} {x x' : M ⟶ Nm} {a a' : M ⟶ A.U}
      {g : (Gx x).fst ⟶ Aa a} {g' : (Gx x').fst ⟶ Aa a'},
      f = f' → x = x' → a = a' → HEq g g' → HEq (T f x a g) (T f' x' a' g') := by
    intro M M' f f' x x' a a' g g' hf hx ha hg
    subst hf hx ha
    cases eq_of_heq hg
    rfl
  have Tcomp : ∀ {M M' M'' : Scheme.{u}} (m : M ⟶ T0) (f : M' ⟶ M) (g : M'' ⟶ M')
      (x0 : T0 ⟶ Nm) (a : M ⟶ A.U) (γ : (Gx (m ≫ x0)).fst ⟶ Aa a),
      HEq (T g (f ≫ m ≫ x0) (f ≫ a) (T f (m ≫ x0) a γ)) (T (g ≫ f) (m ≫ x0) a γ) := by
    intro M M' M'' m f g x0 a γ
    exact atlasIdent_transport_comp K X W U bU B hS h𝒳 S hSAlg hAS νproj V pHom F hF p hpleft
      hUfin G hGnat A hT0 x0 m f g a γ
  have castI : ∀ {M : Scheme.{u}} {x x' : M ⟶ Nm} {a a' : M ⟶ A.U}, x = x' → a = a' →
      ∀ γ : (Gx x).fst ≅ Aa a, ∃ γ' : (Gx x').fst ≅ Aa a', HEq γ'.hom γ.hom := by
    intro M x x' a a' hx ha γ
    subst hx ha
    exact ⟨γ, HEq.rfl⟩
  -- discreteness of the two schematic fibres
  have hdisc : ∀ {P : Type u} {a b a' b' : ULift.{u + 1} (Discrete P)} (f : a ⟶ b)
      (f' : a' ⟶ b'), a = a' → b = b' → HEq f f' := by
    intro P a b a' b' f f' ha hb
    subst ha hb
    exact heq_of_eq (Subsingleton.elim (α := a.down ⟶ b.down) f f')
  -- the atlas points and the atlas isomorphism classified by a point of `π.U`
  let Rz : ∀ {M : Scheme.{u}}, (M ⟶ π.U) → _ := fun {M} z =>
    (R.equiv (op M)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M))) from
      ⟨⟨π.a.app (op M) z⟩⟩)
  let Tθ : ∀ {M M' : Scheme.{u}} (f : M' ⟶ M) (a b : M ⟶ A.U), (Aa a ⟶ Aa b) →
      (Aa (f ≫ a) ⟶ Aa (f ≫ b)) := fun f a b θ =>
    ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (_ ⟶ A.U)) from ⟨⟨a⟩⟩)).hom ≫
      (S.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map θ ≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (_ ⟶ A.U)) from ⟨⟨b⟩⟩)).inv
  have hR : ∀ {M M' : Scheme.{u}} (f : M' ⟶ M) (z : M ⟶ π.U),
      (Rz (f ≫ z)).fst.down.as = f ≫ (Rz z).fst.down.as ∧
      (Rz (f ≫ z)).snd.down.as = f ≫ (Rz z).snd.down.as ∧
      HEq (Rz (f ≫ z)).iso.hom
        (Tθ f (Rz z).fst.down.as (Rz z).snd.down.as (Rz z).iso.hom) := by
    intro M M' f z
    have hτ : R.space.map f.op (π.a.app (op M) z) = π.a.app (op M') (f ≫ z) := by
      have h := π.a.naturality_apply f.op z
      simpa using h.symm
    have e := (R.naturality f.op).app
      (show ULift.{u + 1} (Discrete (R.space.obj (op M))) from ⟨⟨π.a.app (op M) z⟩⟩)
    have h1 := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U) e.hom.fst
    have h2 := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U) e.hom.snd
    change ((R.equiv (op M')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M'))) from
        ⟨⟨R.space.map f.op (π.a.app (op M) z)⟩⟩)).fst.down.as = f ≫ (Rz z).fst.down.as at h1
    change ((R.equiv (op M')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M'))) from
        ⟨⟨R.space.map f.op (π.a.app (op M) z)⟩⟩)).snd.down.as = f ≫ (Rz z).snd.down.as at h2
    rw [hτ] at h1 h2
    refine ⟨h1, h2, ?_⟩
    have key : ∀ (t : R.space.obj (op M')), t = R.space.map f.op (π.a.app (op M) z) →
        HEq ((R.equiv (op M')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op M'))) from
          ⟨⟨t⟩⟩)).iso.hom (Tθ f (Rz z).fst.down.as (Rz z).snd.down.as (Rz z).iso.hom) := by
      intro t ht
      subst ht
      have cp : ∀ {P : Type u} {C : Type (u + 1)} [Category.{u} C]
          {H H' : ULift.{u + 1} (Discrete P) ⥤ C} {Y Z : CategoricalPullback H H'}
          (e : Y ⟶ Z), Y.fst = Z.fst → Y.snd = Z.snd → HEq Y.iso.hom Z.iso.hom := by
        intro P C _ H H' Y Z e hf hs
        obtain ⟨y1, y2, i⟩ := Y
        obtain ⟨z1, z2, j⟩ := Z
        dsimp at hf hs
        subst hf hs
        have w := e.w
        have e1 : e.fst = 𝟙 _ := Subsingleton.elim (α := y1.down ⟶ y1.down) _ _
        have e2 : e.snd = 𝟙 _ := Subsingleton.elim (α := y2.down ⟶ y2.down) _ _
        rw [e1, e2, H.map_id, H'.map_id] at w
        exact heq_of_eq (((Category.id_comp _).symm.trans w).trans (Category.comp_id _)).symm
      refine cp e.hom ?_ ?_
      · exact ULift.ext (Discrete.ext
          (CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U) e.hom.fst))
      · exact ULift.ext (Discrete.ext
          (CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U) e.hom.snd))
    exact key _ hτ.symm
  have Tθcongr : ∀ {M M' : Scheme.{u}} (f : M' ⟶ M) {a a' b b' : M ⟶ A.U}
      {θ : Aa a ⟶ Aa b} {θ' : Aa a' ⟶ Aa b'}, a = a' → b = b' → HEq θ θ' →
      HEq (Tθ f a b θ) (Tθ f a' b' θ') := by
    intro M M' f a a' b b' θ θ' ha hb hθ
    subst ha hb
    cases eq_of_heq hθ
    rfl
  let a1 : T0 ⟶ A.U := (Rz zπ0).fst.down.as
  let a2 : T0 ⟶ A.U := (Rz zπ0).snd.down.as
  have h1 : ∀ {M : Scheme.{u}} (m : M ⟶ T0), (Rz (m ≫ zπ0)).fst.down.as = m ≫ a1 :=
    fun m => (hR m zπ0).1
  have h2 : ∀ {M : Scheme.{u}} (m : M ⟶ T0), (Rz (m ≫ zπ0)).snd.down.as = m ≫ a2 :=
    fun m => (hR m zπ0).2.1
  have hθex : ∀ {M : Scheme.{u}} (m : M ⟶ T0), ∃ θ : Aa (m ≫ a1) ≅ Aa (m ≫ a2),
      HEq θ.hom (Rz (m ≫ zπ0)).iso.hom := by
    intro M m
    refine ⟨eqToIso (congrArg Aa (h1 m).symm) ≪≫ (Rz (m ≫ zπ0)).iso ≪≫
      eqToIso (congrArg Aa (h2 m)), ?_⟩
    have conj : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c d : C} (e : a = b) (i : b ≅ c)
        (e' : c = d), HEq (eqToIso e ≪≫ i ≪≫ eqToIso e').hom i.hom := by
      intro C _ a b c d e i e'
      subst e e'
      simp
    exact conj _ _ _
  choose θ hθ using @hθex
  have θnat : ∀ {M M' : Scheme.{u}} (f : M' ⟶ M) (m : M ⟶ T0),
      HEq (θ (f ≫ m)).hom (Tθ f (m ≫ a1) (m ≫ a2) (θ m).hom) := by
    intro M M' f m
    have e : (Rz ((f ≫ m) ≫ zπ0)).iso.hom ≍ (Rz (f ≫ m ≫ zπ0)).iso.hom := by
      rw [Category.assoc]
    exact (hθ (f ≫ m)).trans (e.trans ((hR f (m ≫ zπ0)).2.2.trans
      (Tθcongr f (h1 m) (h2 m) (hθ m).symm)))
  have hsnd : ∀ {M : Scheme.{u}} (x y : M ⟶ Nm),
      x ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = y ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin →
      (Gx x).snd = (Gx y).snd := fun {M} x y h =>
    HodgeAtoms.Stack.pt_injective ((hGsnd (op M) x).trans (h.trans (hGsnd (op M) y).symm))
  have hν : ∀ {M : Scheme.{u}} (m : M ⟶ T0),
      (m ≫ x00) ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = (m ≫ y00) ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin := by
    intro M m
    rw [Category.assoc, Category.assoc, hx, hy]
  let sm : ∀ {M : Scheme.{u}} (m : M ⟶ T0), (Gx (m ≫ x00)).snd ⟶ (Gx (m ≫ y00)).snd :=
    fun m => eqToHom (hsnd _ _ (hν m))
  -- the pentagon equation
  let Pe : ∀ {M : Scheme.{u}} (x y : M ⟶ Nm) (b c : M ⟶ A.U), ((Gx x).fst ≅ Aa b) →
      ((Gx y).fst ≅ Aa c) → (Aa b ⟶ Aa c) → ((Gx x).snd ⟶ (Gx y).snd) → Prop :=
    fun {M} x y b c γ1 γ2 θ s =>
      (νproj.left.app (.mk (op M))).toFunctor.map (γ1.hom ≫ θ ≫ γ2.inv) ≫ (Gx y).iso.hom =
        (Gx x).iso.hom ≫ (p.app (.mk (op M))).toFunctor.map s
  have Pcongr : ∀ {M : Scheme.{u}} {x x' y y' : M ⟶ Nm} {b b' c c' : M ⟶ A.U}
      {γ1 : (Gx x).fst ≅ Aa b} {γ1' : (Gx x').fst ≅ Aa b'}
      {γ2 : (Gx y).fst ≅ Aa c} {γ2' : (Gx y').fst ≅ Aa c'}
      {θ : Aa b ⟶ Aa c} {θ' : Aa b' ⟶ Aa c'}
      {s : (Gx x).snd ⟶ (Gx y).snd} {s' : (Gx x').snd ⟶ (Gx y').snd},
      x = x' → y = y' → b = b' → c = c' → HEq γ1.hom γ1'.hom → HEq γ2.hom γ2'.hom →
      HEq θ θ' → (Pe x y b c γ1 γ2 θ s ↔ Pe x' y' b' c' γ1' γ2' θ' s') := by
    intro M x x' y y' b b' c c' γ1 γ1' γ2 γ2' θ θ' s s' hx hy hb hc h1 h2 h3
    subst hx hy hb hc
    cases Iso.ext (eq_of_heq h1)
    cases Iso.ext (eq_of_heq h2)
    cases eq_of_heq h3
    cases eq_of_heq (hdisc s s' rfl rfl)
    rfl
  have hpull : ∀ {M M' : Scheme.{u}} (f : M' ⟶ M) (m : M ⟶ T0)
      (γ1 : (Gx (m ≫ x00)).fst ≅ Aa (m ≫ a1)) (γ2 : (Gx (m ≫ y00)).fst ≅ Aa (m ≫ a2))
      (γ1' : (Gx ((f ≫ m) ≫ x00)).fst ≅ Aa ((f ≫ m) ≫ a1))
      (γ2' : (Gx ((f ≫ m) ≫ y00)).fst ≅ Aa ((f ≫ m) ≫ a2)),
      HEq γ1'.hom (T f (m ≫ x00) (m ≫ a1) γ1.hom) →
      HEq γ2'.hom (T f (m ≫ y00) (m ≫ a2) γ2.hom) →
      (Pe ((f ≫ m) ≫ x00) ((f ≫ m) ≫ y00) ((f ≫ m) ≫ a1) ((f ≫ m) ≫ a2) γ1' γ2'
          (θ (f ≫ m)).hom (sm (f ≫ m)) ↔
        ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((νproj.left.app (.mk (op M))).toFunctor.map (γ1.hom ≫ (θ m).hom ≫ γ2.inv) ≫
              (Gx (m ≫ y00)).iso.hom) =
          ((W.W.toStackOver X).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((Gx (m ≫ x00)).iso.hom ≫ (p.app (.mk (op M))).toFunctor.map (sm m))) := by
    intro M M' f m γ1 γ2 γ1' γ2' e1 e2
    have hs : (Gx (f ≫ m ≫ x00)).snd = (Gx (f ≫ m ≫ y00)).snd :=
      hsnd _ _ (by simp only [Category.assoc, hx, hy])
    refine (Pcongr (γ1' := Ti f (m ≫ x00) (m ≫ a1) γ1) (γ2' := Ti f (m ≫ y00) (m ≫ a2) γ2)
      (θ' := Tθ f (m ≫ a1) (m ≫ a2) (θ m).hom) (s' := eqToHom hs)
      (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
      (Category.assoc _ _ _) e1 e2 (θnat f m)).trans ?_
    exact atlasIdent_pent_pullback K X W U S νproj p hUfin G hGnat A f (m ≫ x00) (m ≫ y00)
      (m ≫ a1) (m ≫ a2) γ1 γ2 (θ m).hom (sm m) (Ti f (m ≫ x00) (m ≫ a1) γ1)
      (Ti f (m ≫ y00) (m ≫ a2) γ2) _ (eqToHom hs) rfl rfl rfl
  -- one chart for each of the two identifications
  obtain ⟨Z1, hZ1, w1, γc1, huniv1⟩ := atlasIdent_chart K X W U bU B hS h𝒳 S hSAlg hAS νproj V
    pHom F hF p hpleft hUfin G hGnat A hT0 x00 a1
  obtain ⟨Z2, hZ2, w2, γc2, huniv2⟩ := atlasIdent_chart K X W U bU B hS h𝒳 S hSAlg hAS νproj V
    pHom F hF p hpleft hUfin G hGnat A hT0 y00 a2
  change ∀ (M : Scheme.{u}) (m : M ⟶ T0) (γM : (Gx (m ≫ x00)).fst ≅ Aa (m ≫ a1)),
    ∃ (M' : Scheme.{u}) (c : M' ⟶ M), AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧
      ∃ r : M' ⟶ Z1, r ≫ w1 = c ≫ m ∧
        HEq (T c (m ≫ x00) (m ≫ a1) γM.hom) (T r (w1 ≫ x00) (w1 ≫ a1) γc1.hom) at huniv1
  change ∀ (M : Scheme.{u}) (m : M ⟶ T0) (γM : (Gx (m ≫ y00)).fst ≅ Aa (m ≫ a2)),
    ∃ (M' : Scheme.{u}) (c : M' ⟶ M), AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧
      ∃ r : M' ⟶ Z2, r ≫ w2 = c ≫ m ∧
        HEq (T c (m ≫ y00) (m ≫ a2) γM.hom) (T r (w2 ≫ y00) (w2 ≫ a2) γc2.hom) at huniv2
  have hZpre : B.Contains (Limits.pullback w1 w2) := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hZ1 hZ2
  let q1 : Limits.pullback w1 w2 ⟶ Z1 := Limits.pullback.fst w1 w2
  let q2 : Limits.pullback w1 w2 ⟶ Z2 := Limits.pullback.snd w1 w2
  let wpre : Limits.pullback w1 w2 ⟶ T0 := q1 ≫ w1
  have hq : q2 ≫ w2 = wpre := (Limits.pullback.condition).symm
  obtain ⟨γ1pre, e1pre⟩ := castI (x' := wpre ≫ x00) (a' := wpre ≫ a1)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Ti q1 (w1 ≫ x00) (w1 ≫ a1) γc1)
  obtain ⟨γ2pre, e2pre⟩ := castI (x' := wpre ≫ y00) (a' := wpre ≫ a2)
    (show q2 ≫ w2 ≫ y00 = wpre ≫ y00 by rw [← Category.assoc, hq])
    (show q2 ≫ w2 ≫ a2 = wpre ≫ a2 by rw [← Category.assoc, hq]) (Ti q2 (w2 ≫ y00) (w2 ≫ a2) γc2)
  change HEq γ1pre.hom (T q1 (w1 ≫ x00) (w1 ≫ a1) γc1.hom) at e1pre
  change HEq γ2pre.hom (T q2 (w2 ≫ y00) (w2 ≫ a2) γc2.hom) at e2pre
  -- the locus where the pentagon holds
  obtain ⟨E, ι, hE, _, hlocus⟩ := atlasIdent_agreeLocus B (W.W.toStackOver X) h𝒳 hZpre
    (a := (νproj.left.app (.mk (op (Limits.pullback w1 w2)))).toFunctor.obj (Gx (wpre ≫ x00)).fst)
    (b := (p.app (.mk (op (Limits.pullback w1 w2)))).toFunctor.obj (Gx (wpre ≫ y00)).snd)
    ((νproj.left.app (.mk (op (Limits.pullback w1 w2)))).toFunctor.mapIso
        (γ1pre ≪≫ θ wpre ≪≫ γ2pre.symm) ≪≫ (Gx (wpre ≫ y00)).iso)
    ((Gx (wpre ≫ x00)).iso ≪≫
      (p.app (.mk (op (Limits.pullback w1 w2)))).toFunctor.mapIso (eqToIso (hsnd _ _ (hν wpre))))
  let w : E ⟶ T0 := ι ≫ wpre
  obtain ⟨γ1w, e1w⟩ := castI (x' := w ≫ x00) (a' := w ≫ a1)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Ti ι (wpre ≫ x00) (wpre ≫ a1) γ1pre)
  obtain ⟨γ2w, e2w⟩ := castI (x' := w ≫ y00) (a' := w ≫ a2)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Ti ι (wpre ≫ y00) (wpre ≫ a2) γ2pre)
  change HEq γ1w.hom (T ι (wpre ≫ x00) (wpre ≫ a1) γ1pre.hom) at e1w
  change HEq γ2w.hom (T ι (wpre ≫ y00) (wpre ≫ a2) γ2pre.hom) at e2w
  have pentw : Pe (w ≫ x00) (w ≫ y00) (w ≫ a1) (w ≫ a2) γ1w γ2w (θ w).hom (sm w) :=
    (hpull ι wpre γ1pre γ2pre γ1w γ2w e1w e2w).mpr
      ((hlocus _ ι).mp ⟨𝟙 _, Category.id_comp _⟩)
  obtain ⟨γ1g, e1g⟩ := castI (x' := w ≫ x00) rfl (h1 w).symm γ1w
  obtain ⟨γ2g, e2g⟩ := castI (x' := w ≫ y00) rfl (h2 w).symm γ2w
  have pentg : Pe (w ≫ x00) (w ≫ y00) (Rz (w ≫ zπ0)).fst.down.as (Rz (w ≫ zπ0)).snd.down.as
      γ1g γ2g (Rz (w ≫ zπ0)).iso.hom (sm w) :=
    (Pcongr rfl rfl (h1 w) (h2 w) e1g e2g (hθ w).symm).mpr pentw
  refine ⟨Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hS hE
    (w ≫ x00 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin ≫ bU), w, γ1g, γ2g, sm w, pentg, ?_⟩
  intro M wM zπM hz γ1M γ2M sM pentM
  subst hz
  obtain ⟨γ1m, e1m⟩ := castI (x' := wM ≫ x00) rfl (h1 wM) γ1M
  obtain ⟨γ2m, e2m⟩ := castI (x' := wM ≫ y00) rfl (h2 wM) γ2M
  have pentm : Pe (wM ≫ x00) (wM ≫ y00) (wM ≫ a1) (wM ≫ a2) γ1m γ2m (θ wM).hom (sm wM) := by
    have pentM' : Pe (wM ≫ x00) (wM ≫ y00) (Rz (wM ≫ zπ0)).fst.down.as
        (Rz (wM ≫ zπ0)).snd.down.as γ1M γ2M (Rz (wM ≫ zπ0)).iso.hom sM := pentM
    exact (Pcongr rfl rfl (h1 wM) (h2 wM) e1m.symm e2m.symm (hθ wM).symm).mp pentM'
  obtain ⟨M1, c1, hc1, hs1, r1, hr1, k1⟩ := huniv1 M wM γ1m
  obtain ⟨M2, c2, hc2, hs2, r2, hr2, k2⟩ := huniv2 M wM γ2m
  let t1 : Limits.pullback c1 c2 ⟶ M1 := Limits.pullback.fst c1 c2
  let t2 : Limits.pullback c1 c2 ⟶ M2 := Limits.pullback.snd c1 c2
  let c : Limits.pullback c1 c2 ⟶ M := t1 ≫ c1
  have htc : t2 ≫ c2 = c := (Limits.pullback.condition).symm
  have hcet : AlgebraicGeometry.Etale c := by
    dsimp only [c, t1]
    infer_instance
  have hcsurj : AlgebraicGeometry.Surjective c := by
    dsimp only [c, t1]
    infer_instance
  have hr1' : (t1 ≫ r1) ≫ w1 = c ≫ wM := by
    rw [Category.assoc, hr1]
    exact (Category.assoc _ _ _).symm
  have hr2' : (t2 ≫ r2) ≫ w2 = c ≫ wM := by
    rw [Category.assoc, hr2, ← Category.assoc, htc]
  let rpre : Limits.pullback c1 c2 ⟶ Limits.pullback w1 w2 :=
    Limits.pullback.lift (t1 ≫ r1) (t2 ≫ r2) (hr1'.trans hr2'.symm)
  have hrq1 : rpre ≫ q1 = t1 ≫ r1 := Limits.pullback.lift_fst _ _ _
  have hrq2 : rpre ≫ q2 = t2 ≫ r2 := Limits.pullback.lift_snd _ _ _
  have hrw : rpre ≫ wpre = c ≫ wM := by
    dsimp only [wpre]
    rw [← Category.assoc, hrq1, hr1']
  obtain ⟨γ1c, e1c⟩ := castI (x' := (c ≫ wM) ≫ x00) (a' := (c ≫ wM) ≫ a1)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Ti c (wM ≫ x00) (wM ≫ a1) γ1m)
  obtain ⟨γ2c, e2c⟩ := castI (x' := (c ≫ wM) ≫ y00) (a' := (c ≫ wM) ≫ a2)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Ti c (wM ≫ y00) (wM ≫ a2) γ2m)
  change HEq γ1c.hom (T c (wM ≫ x00) (wM ≫ a1) γ1m.hom) at e1c
  change HEq γ2c.hom (T c (wM ≫ y00) (wM ≫ a2) γ2m.hom) at e2c
  -- both identifications factor through the fibre product of the charts
  have compare : ∀ (x0 : T0 ⟶ Nm) (a0 : T0 ⟶ A.U) {N N' : Scheme.{u}} (wN : N ⟶ T0)
      (cN : N' ⟶ M) (t : Limits.pullback c1 c2 ⟶ N') (rN : N' ⟶ N)
      (q : Limits.pullback w1 w2 ⟶ N)
      (γN : (Gx (wN ≫ x0)).fst ⟶ Aa (wN ≫ a0))
      (γm : (Gx (wM ≫ x0)).fst ⟶ Aa (wM ≫ a0))
      (γp : (Gx (wpre ≫ x0)).fst ⟶ Aa (wpre ≫ a0)),
      q ≫ wN = wpre → rpre ≫ q = t ≫ rN → rN ≫ wN = cN ≫ wM → t ≫ cN = c →
      HEq γp (T q (wN ≫ x0) (wN ≫ a0) γN) →
      HEq (T cN (wM ≫ x0) (wM ≫ a0) γm) (T rN (wN ≫ x0) (wN ≫ a0) γN) →
      HEq (T rpre (wpre ≫ x0) (wpre ≫ a0) γp) (T c (wM ≫ x0) (wM ≫ a0) γm) := by
    intro x0 a0 N N' wN cN t rN q γN γm γp hq0 hrq hrN htc0 ep k
    have s1 : HEq (T rpre (wpre ≫ x0) (wpre ≫ a0) γp)
        (T rpre (q ≫ wN ≫ x0) (q ≫ wN ≫ a0) (T q (wN ≫ x0) (wN ≫ a0) γN)) :=
      Tcongr rfl (by rw [← Category.assoc, hq0]) (by rw [← Category.assoc, hq0]) ep
    have s2 := Tcomp wN q rpre x0 (wN ≫ a0) γN
    have s3 : HEq (T (rpre ≫ q) (wN ≫ x0) (wN ≫ a0) γN) (T (t ≫ rN) (wN ≫ x0) (wN ≫ a0) γN) :=
      Tcongr hrq rfl rfl HEq.rfl
    have s4 := Tcomp wN rN t x0 (wN ≫ a0) γN
    have s5 : HEq (T t (rN ≫ wN ≫ x0) (rN ≫ wN ≫ a0) (T rN (wN ≫ x0) (wN ≫ a0) γN))
        (T t (cN ≫ wM ≫ x0) (cN ≫ wM ≫ a0) (T cN (wM ≫ x0) (wM ≫ a0) γm)) :=
      Tcongr rfl (by rw [← Category.assoc, hrN, Category.assoc])
        (by rw [← Category.assoc, hrN, Category.assoc]) k.symm
    have s6 := Tcomp wM cN t x0 (wM ≫ a0) γm
    have s7 : HEq (T (t ≫ cN) (wM ≫ x0) (wM ≫ a0) γm) (T c (wM ≫ x0) (wM ≫ a0) γm) :=
      Tcongr htc0 rfl rfl HEq.rfl
    exact s1.trans (s2.trans (s3.trans (s4.symm.trans (s5.trans (s6.trans s7)))))
  have key1 := compare x00 a1 w1 c1 t1 r1 q1 γc1.hom γ1m.hom γ1pre.hom rfl hrq1 hr1 rfl e1pre k1
  have key2 := compare y00 a2 w2 c2 t2 r2 q2 γc2.hom γ2m.hom γ2pre.hom hq hrq2 hr2 htc e2pre k2
  obtain ⟨γ1r, e1r⟩ := castI (x' := (rpre ≫ wpre) ≫ x00) (a' := (rpre ≫ wpre) ≫ a1)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    (Ti rpre (wpre ≫ x00) (wpre ≫ a1) γ1pre)
  obtain ⟨γ2r, e2r⟩ := castI (x' := (rpre ≫ wpre) ≫ y00) (a' := (rpre ≫ wpre) ≫ a2)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    (Ti rpre (wpre ≫ y00) (wpre ≫ a2) γ2pre)
  change HEq γ1r.hom (T rpre (wpre ≫ x00) (wpre ≫ a1) γ1pre.hom) at e1r
  change HEq γ2r.hom (T rpre (wpre ≫ y00) (wpre ≫ a2) γ2pre.hom) at e2r
  have pentc : Pe ((c ≫ wM) ≫ x00) ((c ≫ wM) ≫ y00) ((c ≫ wM) ≫ a1) ((c ≫ wM) ≫ a2) γ1c γ2c
      (θ (c ≫ wM)).hom (sm (c ≫ wM)) :=
    (hpull c wM γ1m γ2m γ1c γ2c e1c e2c).mpr
      (congrArg ((((W.W.toStackOver X).X.toSchPseudofunctor.map c.op.toLoc).toFunctor).map) pentm)
  have θc : HEq (θ (rpre ≫ wpre)).hom (θ (c ≫ wM)).hom := by
    rw [hrw]
  have pentr : Pe ((rpre ≫ wpre) ≫ x00) ((rpre ≫ wpre) ≫ y00) ((rpre ≫ wpre) ≫ a1)
      ((rpre ≫ wpre) ≫ a2) γ1r γ2r (θ (rpre ≫ wpre)).hom (sm (rpre ≫ wpre)) :=
    (Pcongr (by rw [hrw]) (by rw [hrw]) (by rw [hrw]) (by rw [hrw])
      (e1r.trans (key1.trans e1c.symm)) (e2r.trans (key2.trans e2c.symm)) θc).mpr pentc
  obtain ⟨r, hr⟩ := (hlocus _ rpre).mpr ((hpull rpre wpre γ1pre γ2pre γ1r γ2r e1r e2r).mp pentr)
  have hrwc : r ≫ w = c ≫ wM := by
    dsimp only [w]
    rw [← Category.assoc, hr, hrw]
  refine ⟨_, c, inferInstance, hcsurj, r, hrwc, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hrwc, Category.assoc]
  · have fin : ∀ (x0 : T0 ⟶ Nm) (a0 : T0 ⟶ A.U)
        (γm : (Gx (wM ≫ x0)).fst ⟶ Aa (wM ≫ a0))
        (γp : (Gx (wpre ≫ x0)).fst ⟶ Aa (wpre ≫ a0))
        (γw : (Gx (w ≫ x0)).fst ⟶ Aa (w ≫ a0)),
        HEq (T rpre (wpre ≫ x0) (wpre ≫ a0) γp) (T c (wM ≫ x0) (wM ≫ a0) γm) →
        HEq γw (T ι (wpre ≫ x0) (wpre ≫ a0) γp) →
        HEq (T c (wM ≫ x0) (wM ≫ a0) γm) (T r (w ≫ x0) (w ≫ a0) γw) := by
      intro x0 a0 γm γp γw k ew
      have s1 : HEq (T rpre (wpre ≫ x0) (wpre ≫ a0) γp) (T (r ≫ ι) (wpre ≫ x0) (wpre ≫ a0) γp) :=
        Tcongr hr.symm rfl rfl HEq.rfl
      have s2 := Tcomp wpre ι r x0 (wpre ≫ a0) γp
      have s3 : HEq (T r (ι ≫ wpre ≫ x0) (ι ≫ wpre ≫ a0) (T ι (wpre ≫ x0) (wpre ≫ a0) γp))
          (T r (w ≫ x0) (w ≫ a0) γw) :=
        Tcongr rfl (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm ew.symm
      exact k.symm.trans (s1.trans (s2.symm.trans s3))
    have m1 : HEq (T c (wM ≫ x00) (Rz (wM ≫ zπ0)).fst.down.as γ1M.hom)
        (T c (wM ≫ x00) (wM ≫ a1) γ1m.hom) := Tcongr rfl rfl (h1 wM) e1m.symm
    have n1 : HEq (T r (w ≫ x00) (w ≫ a1) γ1w.hom)
        (T r (w ≫ x00) (Rz (w ≫ zπ0)).fst.down.as γ1g.hom) :=
      Tcongr rfl rfl (h1 w).symm e1g.symm
    exact m1.trans ((fin x00 a1 γ1m.hom γ1pre.hom γ1w.hom key1 e1w).trans n1)
  · have fin : ∀ (x0 : T0 ⟶ Nm) (a0 : T0 ⟶ A.U)
        (γm : (Gx (wM ≫ x0)).fst ⟶ Aa (wM ≫ a0))
        (γp : (Gx (wpre ≫ x0)).fst ⟶ Aa (wpre ≫ a0))
        (γw : (Gx (w ≫ x0)).fst ⟶ Aa (w ≫ a0)),
        HEq (T rpre (wpre ≫ x0) (wpre ≫ a0) γp) (T c (wM ≫ x0) (wM ≫ a0) γm) →
        HEq γw (T ι (wpre ≫ x0) (wpre ≫ a0) γp) →
        HEq (T c (wM ≫ x0) (wM ≫ a0) γm) (T r (w ≫ x0) (w ≫ a0) γw) := by
      intro x0 a0 γm γp γw k ew
      have s1 : HEq (T rpre (wpre ≫ x0) (wpre ≫ a0) γp) (T (r ≫ ι) (wpre ≫ x0) (wpre ≫ a0) γp) :=
        Tcongr hr.symm rfl rfl HEq.rfl
      have s2 := Tcomp wpre ι r x0 (wpre ≫ a0) γp
      have s3 : HEq (T r (ι ≫ wpre ≫ x0) (ι ≫ wpre ≫ a0) (T ι (wpre ≫ x0) (wpre ≫ a0) γp))
          (T r (w ≫ x0) (w ≫ a0) γw) :=
        Tcongr rfl (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm ew.symm
      exact k.symm.trans (s1.trans (s2.symm.trans s3))
    have m2 : HEq (T c (wM ≫ y00) (Rz (wM ≫ zπ0)).snd.down.as γ2M.hom)
        (T c (wM ≫ y00) (wM ≫ a2) γ2m.hom) := Tcongr rfl rfl (h2 wM) e2m.symm
    have n2 : HEq (T r (w ≫ y00) (w ≫ a2) γ2w.hom)
        (T r (w ≫ y00) (Rz (w ≫ zπ0)).snd.down.as γ2g.hom) :=
      Tcongr rfl rfl (h2 w).symm e2g.symm
    exact m2.trans ((fin y00 a2 γ2m.hom γ2pre.hom γ2w.hom key2 e2w).trans n2)
  · have hobj : ∀ (x0 : T0 ⟶ Nm), (Gx (c ≫ wM ≫ x0)).snd = (Gx (r ≫ w ≫ x0)).snd := fun x0 =>
      congrArg (fun t => (Gx t).snd) (by rw [← Category.assoc, ← hrwc, Category.assoc])
    exact hdisc _ _ (hobj x00) (hobj y00)

end HodgeAtoms.Stack.IntegralSubstack
