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
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProductEquivalence
import TauCeti.CategoryTheory.EqToHom
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_coh

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Universal atlas identifications over the fibre-product site scheme: with the
context, the atlas chart `(q, τ, α', β', hφeq)` and the fibre-product site scheme of
the previous step equipped with its classifying morphism from `T'`, there is a jointly
surjective smooth family over `T'` such that on each member there are a site scheme
`Z`, a morphism `r` to it, a morphism `zπ : Z ⟶ π.U`, morphisms `x0 y0 : Z ⟶ U^ν` with
the same composite with the normalisation morphism, and isomorphisms `γ1 γ2` between
the first components of the images of `x0 y0` under `G` and the atlas points classified
by `zπ`, together with a morphism `s` between the second components, for which the
composite `γ1`, the universal atlas isomorphism at `zπ` and `γ2` inverse is compatible
over `W` (the equation `pent`), and the first component of the pullback of `φ` along
`q'' ≫ q`, read through the naturality isomorphisms for `G` at `q'' ≫ q`, equals the
first component of the pullback along `r` of the morphism of the 2-fibre product over
`Z` built from that composite and `s`, read through the naturality isomorphisms at
`r`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal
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
    ∃ (ι : Type u) (T'' : ι → Scheme.{u}) (q'' : ∀ i, T'' i ⟶ T'),
      (∀ t : T', ∃ i, ∃ t'' : T'' i, q'' i t'' = t) ∧ (∀ i, AlgebraicGeometry.Smooth (q'' i)) ∧
      ∀ i, ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (r : T'' i ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))
        (zπ : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ π.U)
        (x0 y0 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
        (γ1 : ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨x0⟩⟩)).fst ≅ ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.obj (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨(((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) zπ⟩⟩)).fst.down.as)⟩⟩)))
        (γ2 : ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨y0⟩⟩)).fst ≅ ((A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.obj (show ULift.{u + 1} (Discrete (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ A.U)) from ⟨⟨(((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) zπ⟩⟩)).snd.down.as)⟩⟩)))
        (s : ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨x0⟩⟩)).snd ⟶ ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨y0⟩⟩)).snd)
        (pent : ((νproj.left.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.map (γ1.hom ≫ (((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) zπ⟩⟩)).iso).hom ≫ γ2.inv)) ≫ (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨y0⟩⟩)).iso).hom = (((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨x0⟩⟩)).iso).hom ≫ ((p.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).toFunctor.map s)),
        r ≫ zπ = q'' i ≫ τ ∧ r ≫ x0 = (q'' i ≫ q) ≫ x ∧ r ≫ y0 = (q'' i ≫ q) ≫ y ∧
        x0 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = y0 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin ∧
        HEq (((Classical.choice (hGnat (q'' i ≫ q).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q'' i ≫ q).op).map φ ≫ ((Classical.choice (hGnat (q'' i ≫ q).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv).fst (((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨x0⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).map (⟨γ1.hom ≫ (((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) zπ⟩⟩)).iso).hom ≫ γ2.inv, s, pent⟩ : ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨x0⟩⟩)) ⟶ ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨y0⟩⟩))) ≫ ((Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨y0⟩⟩)).inv).fst := by
  intro b x y φ T' q τ α' β' hφeq Z0 zπ0 x00 y00 u00 hx00ν hy00ν r0 hr0π hr0x hr0y
  obtain ⟨Z, w, γ1Z, γ2Z, sZ, pentZ, huniv⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_rep
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj A R π hAU hπU
      Z0 zπ0 x00 y00 u00 hx00ν hy00ν
  let φq := ((Classical.choice (hGnat q.op)).app
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).map φ ≫
    ((Classical.choice (hGnat q.op)).app
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv
  have hφqf : φq.fst = α'.hom ≫
      (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ β'.inv :=
    hφeq
  let γ1T' := eqToIso (congrArg (fun t => ((G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x) ≪≫ α'
  let γ2T' := eqToIso (congrArg (fun t => ((G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) ≪≫ β'
  let sT' := eqToHom (congrArg (fun t => ((G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0x) ≫
    φq.snd ≫ eqToHom (congrArg (fun t => ((G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y).symm
  have hγ1hom : γ1T'.hom = eqToHom (congrArg (fun t => ((G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x) ≫ α'.hom := rfl
  have hγ2inv : γ2T'.inv = β'.inv ≫ eqToHom (congrArg (fun t => ((G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y).symm := rfl
  have hγ1α : HEq γ1T'.hom α'.hom := by
    rw [hγ1hom]
    exact eqToHom_comp_heq _ _
  have hγ2α : HEq γ2T'.hom β'.hom := by
    have h2 : γ2T'.hom = eqToHom (congrArg (fun t => ((G (op T')).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) ≫ β'.hom := rfl
    rw [h2]
    exact eqToHom_comp_heq _ _
  have hsα : HEq sT' φq.snd := by
    have e1 : sT' = eqToHom (congrArg (fun t => ((G (op T')).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0x) ≫
      φq.snd ≫ eqToHom (congrArg (fun t => ((G (op T')).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y).symm := rfl
    rw [e1]
    exact HEq.trans (eqToHom_comp_heq _ _) (comp_eqToHom_heq _ _)
  have hisoX : HEq (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ x00⟩⟩))).iso.hom (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩))).iso.hom :=
    Eq.ndrec (motive := fun t => HEq (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ x00⟩⟩))).iso.hom (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩))).iso.hom) HEq.rfl hr0x
  have hisoY : HEq (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ y00⟩⟩))).iso.hom (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ y⟩⟩))).iso.hom :=
    Eq.ndrec (motive := fun t => HEq (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨r0 ≫ y00⟩⟩))).iso.hom (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩))).iso.hom) HEq.rfl hr0y
  obtain ⟨M', c, hcsm, hcsurj, r, hrw, hrzπ, hγ1, hγ2, hs⟩ :=
    huniv T' r0 τ hr0π.symm γ1T' γ2T' sT' (by
      have h := φq.w
      rw [hφqf] at h
      convert h using 1
      · rw [hr0x, hr0y]
        rfl
      · have hγ : HEq (γ1T'.hom ≫
            (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ γ2T'.inv)
            (α'.hom ≫
            (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ β'.inv) := by
          rw [hγ1hom, hγ2inv]
          exact HEq.trans (heq_of_eq (Category.assoc _ _ _)) (HEq.trans (eqToHom_comp_heq _ _) (heq_comp rfl rfl (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) HEq.rfl (heq_comp rfl rfl (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) HEq.rfl (comp_eqToHom_heq _ _))))
        have hmap : HEq ((νproj.left.app (.mk (op T'))).toFunctor.map (γ1T'.hom ≫
              (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ γ2T'.inv))
            ((νproj.left.app (.mk (op T'))).toFunctor.map (α'.hom ≫
              (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ β'.inv)) := by
          exact CategoryTheory.Functor.map_heq _ (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) hγ
        exact heq_comp (congrArg (fun X => ((νproj.left.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x)) (congrArg (fun X => ((νproj.left.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y)) (congrArg (fun X => ((p.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y)) hmap hisoY
      · refine heq_comp (congrArg (fun X => ((νproj.left.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x)) (congrArg (fun X => ((p.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0x)) (congrArg (fun X => ((p.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y)) hisoX ?_
        exact CategoryTheory.Functor.map_heq _ (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0x) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y) hsα)
  have hrx' : r ≫ (w ≫ x00) = (c ≫ q) ≫ x := by
    rw [← Category.assoc, hrw, Category.assoc, hr0x, Category.assoc]
  have hry' : r ≫ (w ≫ y00) = (c ≫ q) ≫ y := by
    rw [← Category.assoc, hrw, Category.assoc, hr0y, Category.assoc]
  have hHEq :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_coh
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj A R π hAU hπU
      b x y φ T' q τ α' β' hφeq Z0 zπ0 x00 y00 u00 hx00ν hy00ν r0 hr0π hr0x hr0y
      Z w γ1Z γ2Z sZ pentZ γ1T' γ2T' sT' (by
        have h := φq.w
        rw [hφqf] at h
        convert h using 1
        · rw [hr0x, hr0y]
          rfl
        · have hγ : HEq (γ1T'.hom ≫
              (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ γ2T'.inv)
              (α'.hom ≫
              (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ β'.inv) := by
            rw [hγ1hom, hγ2inv]
            exact HEq.trans (heq_of_eq (Category.assoc _ _ _)) (HEq.trans (eqToHom_comp_heq _ _) (heq_comp rfl rfl (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) HEq.rfl (heq_comp rfl rfl (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) HEq.rfl (comp_eqToHom_heq _ _))))
          have hmap : HEq ((νproj.left.app (.mk (op T'))).toFunctor.map (γ1T'.hom ≫
                (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ γ2T'.inv))
              ((νproj.left.app (.mk (op T'))).toFunctor.map (α'.hom ≫
                (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ β'.inv)) := by
            exact CategoryTheory.Functor.map_heq _ (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y) hγ
          exact heq_comp (congrArg (fun X => ((νproj.left.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x)) (congrArg (fun X => ((νproj.left.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0y)) (congrArg (fun X => ((p.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y)) hmap hisoY
        · refine heq_comp (congrArg (fun X => ((νproj.left.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).fst) hr0x)) (congrArg (fun X => ((p.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0x)) (congrArg (fun X => ((p.app (.mk (op T'))).toFunctor.obj X)) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y)) hisoX ?_
          exact CategoryTheory.Functor.map_heq _ (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0x) (congrArg (fun t => ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨t⟩⟩)).snd) hr0y) hsα)
      M' c r hrw hrzπ hrx' hry' hγ1α hγ2α hsα hγ1 hγ2 hs
  refine ⟨PUnit, fun _ => M', fun _ => c, ?_, ?_, fun _ => ?_⟩
  · intro t
    obtain ⟨t', ht'⟩ := hcsurj.surj t
    exact ⟨PUnit.unit, t', ht'⟩
  · intro _
    exact hcsm
  · refine ⟨Z, r, w ≫ zπ0, w ≫ x00, w ≫ y00, γ1Z, γ2Z, sZ, pentZ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hrw, Category.assoc, hr0π]
    · exact hrx'
    · exact hry'
    · simp only [Category.assoc, hx00ν, hy00ν]
    · exact hHEq

end HodgeAtoms.Stack.IntegralSubstack
