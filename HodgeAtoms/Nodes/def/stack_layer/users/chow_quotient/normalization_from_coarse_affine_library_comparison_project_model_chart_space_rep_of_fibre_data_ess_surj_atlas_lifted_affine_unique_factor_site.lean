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
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_site
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Site model of atlas-localised data: given a morphism `φ` between images of `G` over
an arbitrary scheme `T` whose pullback along `q : T' ⟶ T` has first component the
composite of the atlas-lift isomorphisms with the isomorphism of atlas points classified
by `τ : T' ⟶ π.U` (as in the atlas localisation step), there is a jointly surjective
smooth family over `T'` such that on each member the morphisms `x`, `y` and `φ` are
pullbacks, along a morphism to a scheme of the big site `B`, of two morphisms to `U^ν`
and a morphism between their images under `G` at that site scheme, here read through
the naturality isomorphisms for `G` applied to the composite `T'' ⟶ T' ⟶ T`. The site
scheme is a fibre product of the schemes `π.U`, `U^ν` and `U` (all contained in `B`, and
`B` is closed under fibre products) imposing the equations satisfied over `T'`; over it
the morphism is built from the universal atlas isomorphism, and its second component is
the identity through the common composite with the normalisation morphism. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site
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
    ∃ (ι : Type u) (T'' : ι → Scheme.{u}) (q'' : ∀ i, T'' i ⟶ T'),
      (∀ t : T', ∃ i, ∃ t'' : T'' i, q'' i t'' = t) ∧ (∀ i, AlgebraicGeometry.Smooth (q'' i)) ∧
      ∀ i, ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (r : T'' i ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))
        (x0 y0 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
        (φ0 : (G (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩) ⟶ (G (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨y0⟩⟩)),
        (q'' i ≫ q) ≫ x = r ≫ x0 ∧ (q'' i ≫ q) ≫ y = r ≫ y0 ∧
        HEq (((Classical.choice (hGnat (q'' i ≫ q).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q'' i ≫ q).op).map φ ≫ ((Classical.choice (hGnat (q'' i ≫ q).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv) (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (r).op).map φ0 ≫ ((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨y0⟩⟩)).inv) := by
  intro b x y φ T' q τ α' β' hφeq
  obtain ⟨Z0, zπ0, x00, y00, u00, hx00ν, hy00ν, r0, hr0π, hr0x, hr0y⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_site
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj A R π hAU hπU b x y φ
      T' q τ α' β' hφeq
  obtain ⟨ι, T'', q'', hsurj, hsm, hB⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj A R π hAU hπU b x y φ
      T' q τ α' β' hφeq Z0 zπ0 x00 y00 u00 hx00ν hy00ν r0 hr0π hr0x hr0y
  refine ⟨ι, T'', q'', hsurj, hsm, fun i => ?_⟩
  obtain ⟨Z, r, zπ, x0, y0, γ1, γ2, s, pent, hrπ, hrx, hry, hx0ν, hI⟩ := hB i
  refine ⟨Z, r, x0, y0, ⟨γ1.hom ≫ (((R.equiv (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨π.a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)) zπ⟩⟩)).iso).hom ≫ γ2.inv, s, pent⟩, hrx.symm, hry.symm, ?_⟩
  have hext : ∀ {X X' Y Y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op (T'' i)⟩}
      (eX : X = X') (eY : Y = Y') (α : X ⟶ Y) (β : X' ⟶ Y'),
      HEq α.fst β.fst → HEq α.snd β.snd → HEq α β := by
    intro X X' Y Y' eX eY α β hf hs
    subst eX; subst eY
    exact heq_of_eq (CategoryTheory.Limits.CategoricalPullback.hom_ext (heq_iff_eq.mp hf) (heq_iff_eq.mp hs))
  have eX : (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map (q'' i ≫ q).op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) =
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map r.op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩) := by
    show ((G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (T'' i)))) from ⟨⟨(q'' i ≫ q) ≫ x⟩⟩)) =
      ((G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (T'' i)))) from ⟨⟨r ≫ x0⟩⟩))
    rw [hrx]
  have eY : (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map (q'' i ≫ q).op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩) =
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map r.op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨y0⟩⟩) := by
    show ((G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (T'' i)))) from ⟨⟨(q'' i ≫ q) ≫ y⟩⟩)) =
      ((G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (T'' i)))) from ⟨⟨r ≫ y0⟩⟩))
    rw [hry]
  have hsndobj1 : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map (q'' i ≫ q).op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).snd =
      ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map r.op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)).snd :=
    HodgeAtoms.Stack.pt_injective ((hGsnd (op (T'' i)) ((q'' i ≫ q) ≫ x)).trans
      ((congrArg (· ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) hrx).symm.trans (hGsnd (op (T'' i)) (r ≫ x0)).symm))
  have hsndobj2 : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map (q'' i ≫ q).op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).snd =
      ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map r.op.toLoc).toFunctor ⋙ G (op (T'' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨y0⟩⟩)).snd :=
    HodgeAtoms.Stack.pt_injective ((hGsnd (op (T'' i)) ((q'' i ≫ q) ≫ y)).trans
      ((congrArg (· ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) hry).symm.trans (hGsnd (op (T'' i)) (r ≫ y0)).symm))
  have hdiscreteHEq : ∀ {M M' N N' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj (.mk (op (T'' i)))}
      (eM : M = M') (eN : N = N') (f : M ⟶ N) (g : M' ⟶ N'), HEq f g := by
    intro M M' N N' eM eN f g
    subst eM; subst eN
    exact heq_of_eq (Subsingleton.elim f g)
  refine hext eX eY _ _ ?_ ?_
  · exact hI
  · exact hdiscreteHEq hsndobj1 hsndobj2 _ _

end HodgeAtoms.Stack.IntegralSubstack
