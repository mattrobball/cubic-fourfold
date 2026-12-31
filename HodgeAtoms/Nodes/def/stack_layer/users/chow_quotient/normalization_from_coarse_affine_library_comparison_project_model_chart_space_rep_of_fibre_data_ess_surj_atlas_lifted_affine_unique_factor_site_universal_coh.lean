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
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_rigid

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem transportUniqueAux {C : Type*} [CategoryTheory.Category C] {Gx Gy Px Py : C}
    (ηx : Gx ≅ Px) (ηy : Gy ≅ Py) (e2 : Gx ≅ Gy)
    (hrig : ∀ φ : Px ⟶ Px, φ = 𝟙 Px) (ψ₁ ψ₂ : Gx ⟶ Gy) (hψ₂ : e2.hom = ψ₂) :
    ψ₁ = ψ₂ := by
  let ψ₂'iso := ηx.symm ≪≫ e2 ≪≫ ηy
  have hψ₂'iso_hom : ψ₂'iso.hom = ηx.inv ≫ ψ₂ ≫ ηy.hom := by
    show (ηx.symm ≪≫ e2 ≪≫ ηy).hom = _
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, hψ₂]
  have he : (ηx.inv ≫ ψ₁ ≫ ηy.hom) ≫ ψ₂'iso.inv = 𝟙 Px := hrig _
  have h1 : ηx.inv ≫ ψ₁ ≫ ηy.hom = ψ₂'iso.hom := by
    haveI : IsIso ψ₂'iso.inv := ⟨⟨ψ₂'iso.hom, ψ₂'iso.inv_hom_id, ψ₂'iso.hom_inv_id⟩⟩
    haveI : Mono ψ₂'iso.inv := IsIso.mono_of_iso ψ₂'iso.inv
    apply (cancel_mono ψ₂'iso.inv).mp
    rw [he, ψ₂'iso.hom_inv_id]
  rw [hψ₂'iso_hom] at h1
  have hψ' : (ηx.inv ≫ ψ₁) ≫ ηy.hom = (ηx.inv ≫ ψ₂) ≫ ηy.hom := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc]
    exact h1
  haveI : IsIso ηx.inv := ⟨⟨ηx.hom, ηx.inv_hom_id, ηx.hom_inv_id⟩⟩
  haveI : Epi ηx.inv := IsIso.epi_of_iso ηx.inv
  haveI : IsIso ηy.hom := ⟨⟨ηy.inv, ηy.hom_inv_id, ηy.inv_hom_id⟩⟩
  haveI : Mono ηy.hom := IsIso.mono_of_iso ηy.hom
  exact (cancel_epi ηx.inv).mp ((cancel_mono ηy.hom).mp hψ')

/-- Coherence of the universal atlas identifications: with the context, the atlas chart
`(q, τ, α', β', hφeq)`, a site scheme `Z0` with its classifying morphism `r0 : T' ⟶ Z0`, a
site scheme `Z` over `Z0` with universal identifications `γ1 γ2 s` compatible over `W`, a
tuple `γ1T' γ2T' sT'` over `T'` heterogeneously matching `α' β'` and the second component
of the pullback of `φ`, a smooth cover `c : M' ⟶ T'` and a morphism `r : M' ⟶ Z` pulling
the universal tuple back to the pullback of the `T'` tuple, the first component of the
pullback of `φ` along `c ≫ q`, read through the naturality isomorphisms for `G` at
`c ≫ q`, is heterogeneously equal to the first component of the pullback along `r` of the
morphism over `Z` built from `γ1`, the universal atlas isomorphism and `γ2` inverse. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_coh"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_universal_coh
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
  subst hpleft
  intro b x y φ T' q τ α' β' hφeq Z0 zπ0 x00 y00 u00 _hx00 _hy00 r0 _hr0τ _hr0x _hr0y
    Z w γ1 γ2 s pent γ1T' γ2T' sT' pentT' M' c r _hrw _hrτ hrx hry _hγ1T' _hγ2T' _hsT'
    _hγ1M _hγ2M _hsM
  -- Uniqueness of arrows over `M'` between the two `G`-images, from rigidity of the
  -- pulled-back object over `Z` (`atlasIdent_rigid`), transported along `hGnat r`.
  have huniq : ∀ ψ₁ ψ₂ : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩), ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂
    have ηx : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left r.op).obj ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩)) :=
      (Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩)
    have ηy : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left r.op).obj ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩)) :=
      (Classical.choice (hGnat r.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ y00⟩⟩)
    let mkIso : ∀ ψ : (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ⟶ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩),
        (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ x00)⟩⟩) ≅ (G (op M')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op M'))) from ⟨⟨r ≫ (w ≫ y00)⟩⟩) := by
      intro ψ
      haveI : IsGroupoid (S.X.toSchPseudofunctor.obj (.mk (op M'))) := S.X.isGroupoid M'
      haveI : IsGroupoid ((schemeStack U).toSchPseudofunctor.obj (.mk (op M'))) :=
        (schemeStack U).isGroupoid M'
      haveI : IsIso ψ.fst := IsGroupoid.all_isIso ψ.fst
      haveI : IsIso ψ.snd := IsGroupoid.all_isIso ψ.snd
      exact Limits.CategoricalPullback.mkIso (asIso ψ.fst) (asIso ψ.snd) ψ.w
    exact transportUniqueAux ηx ηy (mkIso ψ₂)
      (fun φ => atlasIdent_rigid K X W U bU B hS h𝒳 S hSAlg hAS νproj V pHom F hF Z.left.property
        ((G (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))) from ⟨⟨w ≫ x00⟩⟩))
        r φ)
      ψ₁ ψ₂ rfl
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
