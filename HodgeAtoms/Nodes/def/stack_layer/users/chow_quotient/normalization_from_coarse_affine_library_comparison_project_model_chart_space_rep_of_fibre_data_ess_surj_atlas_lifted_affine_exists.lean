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
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_exists_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_descend_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_glue_morphisms
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_over_big_site
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Affine existence case of the atlas-lifted essential surjectivity: for an affine
scheme mapping to `Z`, the pullback of the given point along the composite to `T` admits a
morphism to the normalization scheme whose image under the forward functor is isomorphic to
it. Over an affine scheme the morphism to the atlas scheme and the second component to `U`
are given by ring maps into a single ring, so the point is presented over a subring of size
below the site cutoff, where the fibre equivalence over the big site applies. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_exists"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_exists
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
    (π : EtalePresentation R.space) (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    {T Z : Scheme.{u}} (q : Z ⟶ T)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (s : Z ⟶ A.U)
    (hs : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        q.op).obj y).fst ≅
      (A.map.app (.mk (op Z))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨s⟩⟩)))
    {Aaff : Scheme.{u}} [IsAffine Aaff] (a : Aaff ⟶ Z) :
    ∃ x : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin,
      Nonempty ((G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y) := by
  classical
  -- uniqueness of factorisations over an arbitrary scheme over `Z`, by gluing the affine case
  have uniq : ∀ {W₀ : Scheme.{u}} (h : W₀ ⟶ Z)
      (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op W₀⟩)
      (_ : z ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (h ≫ q).op).obj y)
      (x₁ x₂ : W₀ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ₁ : (G (op W₀)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op W₀))) from ⟨⟨x₁⟩⟩) ⟶ z)
      (φ₂ : (G (op W₀)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op W₀))) from ⟨⟨x₂⟩⟩) ⟶ z),
      ∃ hx : x₁ = x₂,
        φ₁ = eqToHom (congrArg (fun t : W₀ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op W₀)).obj
            (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
              (op W₀))) from ⟨⟨t⟩⟩)) hx) ≫ φ₂ := by
    intro W₀ h z e x₁ x₂ φ₁' φ₂'
    have probeGF : ∀ T₀ : Scheme.{u}, IsGroupoid (S.X.toSchPseudofunctor.obj ⟨op T₀⟩) := by
      intro T₀
      infer_instance
    have probeGG : ∀ T₀ : Scheme.{u},
        IsGroupoid ((schemeStack U).toSchPseudofunctor.obj ⟨op T₀⟩) := by
      intro T₀
      infer_instance
    have hgroup : IsGroupoid
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op W₀⟩) :=
      HodgeAtoms.Stack.twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1} νproj.left p
        probeGF probeGG W₀
    have := hgroup.all_isIso φ₁'
    have := hgroup.all_isIso φ₂'
    obtain ⟨φ₁, rfl⟩ : ∃ i : _ ≅ z, i.hom = φ₁' := ⟨asIso φ₁', rfl⟩
    obtain ⟨φ₂, rfl⟩ : ∃ i : _ ≅ z, i.hom = φ₂' := ⟨asIso φ₂', rfl⟩
    let 𝒰 := W₀.affineCover
    have loc : ∀ i : 𝒰.I₀, ∃ hx : 𝒰.f i ≫ x₁ = 𝒰.f i ≫ x₂,
        ∀ hx' : x₁ = x₂,
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).map
              (eqToHom (congrArg (fun t : W₀ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
                (G (op W₀)).obj
                (show ULift.{u + 1} (Discrete ((yoneda.obj
                  (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W₀))) from ⟨⟨t⟩⟩)) hx') ≫
                φ₂.hom) =
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).map
              φ₁.hom := by
      intro i
      obtain ⟨n⟩ := hGnat (𝒰.f i).op
      let c : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).obj z ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p ((𝒰.f i ≫ h) ≫ q).op).obj y :=
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).mapIso e ≪≫
          (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p (h ≫ q).op
            (𝒰.f i).op ((𝒰.f i ≫ h) ≫ q).op (by simp only [op_comp, Category.assoc])).symm.app y
      let ψ : ∀ (x : W₀ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
          (_ : (G (op W₀)).obj
            (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
              (op W₀))) from ⟨⟨x⟩⟩) ≅ z),
          (G (op (𝒰.X i))).obj
            (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
              (op (𝒰.X i)))) from ⟨⟨𝒰.f i ≫ x⟩⟩) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p ((𝒰.f i ≫ h) ≫ q).op).obj y :=
        fun x φ => n.app (show ULift.{u + 1} (Discrete ((yoneda.obj
              (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W₀))) from ⟨⟨x⟩⟩) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).mapIso φ ≪≫ c
      obtain ⟨hx, hφ⟩ :=
        normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique
          K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
          eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj A R π hAU hπU q y s hs
          (𝒰.f i ≫ h) (𝒰.f i ≫ x₁) (𝒰.f i ≫ x₂) (ψ x₁ φ₁) (ψ x₂ φ₂)
      refine ⟨hx, fun hx' => ?_⟩
      subst hx'
      have hφ' : (ψ x₁ φ₂).hom = (ψ x₁ φ₁).hom := (Category.id_comp _).symm.trans hφ
      simp only [ψ, Iso.trans_hom] at hφ'
      have hmap := (cancel_mono c.hom).mp ((cancel_epi (n.app (show ULift.{u + 1} (Discrete ((yoneda.obj
        (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W₀))) from ⟨⟨x₁⟩⟩)).hom).mp hφ')
      exact (congrArg
        (fun k => (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).map k)
        (Category.id_comp φ₂.hom)).trans hmap
    have hx : x₁ = x₂ := 𝒰.hom_ext _ _ fun i => (loc i).1
    refine ⟨hx, Eq.symm ?_⟩
    have hpre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack
        Scheme.fppfTopology :=
      (TauCeti.Stack.twoFiberProduct.isStack νproj.left p).toIsPrestack
    have hcov : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fppfTopology W₀ :=
      AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology _ 𝒰.mem_grothendieckTopology
    refine Pseudofunctor.IsPrestack.hom_ext
      (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
      (J := Scheme.fppfTopology) hcov ?_
    rintro V₀ g ⟨_, k, _, ⟨i⟩, rfl⟩
    have hi := (loc i).2 hx
    have hk : ∀ {M N : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op W₀⟩}
        (α β : M ⟶ N),
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).map α =
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).map β →
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (k ≫ 𝒰.f i).op).map α =
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (k ≫ 𝒰.f i).op).map β := by
      intro M N α β hαβ
      let m2 := TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p (𝒰.f i).op k.op
        (k ≫ 𝒰.f i).op rfl
      have nat : ∀ γ : M ⟶ N,
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (k ≫ 𝒰.f i).op).map γ ≫
              m2.hom.app N =
            m2.hom.app M ≫
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p k.op).map
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (𝒰.f i).op).map γ) :=
        fun γ => m2.hom.naturality γ
      have h1 := nat α
      have h2 := nat β
      rw [hαβ] at h1
      exact (cancel_mono (m2.hom.app N)).mp (h1.trans h2.symm)
    exact hk _ _ hi
  obtain ⟨T', qq, Z0, hZ0, r, y0, hsm, hsurj, ⟨e⟩⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_exists_factor
      K X W U p hpEt B S νproj A hAU q y s hs a
  obtain ⟨x0, ⟨ex⟩⟩ : ∃ x0 : Z0 ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin,
      Nonempty ((G (op Z0)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op Z0))) from ⟨⟨x0⟩⟩) ≅ y0) := by
    subst hpleft
    let Z0' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS :=
      Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hS hZ0
        ((StackOver.twoFibreProduct νproj pHom).str y0)
    let Y : StacksBridge.ToBigFppfObj B _ hS (StackOver.twoFibreProduct νproj pHom) :=
      { base := Z0'
        fiber := y0
        str_eq := rfl }
    obtain ⟨x0, ⟨i⟩⟩ :=
      normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_over_big_site
        K X W U pHom.left hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
        eIso pHom rfl F hF hFsnd hFnat G hGsnd hGnat hGobj Z0'
        ⟨StacksBridge.toCatFiberedInGroupoidsObj B _ hS Y,
          StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS Y⟩
    refine ⟨x0, ⟨i ≪≫ eqToIso (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ?_)))⟩⟩
    have hobj := StacksBridge.toCatFiberedInGroupoidsToObj_obj B _ hS Y
    exact (by rw [hobj] : HEq
      ((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
        (StackOver.twoFibreProduct νproj pHom)).obj
          (StacksBridge.toCatFiberedInGroupoidsObj B _ hS Y)).fiber Y.fiber)
  obtain ⟨nr⟩ := hGnat r.op
  let φ : (G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
        (op T'))) from ⟨⟨r ≫ x0⟩⟩) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p qq.op).obj
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y) :=
    nr.app (show ULift.{u + 1} (Discrete ((yoneda.obj
        (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Z0))) from ⟨⟨x0⟩⟩) ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).mapIso ex ≪≫ e ≪≫
      (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p (a ≫ q).op qq.op
        (qq ≫ a ≫ q).op rfl).app y
  let m : T' ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin := r ≫ x0
  have compat : ∀ {W₀ : Scheme.{u}} (f g : W₀ ⟶ T') (hfgq : f ≫ qq = g ≫ qq),
      ∃ hfgm : f ≫ m = g ≫ m,
      (eqToIso (hGobj (op W₀) (f ≫ m)) ≪≫
          (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
            (show T' ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op f.op
            (show W₀ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from f ≫ m).op rfl).app
            (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).mapIso
            (eqToIso (hGobj (op T') m).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p f.op).map
            φ.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p qq.op f.op
            (f ≫ qq).op rfl).app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y)).inv =
        eqToHom (congrArg (fun t : W₀ ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
            (G (op W₀)).obj (show ULift.{u + 1}
              (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op W₀)))
              from ⟨⟨t⟩⟩)) hfgm) ≫
          (eqToIso (hGobj (op W₀) (g ≫ m)) ≪≫
            (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p
              (show T' ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from m).op g.op
              (show W₀ ⟶ (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
                (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj from g ≫ m).op rfl).app
              (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin).left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj ((((F (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).obj (Discrete.mk (eIso.inv.app (op (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) (𝟙 _)))) : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber (Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))).val).base.left.obj⟩))) ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).mapIso
              (eqToIso (hGobj (op T') m).symm)).hom ≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p g.op).map
            φ.hom ≫
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p qq.op g.op
            (g ≫ qq).op rfl).app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y)).inv ≫
          eqToHom (congrArg (fun t : W₀ ⟶ Aaff =>
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p t.op).obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y))
            hfgq).symm := by
    intro W₀ f g hfgq
    let c : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (f ≫ qq).op).obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (((f ≫ qq) ≫ a) ≫ q).op).obj y :=
      (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} νproj.left p (a ≫ q).op (f ≫ qq).op
        (((f ≫ qq) ≫ a) ≫ q).op (by simp only [op_comp, Category.assoc])).symm.app y
    exact uniq ((f ≫ qq) ≫ a) _ c (f ≫ m) (g ≫ m) _ _
  obtain ⟨x, hx⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_glue_morphisms
      qq hsm hsurj m (compat (pullback.fst qq qq) (pullback.snd qq qq) pullback.condition).1
  refine ⟨x, ?_⟩
  exact
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_descend_iso
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj qq hsm hsurj x m hx
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y) φ
      (fun f g hfgq _ => (compat f g hfgq).2)

end HodgeAtoms.Stack.IntegralSubstack
