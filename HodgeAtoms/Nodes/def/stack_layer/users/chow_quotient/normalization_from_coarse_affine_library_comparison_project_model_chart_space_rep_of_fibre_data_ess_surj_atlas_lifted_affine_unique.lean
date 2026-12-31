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
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ff_bcase
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import StacksFrontier.AlgebraicGeometry.Descent.Germs.MorphismDescent
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.KoszulRegularSmoothCover
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Coverings

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Affine uniqueness case of the atlas-lifted essential surjectivity: over an affine
scheme mapping to `Z`, two morphisms to the normalization scheme whose images under the
forward functor are both isomorphic to the same pulled-back point are equal, and the two
isomorphisms agree after the canonical identification of the forward images. The point and
the isomorphisms are presented over a subring of size below the site cutoff (the comparison
isomorphism lives in an étale isomorphism space, hence over a finite étale extension), where
the fibre equivalence over the big site is faithful on the discrete source category. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique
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
    {Aaff : Scheme.{u}} [IsAffine Aaff] (a : Aaff ⟶ Z)
    (x₁ x₂ : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    (φ₁ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₁⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y)
    (φ₂ : (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨x₂⟩⟩) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y) :
    ∃ hx : x₁ = x₂,
      eqToHom (congrArg (fun t : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
          (G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
            (op Aaff))) from ⟨⟨t⟩⟩)) hx) ≫ φ₂.hom = φ₁.hom := by
  obtain ⟨ι, T', q, hsurj, hsm, hfac⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj A R π hAU hπU q y s hs a x₁ x₂ φ₁ φ₂
  have hAB : ∀ i, ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
      (r : T' i ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))
      (x0 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z) ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (φ0 : (G (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩) ⟶ (G (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)),
      q i ≫ x₁ = r ≫ x0 ∧ q i ≫ x₂ = r ≫ x0 ∧ HEq (((Classical.choice (hGnat (q i).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨x₁⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q i).op).map (φ₁.hom ≫ φ₂.inv) ≫ ((Classical.choice (hGnat (q i).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨x₂⟩⟩)).inv) (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (r).op).map φ0 ≫ ((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)).inv) ∧
      (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (r).op).map φ0 ≫ ((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)).inv) = 𝟙 ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map r.op.toLoc).toFunctor ⋙ G (op (T' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)) := by
    intro i
    obtain ⟨Z, r, x0, y0, φ0, hx, hy, hφ⟩ := hfac i
    have hfull := normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ff_bcase K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj Z
    obtain ⟨ψ0, hψ0⟩ := hfull.map_surjective φ0
    have h00 : x0 = y0 :=
      CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
        (P := yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)) ψ0
    subst h00
    have hψid : ψ0 = 𝟙 _ := by
      rcases ψ0 with ⟨_⟩
      rfl
    have hφ0 : φ0 = 𝟙 _ := by
      rw [← hψ0, hψid]
      exact CategoryTheory.Functor.map_id _ _
    refine ⟨Z, r, x0, φ0, hx, hy, hφ, ?_⟩
    have h1 := CategoryTheory.Functor.map_id (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op) ((G (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))
    rw [hφ0]
    refine Eq.trans (congrArg (fun z => (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))).hom ≫ z ≫ (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))).inv) h1) ?_
    have hc : 𝟙 ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).obj ((G (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z)))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))) ≫ (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))).inv = (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))).inv :=
      CategoryTheory.Category.id_comp _
    exact (congrArg ((((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))).hom ≫ ·) hc).trans (CategoryTheory.Iso.hom_inv_id (((Classical.choice (hGnat (r).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩))))
  have hxyi : ∀ i, q i ≫ x₁ = q i ≫ x₂ := by
    intro i
    obtain ⟨Z, r, x0, φ0, hx, hy, -, -⟩ := hAB i
    exact hx.trans hy.symm
  have hφi : ∀ i, HEq (((Classical.choice (hGnat (q i).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨x₁⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q i).op).map (φ₁.hom ≫ φ₂.inv) ≫ ((Classical.choice (hGnat (q i).op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨x₂⟩⟩)).inv) (𝟙 ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map (q i).op.toLoc).toFunctor ⋙ G (op (T' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨x₁⟩⟩))) := by
    intro i
    obtain ⟨Z, r, x0, φ0, hx, hy, hφB, hPBr⟩ := hAB i
    refine HEq.trans hφB (HEq.trans (heq_of_eq hPBr) ?_)
    have hobj : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map r.op.toLoc).toFunctor ⋙ G (op (T' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z))))) from ⟨⟨x0⟩⟩)) = ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin))).map (q i).op.toLoc).toFunctor ⋙ G (op (T' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨x₁⟩⟩)) := by
      show (G (op (T' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (T' i)))) from ⟨⟨r ≫ x0⟩⟩) =
        (G (op (T' i))).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op (T' i)))) from ⟨⟨q i ≫ x₁⟩⟩)
      rw [hx]
    rw [hobj]
  -- The family `q` is an fppf cover of `Aaff`.
  have hcover : Sieve.ofArrows T' q ∈ Scheme.fppfTopology Aaff := by
    have hsmCov : Presieve.ofArrows T' q ∈
        Scheme.precoverage (@Smooth : MorphismProperty Scheme.{u}) Aaff :=
      (Scheme.ofArrows_mem_precoverage_iff (P := (@Smooth : MorphismProperty Scheme.{u}))).mpr ⟨fun t => by
        obtain ⟨i, t', ht'⟩ := hsurj t
        exact ⟨i, t', ht'⟩, hsm⟩
    have hfppf : Presieve.ofArrows T' q ∈ Scheme.fppfPrecoverage Aaff :=
      Stacks.AlgebraicGeometry.Scheme.smoothPrecoverage_le_fppfPrecoverage Aaff hsmCov
    exact Precoverage.generate_mem_toGrothendieck hfppf
  -- Hence `x₁ = x₂`: package the family as the smooth surjection from the coproduct.
  have hxy : x₁ = x₂ := by
    have hcoverUnion : ⋃ i, Set.range ⇑(q i) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨i, t', ht'⟩ := hsurj t
      exact Set.mem_iUnion.mpr ⟨i, ⟨t', ht'⟩⟩
    obtain ⟨hQsm, hQsurj⟩ :=
      Stacks.AlgebraicGeometry.sigmaDesc_smooth_surjective q hsm hcoverUnion
    have : Smooth (Limits.Sigma.desc q) := hQsm
    have : Surjective (Limits.Sigma.desc q) := hQsurj
    have hQQ : Limits.Sigma.desc q ≫ x₁ = Limits.Sigma.desc q ≫ x₂ := by
      apply Limits.Sigma.hom_ext
      intro i
      simp only [Limits.Sigma.ι_comp_desc_assoc]
      exact hxyi i
    exact Stacks.AlgebraicGeometry.eq_of_comp_eq_of_surjective_of_flat (Limits.Sigma.desc q) hQQ
  subst hxy
  -- The pullback of `(φ₁.hom ≫ φ₂.inv)` is the identity on each member of the cover.
  have hmap : ∀ i, ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
        (q i).op.toLoc).toFunctor.map (φ₁.hom ≫ φ₂.inv) =
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).map
        (q i).op.toLoc).toFunctor.map (𝟙 ((G (op Aaff)).obj
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff)))
            from ⟨⟨x₁⟩⟩))) := by
    intro i
    have hEq : ((Classical.choice (hGnat (q i).op)).app
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff)))
            from ⟨⟨x₁⟩⟩)).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q i).op).map (φ₁.hom ≫ φ₂.inv) ≫
        ((Classical.choice (hGnat (q i).op)).app
          (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff)))
            from ⟨⟨x₁⟩⟩)).inv =
        𝟙 _ := eq_of_heq (hφi i)
    simp only [CategoryTheory.Functor.map_id]
    show (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q i).op).map (φ₁.hom ≫ φ₂.inv) = 𝟙 _
    have conj : ∀ {D : Type (u + 1)} [Category.{u, u + 1} D] {A B : D} (e : A ≅ B)
        (ψ : B ⟶ B), e.hom ≫ ψ ≫ e.inv = 𝟙 A → ψ = 𝟙 B := by
      intro D _ A B e ψ h
      have h1 : e.hom ≫ ψ = e.hom ≫ 𝟙 B := by
        apply (cancel_mono e.inv).mp
        rw [CategoryTheory.Category.assoc, h]
        simp
      exact (cancel_epi e.hom).mp h1
    exact conj _ _ hEq
  have hpre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).IsPrestack
      Scheme.fppfTopology := by
    have : S.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := S.X.isStack
    have : (schemeStack U).toSchPseudofunctor.IsStack Scheme.fppfTopology :=
      (schemeStack U).isStack
    have : W.W.toStack.toSchPseudofunctor.IsStack Scheme.fppfTopology :=
      W.W.toStack.isStack
    exact TauCeti.Stack.twoFiberProduct.isPrestack νproj.left p
  have hφid : (φ₁.hom ≫ φ₂.inv) = 𝟙 ((G (op Aaff)).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff)))
        from ⟨⟨x₁⟩⟩)) :=
    HodgeAtoms.Stack.hom_ext_of_cover
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p)
      Scheme.fppfTopology hpre T' q hcover (φ₁.hom ≫ φ₂.inv) _ hmap
  refine ⟨rfl, ?_⟩
  have hφeq : φ₁.hom = φ₂.hom := (CategoryTheory.Iso.comp_inv_eq_id φ₂).mp hφid
  have heqto : eqToHom (congrArg (fun t : Aaff ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin =>
      (G (op Aaff)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨t⟩⟩)) (rfl : x₁ = x₁)) =
      𝟙 ((G (op Aaff)).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op Aaff))) from ⟨⟨x₁⟩⟩)) := rfl
  simp only [heqto]
  exact (CategoryTheory.Category.id_comp φ₂.hom).trans hφeq.symm

end HodgeAtoms.Stack.IntegralSubstack
