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
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.GenericPointsSize

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Fibre-product site scheme for atlas-localised data: with the context and the
atlas chart `(q, τ, α', β', hφeq)` of the site step, the scheme
`π.U ×_{Spec K} (U^ν ×_U U^ν)` lies in the big site `B` (containment is a size bound,
and `U^ν` has size at most that of `U`), and the classifying morphism
`T' ⟶ π.U ×_{Spec K} (U^ν ×_U U^ν)` given by `τ` and the pair `(q ≫ x, q ≫ y)` exists
(the two components have the same composite with the normalisation morphism, read off
the second component of the pulled-back morphism, and the same structure map to
`Spec K`, read off the first components through `α'`). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_site"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_unique_factor_site_site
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
    ∃ (Z0 : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
      (zπ0 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ π.U)
      (x00 y00 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
      (u00 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0) ⟶ U),
      x00 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = u00 ∧ y00 ≫ Stacks.AlgebraicGeometry.Scheme.normalization U hUfin = u00 ∧
      ∃ r0 : T' ⟶ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hS).obj Z0),
        r0 ≫ zπ0 = τ ∧ r0 ≫ x00 = q ≫ x ∧ r0 ≫ y00 = q ≫ y := by
  intro b x y φ T' q τ α' β' hφeq
  set ν : Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin ⟶ U := Stacks.AlgebraicGeometry.Scheme.normalization U hUfin with hνdef
  set a1u : π.U ⟶ A.U :=
    (((R.equiv (op π.U)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from
      ⟨⟨π.a.app (op π.U) (𝟙 π.U)⟩⟩)).fst.down.as) with ha1udef
  set s1 : T' ⟶ A.U :=
    (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from
      ⟨⟨π.a.app (op T') τ⟩⟩)).fst.down.as) with hs1def
  have hxyν : (q ≫ x) ≫ ν = (q ≫ y) ≫ ν := by
    have hsnd := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U)
      (((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).map φ ≫ ((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv).snd
    exact (hGsnd (op T') (q ≫ x)).symm.trans (hsnd.trans (hGsnd (op T') (q ≫ y)))
  have ha1nat : τ ≫ a1u = s1 := by
    have hτa : R.space.map τ.op (π.a.app (op π.U) (𝟙 π.U)) = π.a.app (op T') τ := by
      have h := π.a.naturality_apply τ.op (𝟙 π.U)
      simpa using h.symm
    have hcomp := (R.naturality τ.op).app
      (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨π.a.app (op π.U) (𝟙 π.U)⟩⟩)
    have h1 := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A.U) hcomp.hom.fst
    change (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from
        ⟨⟨R.space.map τ.op (π.a.app (op π.U) (𝟙 π.U))⟩⟩)).fst.down.as) = τ ≫ a1u at h1
    rw [hτa] at h1
    exact h1.symm
  have hstrA : S.str ((A.map.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨s1⟩⟩)) = s1 ≫ S.atlasStr A := by
    have hnatA := (Cat.Hom.toNatIso (A.map.naturality s1.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    have e0 : (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨s1 ≫ 𝟙 A.U⟩⟩) =
        (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨s1⟩⟩) := by rw [Category.comp_id]
    have e1 : S.str ((A.map.app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨s1 ≫ 𝟙 A.U⟩⟩)) =
        S.str (((S.X.toSchPseudofunctor.map s1.op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))) :=
      HodgeAtoms.Stack.hom_eq _ (((S.toBase.app (.mk (op T'))).toFunctor.map hnatA.hom))
    have e2 : S.str (((S.X.toSchPseudofunctor.map s1.op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))) =
        s1 ≫ S.atlasStr A :=
      HodgeAtoms.Stack.hom_eq _ ((Cat.Hom.toNatIso (S.toBase.naturality s1.op.toLoc)).hom.app
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
    rw [e0] at e1
    exact e1.trans e2
  have hstrG : S.str (((G (op T')).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from
          ⟨⟨q ≫ x⟩⟩)).fst) = ((q ≫ x) ≫ ν) ≫ bU := by
    have step1 := νproj.str_app T' (((G (op T')).obj
      (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from
        ⟨⟨q ≫ x⟩⟩)).fst)
    have step2 : (W.W.toStackOver X).str ((νproj.left.app (.mk (op T'))).toFunctor.obj
          (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).fst)) =
        (W.W.toStackOver X).str ((p.app (.mk (op T'))).toFunctor.obj
          (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).snd)) :=
      HodgeAtoms.Stack.hom_eq _ (((W.W.toStackOver X).toBase.app (.mk (op T'))).toFunctor.map
        (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).iso).hom)
    have step3 : (W.W.toStackOver X).str ((p.app (.mk (op T'))).toFunctor.obj
          (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).snd)) =
        ((q ≫ x) ≫ ν) ≫ bU := by
      have hsndobj : (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).snd) =
          (show ULift.{u + 1} (Discrete (T' ⟶ U)) from ⟨⟨(q ≫ x) ≫ ν⟩⟩) :=
        HodgeAtoms.Stack.pt_injective (hGsnd (op T') (q ≫ x))
      rw [hsndobj]
      exact hbU T' ((q ≫ x) ≫ ν)
    exact step1.symm.trans (step2.trans step3)
  have hτπ : τ ≫ (a1u ≫ S.atlasStr A) = ((q ≫ x) ≫ ν) ≫ bU := by
    calc τ ≫ (a1u ≫ S.atlasStr A) = s1 ≫ S.atlasStr A := by
          rw [← Category.assoc, ha1nat]
      _ = S.str ((A.map.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨s1⟩⟩)) := hstrA.symm
      _ = S.str (((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).fst) :=
          HodgeAtoms.Stack.hom_eq _ (((S.toBase.app (.mk (op T'))).toFunctor.map α'.inv))
      _ = ((q ≫ x) ≫ ν) ≫ bU := hstrG
  have hcompat : τ ≫ (a1u ≫ S.atlasStr A) =
      Limits.pullback.lift (q ≫ x) (q ≫ y) hxyν ≫
        ((Limits.pullback.fst ν ν ≫ ν) ≫ bU) := by
    calc τ ≫ (a1u ≫ S.atlasStr A) = ((q ≫ x) ≫ ν) ≫ bU := hτπ
      _ = Limits.pullback.lift (q ≫ x) (q ≫ y) hxyν ≫
            ((Limits.pullback.fst ν ν ≫ ν) ≫ bU) := by
          rw [← Category.assoc, ← Category.assoc, Limits.pullback.lift_fst]
  have hContainν : B.Contains (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin) :=
    lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_normalizationScheme_le U hUfin) hBU
  have hContainZνν : B.Contains (Limits.pullback ν ν) :=
    Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hContainν hContainν
  have hContainZ0 : B.Contains (Limits.pullback (a1u ≫ S.atlasStr A)
      ((Limits.pullback.fst ν ν ≫ ν) ≫ bU)) :=
    Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπU hContainZνν
  refine ⟨Stacks.AlgebraicGeometry.siteObject B _ hS hContainZ0
      ((Limits.pullback.snd (a1u ≫ S.atlasStr A) ((Limits.pullback.fst ν ν ≫ ν) ≫ bU) ≫
        Limits.pullback.fst ν ν) ≫ ν ≫ bU),
    Limits.pullback.fst (a1u ≫ S.atlasStr A) ((Limits.pullback.fst ν ν ≫ ν) ≫ bU),
    Limits.pullback.snd (a1u ≫ S.atlasStr A) ((Limits.pullback.fst ν ν ≫ ν) ≫ bU) ≫
      Limits.pullback.fst ν ν,
    Limits.pullback.snd (a1u ≫ S.atlasStr A) ((Limits.pullback.fst ν ν ≫ ν) ≫ bU) ≫
      Limits.pullback.snd ν ν,
    (Limits.pullback.snd (a1u ≫ S.atlasStr A) ((Limits.pullback.fst ν ν ≫ ν) ≫ bU) ≫
      Limits.pullback.fst ν ν) ≫ ν,
    rfl, by simp only [Category.assoc, Limits.pullback.condition],
    Limits.pullback.lift τ (Limits.pullback.lift (q ≫ x) (q ≫ y) hxyν) hcompat,
    by simp, by simp [Category.assoc], by simp [Category.assoc]⟩

end HodgeAtoms.Stack.IntegralSubstack
