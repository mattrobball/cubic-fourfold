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
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_scheme_iso_hom_bijection
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
import StacksFrontier.CategoryTheory.FibredOneMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Essential surjectivity of the forward functor over schemes of the big site: for an object
of the big site over `Spec K` and a point of the fibre of `S ×_W h_U` over its scheme, the
fibre equivalence `F` at that site object supplies a point of `V`, hence a morphism to the
normalization scheme, and naturality of `F` along that morphism identifies its image under
the forward functor (the pullback of the universal object, by `hGobj`) with the given point. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_over_big_site"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_over_big_site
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

    (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
    (y : ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T) :
    ∃ x : T.left.obj ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin,
      Nonempty ((G (op T.left.obj)).obj
        (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj
          (op T.left.obj))) from ⟨⟨x⟩⟩) ≅ (cast (congrArg (fun q => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left q).obj ⟨op T.left.obj⟩ : Type _)) hpleft) (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op S.left.obj⟩ : Type _)) ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans (y).property)) ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj (y).val).fiber : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS (StackOver.twoFibreProduct νproj pHom))).obj (y).val).base.left.obj⟩))))
  := by
  classical
  subst p
  have := hF T
  obtain ⟨v, ⟨isoF⟩⟩ := Functor.EssSurj.mem_essImage (F T) y
  rcases v with ⟨v0⟩
  let N := Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin
  let k : T ⟶ N := eIso.hom.app (op T) v0
  let x : T.left.obj ⟶ Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map k
  have hv : V.map k.op (eIso.inv.app (op N) (𝟙 N)) = v0 := by
    have h2 : eIso.hom.app (op T) (V.map k.op (eIso.inv.app (op N) (𝟙 N))) = k := by
      rw [NatTrans.naturality_apply]
      simp [k]
    have h4 : eIso.inv.app (op T)
        (eIso.hom.app (op T) (V.map k.op (eIso.inv.app (op N) (𝟙 N)))) =
        V.map k.op (eIso.inv.app (op N) (𝟙 N)) :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id_app eIso (op T)) _
    have h5 : eIso.inv.app (op T) k = v0 := by
      simp [k]
    rw [← h4, h2]
    exact h5
  obtain ⟨eNat⟩ := hFnat k
  have happ := eNat.app (Discrete.mk (eIso.inv.app (op N) (𝟙 N)))
  simp only [Functor.comp_obj, Discrete.functor_obj] at happ
  rw [hv] at happ
  let 𝒳 := StackOver.twoFibreProduct νproj pHom
  let pFib := (StacksBridge.toCatFiberedInGroupoids B _ hS 𝒳).val.p
  have : pFib.IsFibered :=
    (StacksBridge.toCatFiberedInGroupoids B _ hS 𝒳).property.isFibered
  let q := StacksBridge.toBigFppfProj B _ hS 𝒳
  let Tob := StacksBridge.toCatFiberedInGroupoidsToObj B _ hS 𝒳
  have hTob : Tob ⋙ q = pFib :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B _ hS 𝒳
  let emb (W : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) :=
    Stacks.CategoryTheory.Functor.Fiber.mapOfComp pFib q Tob hTob W
  let univ : pFib.Fiber N := (F N).obj (Discrete.mk (eIso.inv.app (op N) (𝟙 N)))
  let pulled : pFib.Fiber T := (Stacks.CategoryTheory.Functor.IsFibered.fiberPullback k).obj univ
  have hpulled : (F T).obj (Discrete.mk v0) ≅ pulled := happ
  let φ : pulled ≅ y := hpulled.symm ≪≫ isoF
  let α := Functor.IsPreFibered.pullbackMap univ.property k
  have hα : q.IsHomLift k (Tob.map α) :=
    Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hTob k α
  have hr : (Iso.refl T.left.obj).hom ≫ k.left.hom =
      x ≫ (Iso.refl N.left.obj).hom := by
    simp only [Iso.refl_hom, Category.id_comp, x]
    rfl
  let J := StacksBridge.strictFiberPullbackIso B _ hS 𝒳 T N T.left.obj N.left.obj
    (Iso.refl T.left.obj) (Iso.refl N.left.obj) x k hr
    ((emb N).obj univ) ((emb T).obj pulled) (Tob.map α) hα
  let E := StacksBridge.strictFiberSchemeHomEquiv B _ hS 𝒳 T T.left.obj
    (Iso.refl T.left.obj) ((emb T).obj pulled) ((emb T).obj y)
  have Eφ := E ((emb T).map φ.hom)
  refine ⟨x, ⟨?_⟩⟩
  have normIso (A D : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (h : A = D)
      (z : 𝒳.X.toSchPseudofunctor.obj ⟨op A.left.obj⟩) :
      Nonempty (((𝒳.X.toSchPseudofunctor.map ((Iso.refl D.left.obj).hom ≫
        eqToHom (congrArg (fun L : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => L.left.obj)
          h.symm)).op.toLoc).toFunctor.obj z) ≅ cast (congrArg
            (fun L : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
              (𝒳.X.toSchPseudofunctor.obj ⟨op L.left.obj⟩ : Type _)) h) z) := by
    subst D
    simp only [Iso.refl_hom, eqToHom_refl, Category.id_comp, op_id, cast_eq]
    exact ⟨(Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op A.left.obj)))).app z⟩
  let normalize (D : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (Y : pFib.Fiber D) :=
    Classical.choice (normIso ((emb D).obj Y).val.base D
      ((StacksBridge.toBigFppfProj_obj B _ hS 𝒳 ((emb D).obj Y).val).symm.trans
        ((emb D).obj Y).property) ((emb D).obj Y).val.fiber)
  exact (eqToIso (hGobj (op T.left.obj) x)) ≪≫
    ((𝒳.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.mapIso (normalize N univ).symm) ≪≫
    J.symm ≪≫ Eφ ≪≫ normalize T y

end HodgeAtoms.Stack.IntegralSubstack
