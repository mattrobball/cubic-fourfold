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
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_cover
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Atlas localisation of a morphism between images of `G`: over an arbitrary scheme
`T`, a morphism `φ` between the images of two morphisms `x y : T ⟶ U^ν` becomes, after
pullback along a smooth surjective morphism `q : T' ⟶ T` obtained from the atlas of `S`
contained in `B` (applied to the two first components, then pulled back to the etale
presentation scheme of the representing algebraic space of the atlas self-product),
a morphism whose first component is the composite of the two atlas-lift isomorphisms
with the isomorphism of atlas points classified by a morphism `τ : T' ⟶ π.U` to that
presentation scheme. The second component is automatic, the fibre over `U` being
discrete. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ff_cover_factor_atlas"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ff_cover_factor_atlas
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
      (φ : (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩) ⟶ (G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)),
    ∃ (T' : Scheme.{u}) (q : T' ⟶ b.unop),
      AlgebraicGeometry.Smooth q ∧ (∀ t : b.unop, ∃ t' : T', q t' = t) ∧
      ∃ (τ : T' ⟶ π.U)
        (α' : ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ x⟩⟩)).fst ≅
          (A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨(((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).fst.down.as)⟩⟩))
        (β' : ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨q ≫ y⟩⟩)).fst ≅
          (A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨(((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).snd.down.as)⟩⟩)),
        (((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).hom ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p q.op).map φ ≫ ((Classical.choice (hGnat q.op)).app (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨y⟩⟩)).inv).fst =
          α'.hom ≫ (((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso).hom ≫ β'.inv := by
  intro b x y φ
  classical
  obtain ⟨D, q₁, a, hq₁sm, hq₁surj, ⟨αD⟩⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_cover
      A (((G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).fst)
  haveI : (R.equiv (op D)).IsEquivalence := R.isEquivalence (op D)
  let diag : CategoricalPullback (A.map.app ⟨op D⟩).toFunctor (A.map.app ⟨op D⟩).toFunctor :=
    ⟨⟨⟨a⟩⟩, ⟨⟨a⟩⟩, Iso.refl _⟩
  let rObj : ULift.{u + 1} (Discrete (R.space.obj (op D))) :=
    (R.equiv (op D)).asEquivalence.inverse.obj diag
  let r : R.space.obj (op D) := rObj.down.as
  have hrObj : (show ULift.{u + 1} (Discrete (R.space.obj (op D))) from ⟨⟨r⟩⟩) = rObj := rfl
  let gpt : yoneda.obj D ⟶ R.space := yonedaEquiv.symm r
  let hf := π.isEtaleAtlas.relativelyRepresentable
  let T' := hf.pullback gpt
  let q₂ : T' ⟶ D := hf.snd gpt
  let τ : T' ⟶ π.U := hf.fst' gpt
  have hq₂et : Etale q₂ := π.isEtaleAtlas.etale_snd gpt
  have hq₂surj : Surjective q₂ := π.isEtaleAtlas.surjective_snd gpt
  have hpoint : π.a.app (op T') τ = R.space.map q₂.op r := by
    have hw := hf.w gpt
    have h2 := congrArg (fun η : yoneda.obj T' ⟶ R.space => η.app (op T') (𝟙 T')) hw
    simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at h2
    have hτapp : (hf.fst gpt).app (op T') (𝟙 T') = τ := by
      have hm := congrArg (fun η : yoneda.obj T' ⟶ yoneda.obj π.U => η.app (op T') (𝟙 T'))
        (hf.map_fst' gpt)
      simp only [yoneda_map_app, TypeCat.ofHom_apply, CategoryTheory.Category.id_comp] at hm
      exact hm.symm
    rw [hτapp] at h2
    simpa [gpt, q₂] using h2
  have hsrcD : R.toSource.app (op D) r = a := by
    rw [R.toSource_app (op D) r, hrObj]
    have hc := (R.equiv (op D)).asEquivalence.counitIso.app diag
    have heq := Pseudofunctor.ofPresheaf.eq_of_hom hc.hom.fst
    exact heq
  have hsrc : ((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).fst.down.as = q₂ ≫ a := by
    have h1 := R.toSource_app (op T') (π.a.app (op T') τ)
    have h2 := congrArg (fun η : R.space.obj (op D) ⟶ (yoneda.obj A.U).obj (op T') => η r)
      (R.toSource.naturality q₂.op)
    simp only [CategoryTheory.comp_apply] at h2
    rw [hsrcD, ← hpoint] at h2
    exact h1.symm.trans h2
  let η := Classical.choice (hGnat (q₂ ≫ q₁).op)
  let e₁ := (Limits.CategoricalPullback.π₁ _ _).mapIso (η.app ⟨⟨x⟩⟩)
  let ecomp : ((S.X.toSchPseudofunctor.map (q₂ ≫ q₁).op.toLoc).toFunctor).obj
        (((G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).fst) ≅
      ((S.X.toSchPseudofunctor.map q₂.op.toLoc).toFunctor).obj
        (((S.X.toSchPseudofunctor.map q₁.op.toLoc).toFunctor).obj
          (((G b).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj b)) from ⟨⟨x⟩⟩)).fst)) :=
    { hom := ((S.X.toSchPseudofunctor.mapComp' q₁.op.toLoc q₂.op.toLoc (q₂ ≫ q₁).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app _)
      inv := ((S.X.toSchPseudofunctor.mapComp' q₁.op.toLoc q₂.op.toLoc (q₂ ≫ q₁).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app _)
      hom_inv_id := Cat.Hom.hom_inv_id_toNatTrans_app _ _
      inv_hom_id := Cat.Hom.inv_hom_id_toNatTrans_app _ _ }
  let eα := ((S.X.toSchPseudofunctor.map q₂.op.toLoc).toFunctor).mapIso αD
  have eA : ((S.X.toSchPseudofunctor.map q₂.op.toLoc).toFunctor).obj
        ((A.map.app (.mk (op D))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)) ≅
      (A.map.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨q₂ ≫ a⟩⟩) :=
    { hom := (A.map.naturality q₂.op.toLoc).inv.toNatTrans.app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)
      inv := (A.map.naturality q₂.op.toLoc).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (D ⟶ A.U)) from ⟨⟨a⟩⟩)
      hom_inv_id := Cat.Hom.inv_hom_id_toNatTrans_app _ _
      inv_hom_id := Cat.Hom.hom_inv_id_toNatTrans_app _ _ }
  let α' : ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨(q₂ ≫ q₁) ≫ x⟩⟩)).fst ≅
      (A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).fst.down.as⟩⟩) :=
    e₁ ≪≫ ecomp ≪≫ eα ≪≫ eA ≪≫
    eqToIso (congrArg (fun s : T' ⟶ A.U => (A.map.app (.mk (op T'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨s⟩⟩)) hsrc.symm)
  let φiso := CategoricalPullback.mkIso (asIso φ.fst) (asIso φ.snd) φ.w
  let δ : ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨(q₂ ≫ q₁) ≫ x⟩⟩)).fst ≅
      ((G (op T')).obj (show ULift.{u + 1} (Discrete ((yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)).obj (op T'))) from ⟨⟨(q₂ ≫ q₁) ≫ y⟩⟩)).fst :=
    (Limits.CategoricalPullback.π₁ _ _).mapIso ((η.app ⟨⟨x⟩⟩) ≪≫
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q₂ ≫ q₁).op).mapIso φiso ≪≫
    (η.app ⟨⟨y⟩⟩).symm)
  let Riso := ((R.equiv (op T')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨π.a.app (op T') τ⟩⟩)).iso
  let β' := δ.symm ≪≫ α' ≪≫ Riso
  refine ⟨T', q₂ ≫ q₁, ?_, ?_, τ, α', β', ?_⟩
  · haveI := hq₂et
    haveI := hq₁sm
    infer_instance
  · intro t
    obtain ⟨d, hd⟩ := hq₁surj.surj t
    obtain ⟨t', ht'⟩ := hq₂surj.surj d
    exact ⟨t', by simp [ht', hd]⟩
  · have hδ : δ.hom =
      ((η.app ⟨⟨x⟩⟩).hom ≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (q₂ ≫ q₁).op).map φ ≫
        (η.app ⟨⟨y⟩⟩).inv).fst := rfl
    show δ.hom = α'.hom ≫ Riso.hom ≫ β'.inv
    have hβinv : β'.inv = (Riso.inv ≫ α'.inv) ≫ δ.hom := rfl
    have step1 : α'.hom ≫ Riso.hom ≫ (Riso.inv ≫ α'.inv) ≫ δ.hom = δ.hom := by
      have e1 : Riso.hom ≫ Riso.inv ≫ (α'.inv ≫ δ.hom) = α'.inv ≫ δ.hom :=
        Iso.hom_inv_id_assoc Riso _
      have e2 : α'.hom ≫ α'.inv ≫ δ.hom = δ.hom :=
        Iso.hom_inv_id_assoc α' _
      exact (congrArg (fun t => α'.hom ≫ Riso.hom ≫ t)
        (CategoryTheory.Category.assoc Riso.inv α'.inv δ.hom)).trans
        ((congrArg (fun t => α'.hom ≫ t) e1).trans e2)
    rw [hβinv]
    exact step1.symm

end HodgeAtoms.Stack.IntegralSubstack
