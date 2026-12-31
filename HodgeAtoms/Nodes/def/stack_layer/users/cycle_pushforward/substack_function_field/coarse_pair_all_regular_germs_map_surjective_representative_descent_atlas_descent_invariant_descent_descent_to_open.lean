module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Étale descent along the restricted atlas: a morphism `g : h_D ⟶ A` to an algebraic
space `A`, invariant under every pair of maps `T ⟶ D` whose composites to `W` through the
atlas `p0 ∘ ι` are isomorphic and whose composites with `q` are equal (that is, pairs that
become isomorphic as maps into `W ×_M U`, the second factor being the discrete stack of
`U`), descends along the canonical map from `h_D` to the open substack `W ×_M U` (the
2-fibre product of `π` with `h_U ⟶ M`) to a morphism `W ×_M U ⟶ A`. The canonical map is
the lift of `ι ≫ p0` and `q` to the 2-fibre product; it is a base change of the
representable étale surjective atlas `p0`, hence representable étale surjective, and the
descent is `stackEtaleDescent_toAlgSpace` with its overlap condition exactly this
invariance. No coarse-moduli hypothesis on `π` is used. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.descent_to_open"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantDescent_descentToOpen {B : Scheme.{u}}
    (X : StackOver B)
    (W : ClosedSubstack X.X) (M : AlgSpace.{u})
    (π : StackInGroupoids.Hom W.toStack (ofAlgSpace M))
    (V : Scheme.{u})
    (j : yoneda.obj V ⟶ M.obj)
    (U : Scheme.{u})
    (i : U ⟶ V) [IsOpenImmersion i]
    (T0 D : Scheme.{u})
    (p0 : StackInGroupoids.Hom (schemeStack T0) W.toStack)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
    (ι : D ⟶ T0) (q : D ⟶ U)
    (hpb : IsPullback (yoneda.map q) (yoneda.map ι)
      (yoneda.map i ≫ j)
      (homOfStrongTrans (p0.vcomp π)))
    (A : AlgSpace.{u}) (g : yoneda.obj D ⟶ A.obj)
    (hinv : ∀ (T : Scheme.{u}) (a b : T ⟶ D),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp
          (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
            W.toStack.toSchPseudofunctor from p0))
        ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp
          (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
            W.toStack.toSchPseudofunctor from p0))) →
      a ≫ q = b ≫ q →
      yoneda.map a ≫ g = yoneda.map b ≫ g) :
    ∃ (pD : StackInGroupoids.Hom (schemeStack D)
        (twoFibreProductStack π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U)) (ofAlgSpace M)
            from ofPresheafHom (yoneda.map i ≫ j))))
      (ψ : StackInGroupoids.Hom
        (twoFibreProductStack π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U)) (ofAlgSpace M)
            from ofPresheafHom (yoneda.map i ≫ j)))
        (ofAlgSpace A)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (pD.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U)) (ofAlgSpace M)
            from ofPresheafHom (yoneda.map i ≫ j))))
        (show (schemeStack D).toSchPseudofunctor.StrongTrans
            (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor from
          ofPresheafHom (yoneda.map q))) ∧
      pD.vcomp ψ = ofPresheafHom g := by
  let hU : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U)) (ofAlgSpace M) :=
    ofPresheafHom (yoneda.map i ≫ j)
  let fstY : StackInGroupoids.Hom (twoFibreProductStack π hU) W.toStack :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π hU
  let sndY : StackInGroupoids.Hom (twoFibreProductStack π hU)
      (ofAlgSpace (AlgSpace.ofScheme.obj U)) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π hU
  let a1 : StackInGroupoids.Hom (schemeStack D) (schemeStack T0) :=
    ofPresheafHom (yoneda.map ι)
  let b2 : StackInGroupoids.Hom (schemeStack D) (ofAlgSpace (AlgSpace.ofScheme.obj U)) :=
    ofPresheafHom (yoneda.map q)
  let b1 : StackInGroupoids.Hom (schemeStack D) W.toStack := a1.vcomp p0
  have hisoM : ∀ {α β : StackInGroupoids.Hom (schemeStack D) (ofAlgSpace M)},
      homOfStrongTrans α = homOfStrongTrans β →
      Iso (C := (schemeStack D).toSchPseudofunctor ⟶ (ofAlgSpace M).toSchPseudofunctor) α β := by
    intro α β h
    exact (mapNatTransHomOfStrongTransIso α).symm ≪≫
      eqToIso (congrArg Pseudofunctor.ofPresheafMap h) ≪≫
        mapNatTransHomOfStrongTransIso β
  have key1 : homOfStrongTrans ((a1.vcomp p0).vcomp π) =
      yoneda.map ι ≫ homOfStrongTrans (p0.vcomp π) := by
    ext c x
    rfl
  have key2 : homOfStrongTrans (b2.vcomp hU) =
      yoneda.map q ≫ (yoneda.map i ≫ j) := by
    ext c x
    rfl
  have key3 : homOfStrongTrans (a1.vcomp (p0.vcomp π)) =
      yoneda.map ι ≫ homOfStrongTrans (p0.vcomp π) := by
    ext c x
    rfl
  have eM : Iso (C := (schemeStack D).toSchPseudofunctor ⟶ (ofAlgSpace M).toSchPseudofunctor) (b1.vcomp π) (b2.vcomp hU) :=
    hisoM (key1.trans (hpb.w.symm.trans key2.symm))
  let pD0 : StackInGroupoids.Hom (schemeStack D) (twoFibreProductStack π hU) :=
    TauCeti.Stack.twoFiberProduct.lift π hU b1 b2 eM
  have eM' : Iso (C := (schemeStack D).toSchPseudofunctor ⟶ (ofAlgSpace M).toSchPseudofunctor) (a1.vcomp (p0.vcomp π)) (b2.vcomp hU) :=
    hisoM (key3.trans (hpb.w.symm.trans key2.symm))
  let e' : StackInGroupoids.Hom (schemeStack D)
      (twoFibreProductStack (p0.vcomp π) hU) :=
    TauCeti.Stack.twoFiberProduct.lift (p0.vcomp π) hU a1 b2 eM'
  have eisoZ : Iso (C := (schemeStack D).toSchPseudofunctor ⟶ W.toStack.toSchPseudofunctor) (a1.vcomp p0) (pD0.vcomp fstY) :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π hU b1 b2 eM).symm
  let e : StackInGroupoids.Hom (schemeStack D) (twoFibreProductStack p0 fstY) :=
    TauCeti.Stack.twoFiberProduct.lift p0 fstY a1 pD0 eisoZ
  let pD : StackInGroupoids.Hom (schemeStack D) (twoFibreProductStack π hU) :=
    e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p0 fstY)
  have he' : e'.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_⟩
      intro x y φ ψ _h
      exact Discrete.hom_eq
    · refine ⟨?_⟩
      intro x y σ
      rcases x with ⟨⟨a⟩⟩
      rcases y with ⟨⟨b⟩⟩
      have hι : a ≫ ι = b ≫ ι := hom_eq (yoneda.obj T0) σ.fst
      have hq : a ≫ q = b ≫ q := hom_eq (yoneda.obj U) σ.snd
      have hab : a = b := by
        apply yoneda.map_injective
        apply hpb.hom_ext
        · rw [← yoneda.map_comp, ← yoneda.map_comp, hq]
        · rw [← yoneda.map_comp, ← yoneda.map_comp, hι]
      subst hab
      refine ⟨𝟙 _, ?_⟩
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · exact Discrete.hom_eq
      · exact Discrete.hom_eq
    · refine ⟨?_⟩
      intro z
      rcases z with ⟨x, y, iz⟩
      rcases x with ⟨⟨t0⟩⟩
      rcases y with ⟨⟨u⟩⟩
      have hpt : (homOfStrongTrans (p0.vcomp π)).app (op T) t0 =
          (yoneda.map i ≫ j).app (op T) u := hom_eq M.obj iz.hom
      have hcomp : yoneda.map u ≫ (yoneda.map i ≫ j) =
          yoneda.map t0 ≫ homOfStrongTrans (p0.vcomp π) := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp]
        have hu : yonedaEquiv (yoneda.map u) = u := by
          show (yoneda.map u).app (op T) (𝟙 T) = u
          show 𝟙 T ≫ u = u
          exact CategoryTheory.Category.comp_id u
        have ht : yonedaEquiv (yoneda.map t0) = t0 := by
          show (yoneda.map t0).app (op T) (𝟙 T) = t0
          show 𝟙 T ≫ t0 = t0
          exact CategoryTheory.Category.comp_id t0
        rw [hu, ht]
        exact hpt.symm
      let dmap : T ⟶ D := yoneda.preimage (hpb.lift (yoneda.map u) (yoneda.map t0) hcomp)
      have hdι : dmap ≫ ι = t0 := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage, hpb.lift_snd]
      have hdq : dmap ≫ q = u := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage, hpb.lift_fst]
      have e1 : ((e'.app ⟨op T⟩).toFunctor.obj ⟨⟨dmap⟩⟩).fst =
          (⟨⟨t0⟩⟩ : (schemeStack T0).toSchPseudofunctor.obj ⟨op T⟩) := by
        show (⟨⟨dmap ≫ ι⟩⟩ : (schemeStack T0).toSchPseudofunctor.obj ⟨op T⟩) = ⟨⟨t0⟩⟩
        rw [hdι]
      have e2 : ((e'.app ⟨op T⟩).toFunctor.obj ⟨⟨dmap⟩⟩).snd =
          (⟨⟨u⟩⟩ : (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor.obj
            ⟨op T⟩) := by
        show (⟨⟨dmap ≫ q⟩⟩ : (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor.obj
            ⟨op T⟩) = ⟨⟨u⟩⟩
        rw [hdq]
      exact ⟨⟨⟨dmap⟩⟩, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso (eqToIso e1) (eqToIso e2)
        Discrete.hom_eq⟩⟩
  have he : e.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_⟩
      intro x y φ ψ _h
      exact Discrete.hom_eq
    · refine ⟨?_⟩
      intro x y σ
      rcases x with ⟨⟨a⟩⟩
      rcases y with ⟨⟨b⟩⟩
      have hι : a ≫ ι = b ≫ ι := hom_eq (yoneda.obj T0) σ.fst
      have hq : a ≫ q = b ≫ q := hom_eq (yoneda.obj U) σ.snd.snd
      have hab : a = b := by
        apply yoneda.map_injective
        apply hpb.hom_ext
        · rw [← yoneda.map_comp, ← yoneda.map_comp, hq]
        · rw [← yoneda.map_comp, ← yoneda.map_comp, hι]
      subst hab
      refine ⟨𝟙 _, ?_⟩
      have hΦ : ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
            p0).app ⟨op T⟩).toFunctor.map ((e.app ⟨op T⟩).toFunctor.map (𝟙 (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩))) =
          ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
            p0).app ⟨op T⟩).toFunctor.map σ := by
        have h1 : ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
              p0).app ⟨op T⟩).toFunctor.map ((e.app ⟨op T⟩).toFunctor.map (𝟙 (⟨⟨a⟩⟩ : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩))) = 𝟙 _ := by
          exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (CategoryTheory.Functor.map_id _ _)
        have h2 : ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
              p0).app ⟨op T⟩).toFunctor.map σ = 𝟙 _ := by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · exact Discrete.hom_eq
          · exact Discrete.hom_eq
        rw [h1, h2]
      exact ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
        p0).app ⟨op T⟩).toFunctor.map_injective hΦ
    · refine ⟨?_⟩
      intro z
      haveI := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e').mp he' T
      let dobj := ((e'.app ⟨op T⟩).toFunctor).objPreimage
        (((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
          p0).app ⟨op T⟩).toFunctor.obj z)
      have i : ((e'.app ⟨op T⟩).toFunctor.obj dobj) ≅
          (((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
            p0).app ⟨op T⟩).toFunctor.obj z) :=
        ((e'.app ⟨op T⟩).toFunctor).objObjPreimageIso _
      rcases dobj with ⟨⟨d⟩⟩
      have isoΦe : ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
            p0).app ⟨op T⟩).toFunctor.obj ((e.app ⟨op T⟩).toFunctor.obj ⟨⟨d⟩⟩) ≅
          ((e'.app ⟨op T⟩).toFunctor.obj ⟨⟨d⟩⟩) :=
        CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
          Discrete.hom_eq
      exact ⟨⟨⟨d⟩⟩, ⟨((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} π hU
        p0).app ⟨op T⟩).toFunctor.preimageIso (isoΦe ≪≫ i)⟩⟩
  have hRepEt : IsRepresentableWith (HoldsViaSome @Etale) pD :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he _
      (twoFibreProductSnd_isRepresentableWith p0 fstY hEt0)
  have hRepSurj : IsRepresentableWith (HoldsViaSome @Surjective) pD :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he _
      (twoFibreProductSnd_isRepresentableWith p0 fstY hSurj0)
  have hqmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (pD.vcomp sndY)
      (show (schemeStack D).toSchPseudofunctor.StrongTrans
          (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor from
        ofPresheafHom (yoneda.map q))) :=
    by
      refine ⟨?_⟩
      change Pseudofunctor.StrongTrans.Modification
        ((TauCeti.Stack.twoFiberProduct.lift p0 fstY a1 pD0 eisoZ ≫
          TauCeti.Stack.twoFiberProduct.snd p0 fstY) ≫ sndY) b2
      exact (Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p0 fstY a1 pD0 eisoZ) sndY ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} π hU b1 b2 eM).hom.as
  have hOverlap :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pD pD).vcomp (ofPresheafHom g) =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pD pD).vcomp (ofPresheafHom g) := by
    have compIso : ∀ {F G : SchPseudofunctor.{u}} {α β : F ⟶ G}
        (E : Iso (C := F ⟶ G) α β) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj b),
        ((α.app b).toFunctor.obj x) ≅ ((β.app b).toFunctor.obj x) := by
      intro F G α β E b x
      refine { hom := (E.hom.as.app b).toNatTrans.app x
               inv := (E.inv.as.app b).toNatTrans.app x
               hom_inv_id := ?_
               inv_hom_id := ?_ }
      · exact congrArg (fun m => (m.as.app b).toNatTrans.app x) E.hom_inv_id
      · exact congrArg (fun m => (m.as.app b).toNatTrans.app x) E.inv_hom_id
    apply strongTrans_eq_of_pt
    intro T ω
    rcases ω with ⟨x, y, iω⟩
    rcases x with ⟨⟨a⟩⟩
    rcases y with ⟨⟨b⟩⟩
    have iωfst : ((pD.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩).fst ≅
        ((pD.app ⟨op T⟩).toFunctor.obj ⟨⟨b⟩⟩).fst :=
      { hom := iω.hom.fst
        inv := iω.inv.fst
        hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst iω.hom_inv_id
        inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst iω.inv_hom_id }
    have iωsnd : ((pD.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩).snd ≅
        ((pD.app ⟨op T⟩).toFunctor.obj ⟨⟨b⟩⟩).snd :=
      { hom := iω.hom.snd
        inv := iω.inv.snd
        hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd iω.hom_inv_id
        inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd iω.inv_hom_id }
    have hqeq : a ≫ q = b ≫ q := by
      obtain ⟨m⟩ := hqmod
      have e1 := hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app ⟨⟨a⟩⟩)
      have e2 := hom_eq (yoneda.obj U) iωsnd.hom
      have e3 := hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app ⟨⟨b⟩⟩)
      exact e1.symm.trans (e2.trans e3)
    have hmodW : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp p0)
        ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp p0)) := by
      let EA := StackInGroupoids.yonedaEquiv T W.toStack
      have evalIso : EA.functor.obj ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp p0) ≅
          EA.functor.obj ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp p0) := by
        calc EA.functor.obj ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp p0)
            ≅ (p0.app ⟨op T⟩).toFunctor.obj ⟨⟨a ≫ ι⟩⟩ := eqToIso (by
              show (p0.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T ≫ (a ≫ ι)⟩⟩ =
                (p0.app ⟨op T⟩).toFunctor.obj ⟨⟨a ≫ ι⟩⟩
              exact congrArg (fun m : T ⟶ T0 => (p0.app ⟨op T⟩).toFunctor.obj (⟨⟨m⟩⟩ : (schemeStack T0).toSchPseudofunctor.obj ⟨op T⟩)) (CategoryTheory.Category.comp_id (a ≫ ι)))
          _ ≅ (fstY.app ⟨op T⟩).toFunctor.obj ((pD0.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩) :=
              (compIso (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π hU b1 b2 eM)
                ⟨op T⟩ ⟨⟨a⟩⟩).symm
          _ ≅ (fstY.app ⟨op T⟩).toFunctor.obj ((pD.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩) :=
              (fstY.app ⟨op T⟩).toFunctor.mapIso
                (compIso (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p0 fstY a1 pD0
                  eisoZ) ⟨op T⟩ ⟨⟨a⟩⟩).symm
          _ ≅ (fstY.app ⟨op T⟩).toFunctor.obj ((pD.app ⟨op T⟩).toFunctor.obj ⟨⟨b⟩⟩) := iωfst
          _ ≅ (fstY.app ⟨op T⟩).toFunctor.obj ((pD0.app ⟨op T⟩).toFunctor.obj ⟨⟨b⟩⟩) :=
              (fstY.app ⟨op T⟩).toFunctor.mapIso
                (compIso (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p0 fstY a1 pD0
                  eisoZ) ⟨op T⟩ ⟨⟨b⟩⟩)
          _ ≅ (p0.app ⟨op T⟩).toFunctor.obj ⟨⟨b ≫ ι⟩⟩ :=
              compIso (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π hU b1 b2 eM)
                ⟨op T⟩ ⟨⟨b⟩⟩
          _ ≅ EA.functor.obj ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp p0) :=
              (eqToIso (by
              show (p0.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T ≫ (b ≫ ι)⟩⟩ =
                (p0.app ⟨op T⟩).toFunctor.obj ⟨⟨b ≫ ι⟩⟩
              exact congrArg (fun m : T ⟶ T0 => (p0.app ⟨op T⟩).toFunctor.obj (⟨⟨m⟩⟩ : (schemeStack T0).toSchPseudofunctor.obj ⟨op T⟩)) (CategoryTheory.Category.comp_id (b ≫ ι)))).symm
      exact ⟨((asIso (EA.unitIso.hom.app _)) ≪≫ EA.inverse.mapIso evalIso ≪≫
        (asIso (EA.unitIso.inv.app _))).hom.as⟩
    have hgg : yoneda.map a ≫ g = yoneda.map b ≫ g := hinv T a b hmodW hqeq
    have hg : g.app (op T) a = g.app (op T) b := by
      have h := congrArg (fun φ : yoneda.obj T ⟶ A.obj => φ.app (op T) (𝟙 T)) hgg
      simpa using h
    exact hg
  obtain ⟨ψ, hψ, -⟩ := stackEtaleDescent_toAlgSpace pD hRepEt hRepSurj A
    (ofPresheafHom g) hOverlap
  exact ⟨pD, ψ, hqmod, hψ⟩

end HodgeAtoms.Stack
