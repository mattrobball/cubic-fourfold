module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Compatibility of the chart composite `K → κ(W) → κ(S) → Frac(O_{U,u})` with the canonical
base-ring map to the stalk fraction ring given by the structure morphism of `U` induced by the
chart `p` and the structure of the normalization source. -/
@[blueprint "flat_pullback_chart_uniformizer_k_compat"]
theorem chartComposite_eq_canonicalStalkFraction (K : Type u) [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack X)
    (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
    [IsDomain (U.presheaf.stalk u)]
    (ιF : K →+* substackFunctionField X W)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    (hιF : ∀ c : K, ιF c =
      ((selectedCoarseDenseAffineOpen X W).2.2.1.germToFunctionField ⊤)
        ((yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
            (selectedCoarseDenseAffineOpen X W).1.hom.hom)).appTop.hom
          (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)))
    (fU : U ⟶ Spec (CommRingCat.of K))
    (hfU : fU = N.source.str ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :
    ((chartRationalPullback X W N U p hEt hSurj u).comp
        N.fieldIso.toRingHom).comp ιF =
      (algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))).comp
        (@Scheme.baseRingToStalk K _ U ⟨fU⟩ u) := by
  classical
  let AW := selectedCoarseDenseAffineOpen X W
  let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
  letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  letI : Nonempty AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  letI : Nonempty AW.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.1
  -- The structure maps of the selected dense affine opens to `Spec K`.
  let sW : AW.2.2.1 ⟶ Spec (CommRingCat.of K) :=
    yoneda.preimage (AW.2.2.2.1 ≫ AW.1.hom.hom)
  let sS : AS.2.2.1 ⟶ Spec (CommRingCat.of K) :=
    yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom)
  let η : Spec (.of (FractionRing (U.presheaf.stalk u))) ⟶ U :=
    Spec.map (CommRingCat.ofHom
      (algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u)))) ≫
      U.fromSpecStalk u
  -- The identity object of `schemeStack T` over `T`.
  let idObj : ∀ (T : Scheme.{u}), (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
    fun T => show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
  -- `str` is constant on morphisms in a fibre (the fibre of `h_{Spec K}` is discrete).
  have str_hom : ∀ {Y : StackOver (Spec (CommRingCat.of K))} {T : Scheme.{u}}
      {x y : Y.X.toSchPseudofunctor.obj (.mk (op T))} (f : x ⟶ y), Y.str x = Y.str y := by
    intro Y T x y f
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((Y.toBase.app (.mk (op T))).toFunctor.map f)
  -- `str` of a base-changed object is the composite with the base-change map.
  have str_map : ∀ {Y : StackOver (Spec (CommRingCat.of K))} {T0 T : Scheme.{u}}
      (ηm : T0 ⟶ T) (y : Y.X.toSchPseudofunctor.obj (.mk (op T))),
      Y.str ((Y.X.toSchPseudofunctor.map ηm.op.toLoc).toFunctor.obj y) = ηm ≫ Y.str y := by
    intro Y T0 T ηm y
    have hnat := (Cat.Hom.toNatIso (Y.toBase.naturality ηm.op.toLoc)).inv.app y
    have hpt := Pseudofunctor.ofPresheaf.eq_of_hom hnat
    erw [Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj] at hpt
    refine hpt.symm.trans ?_
    show (yoneda.obj (Spec (CommRingCat.of K))).map ηm.op
        (Pseudofunctor.ofPresheaf.objEquiv (op T) ((Y.toBase.app (.mk (op T))).toFunctor.obj y)) =
      ηm ≫ Pseudofunctor.ofPresheaf.objEquiv (op T) ((Y.toBase.app (.mk (op T))).toFunctor.obj y)
    simp
  -- `str` of an object coming from a scheme via an open immersion into an algebraic space.
  have ofPresheaf_str : ∀ {T V : Scheme.{u}} (φ : T ⟶ V)
      (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
        (Spec (CommRingCat.of K))))
      (j : yoneda.obj V ⟶ M.left.obj),
      (StackOver.ofAlgSpace M).str
          (((ofPresheafHom (yoneda.map φ ≫ j)).app (.mk (op T))).toFunctor.obj (idObj T)) =
        φ ≫ yoneda.preimage (j ≫ M.hom.hom) := by
    intro T V φ M j
    rw [StackOver.ofAlgSpace_str M
      (((ofPresheafHom (yoneda.map φ ≫ j)).app (.mk (op T))).toFunctor.obj (idObj T))]
    have hpt : pt M.left.obj
        (((ofPresheafHom (yoneda.map φ ≫ j)).app (.mk (op T))).toFunctor.obj (idObj T)) =
        j.app (op T) φ := rfl
    rw [hpt]
    have hψ : yoneda.map (yoneda.preimage (j ≫ M.hom.hom)) = j ≫ M.hom.hom :=
      Functor.map_preimage _ _
    have hR : φ ≫ yoneda.preimage (j ≫ M.hom.hom)
        = (yoneda.map φ ≫ (j ≫ M.hom.hom)).app (op T) (𝟙 T) := by
      have e1 : yoneda.map (φ ≫ yoneda.preimage (j ≫ M.hom.hom))
          = yoneda.map φ ≫ (j ≫ M.hom.hom) :=
        (Functor.map_comp yoneda φ (yoneda.preimage (j ≫ M.hom.hom))).trans
          (congrArg (fun β => yoneda.map φ ≫ β) hψ)
      have e2 := congrArg yonedaEquiv e1
      simp only [yonedaEquiv_apply, yoneda_map_app] at e2
      exact e2
    rw [hR]
    simp
    rfl
  -- Pulling a germ back along a dominant map is the germ of the pullback.
  have germ_appTop : ∀ {T V : Scheme.{u}} [AlgebraicGeometry.IsIntegral T] [AlgebraicGeometry.IsIntegral V] (φ : T ⟶ V)
      [IsDominant φ] (r : V.presheaf.obj (op ⊤)),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ).hom
          (V.germToFunctionField ⊤ r) =
        T.germToFunctionField ⊤ (φ.appTop.hom r) := by
    intro T V _ _ φ _ r
    have h := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_germToFunctionField φ ⊤ ⊤ (by simp)) r
    simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply,
      TopCat.Presheaf.germ_res_apply] at h
    exact h.symm
  -- Claim A: `fieldIso` sends the canonical element of `κ(W)` coming from `K` to the
  -- canonical element of `κ(S)` coming from `K`.
  have hA : ∀ c : K, N.fieldIso (ιF c) =
      AS.2.2.1.germToFunctionField ⊤
        (sS.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)) := by
    have hpb := N.fieldIso_pullback
    rw [normalizationFieldPullback_eq] at hpb
    obtain ⟨_, _, _, _, ⟨U2, T, a, i, g, hTint, hiDom, hgDom, tProd, _htEtP, _htSurjP, tOpen, tS,
      _htOpenEt, _htSEt, hmod1, hmod2, hmod3, hmod4, hEq⟩⟩ := hpb
    haveI := hTint
    haveI := hiDom
    haveI := hgDom
    obtain ⟨Γ1⟩ := hmod1
    obtain ⟨Γ2⟩ := hmod2
    obtain ⟨Γ3⟩ := hmod3
    obtain ⟨Γ4⟩ := hmod4
    let xOpen : N.birationalOpen.X.toSchPseudofunctor.obj (.mk (op T)) :=
      (tOpen.app (.mk (op T))).toFunctor.obj (idObj T)
    let xSwhole : N.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
      (tS.app (.mk (op T))).toFunctor.obj (idObj T)
    let xW : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)) :=
      (N.birationalOpenMap.left.app (.mk (op T))).toFunctor.obj xOpen
    let z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} N.nu.left N.birationalOpenMap.left).obj
        (.mk (op T)) :=
      (((ofPresheafHom (yoneda.map a)).vcomp tProd).app (.mk (op T))).toFunctor.obj (idObj T)
    let inclS := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
    have key : N.source.str z.fst = N.birationalOpen.str z.snd := by
      have e1 : (W.W.toStackOver X).str
            ((N.nu.left.app (.mk (op T))).toFunctor.obj z.fst) =
          (W.W.toStackOver X).str
            ((N.birationalOpenMap.left.app (.mk (op T))).toFunctor.obj z.snd) :=
        str_hom z.iso.hom
      have e2 := StackOver.Hom.str_app N.nu T z.fst
      have e3 := StackOver.Hom.str_app N.birationalOpenMap T z.snd
      exact e2.symm.trans (e1.trans e3)
    have hβS : N.source.str ((inclS.app (.mk (op T))).toFunctor.obj xSwhole) =
        (N.sourceWhole.W.toStackOver N.source).str xSwhole :=
      StackOver.Hom.str_app (ClosedSubstack.inclusionOver N.source N.sourceWhole.W) T xSwhole
    have hβS' : (N.sourceWhole.W.toStackOver N.source).str xSwhole = i ≫ sS := by
      have stepΓ := str_hom (Y := StackOver.ofAlgSpace AS.1)
        ((Γ4.app (.mk (op T))).toNatTrans.app (idObj T))
      have stepπ := StackOver.Hom.str_app AS.2.1 T xSwhole
      have stepof := ofPresheaf_str i AS.1 AS.2.2.2.1
      exact stepπ.symm.trans (stepΓ.trans stepof)
    have hβV : N.birationalOpen.str xOpen = g ≫ sW := by
      have stepΓ := str_hom (Y := StackOver.ofAlgSpace AW.1)
        ((Γ3.app (.mk (op T))).toNatTrans.app (idObj T))
      have stepπ := StackOver.Hom.str_app AW.2.1 T xW
      have stepo := StackOver.Hom.str_app N.birationalOpenMap T xOpen
      have stepof := ofPresheaf_str g AW.1 AW.2.2.2.1
      exact stepo.symm.trans (stepπ.symm.trans (stepΓ.trans stepof))
    have hβ : N.source.str ((inclS.app (.mk (op T))).toFunctor.obj xSwhole) =
        N.birationalOpen.str xOpen := by
      have stepΓ2 := str_hom (Y := N.source)
        ((Γ2.app (.mk (op T))).toNatTrans.app (idObj T))
      have stepΓ1 := str_hom (Y := N.birationalOpen)
        ((Γ1.app (.mk (op T))).toNatTrans.app (idObj T))
      exact stepΓ2.trans (key.trans stepΓ1)
    have hscheme : i ≫ sS = g ≫ sW :=
      hβS'.symm.trans (hβS.symm.trans (hβ.trans hβV))
    intro c
    have hc : ιF c = AW.2.2.1.germToFunctionField ⊤
        (sW.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)) := hιF c
    refine RingHom.injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom ?_
    calc (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom (N.fieldIso (ιF c))
        = (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom
            (N.fieldIso (AW.2.2.1.germToFunctionField ⊤
              (sW.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)))) := by
          rw [hc]
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom
            (AW.2.2.1.germToFunctionField ⊤
              (sW.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c))) :=
          hEq _
      _ = T.germToFunctionField ⊤
            ((g ≫ sW).appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)) :=
          germ_appTop g _
      _ = T.germToFunctionField ⊤
            ((i ≫ sS).appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)) := by
          rw [hscheme]
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom
            (AS.2.2.1.germToFunctionField ⊤
              (sS.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c))) :=
          (germ_appTop i _).symm
  obtain ⟨ρ, pW, e, hDom, hLift, hCoarse, hρ⟩ :=
    chartRationalPullback_genericMap X W N U p hEt hSurj u
  have hEq : ρ = chartRationalPullback X W N U p hEt hSurj u :=
    (chartRationalPullback_existsUnique X W N U p hEt hSurj u).unique
      (chartRationalPullback_representedValue X W N U p hEt hSurj u ρ pW e hDom hLift hCoarse hρ)
      (chartRationalPullback_existsUnique X W N U p hEt hSurj u).choose_spec.1
  -- Claim B: the generic point of the chart and the structure maps to `Spec K` agree.
  have hB : e ≫ sS = η ≫ fU := by
    obtain ⟨Γ⟩ := hCoarse
    obtain ⟨Γl⟩ := hLift
    let T0 : Scheme.{u} := Spec (.of (FractionRing (U.presheaf.stalk u)))
    let xη : (schemeStack U).toSchPseudofunctor.obj (.mk (op T0)) :=
      ((ofPresheafHom (yoneda.map η)).app (.mk (op T0))).toFunctor.obj (idObj T0)
    let x2 : N.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op T0)) :=
      (pW.app (.mk (op T0))).toFunctor.obj xη
    let x3 : (StackOver.ofAlgSpace AS.1).X.toSchPseudofunctor.obj (.mk (op T0)) :=
      (AS.2.1.left.app (.mk (op T0))).toFunctor.obj x2
    let x4 : N.source.X.toSchPseudofunctor.obj (.mk (op T0)) :=
      (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left).app
        (.mk (op T0))).toFunctor.obj x2
    let x5 : N.source.X.toSchPseudofunctor.obj (.mk (op T0)) :=
      (p.app (.mk (op T0))).toFunctor.obj xη
    have hΓ : (StackOver.ofAlgSpace AS.1).str x3 =
        (StackOver.ofAlgSpace AS.1).str
          (((ofPresheafHom (yoneda.map e ≫ AS.2.2.2.1)).app (.mk (op T0))).toFunctor.obj
            (idObj T0)) :=
      str_hom ((Γ.app (.mk (op T0))).toNatTrans.app (idObj T0))
    have hof := ofPresheaf_str e AS.1 AS.2.2.2.1
    have step1 : (StackOver.ofAlgSpace AS.1).str x3 =
        (N.sourceWhole.W.toStackOver N.source).str x2 :=
      StackOver.Hom.str_app AS.2.1 T0 x2
    have step2 : (N.sourceWhole.W.toStackOver N.source).str x2 = N.source.str x4 :=
      (StackOver.Hom.str_app (ClosedSubstack.inclusionOver N.source N.sourceWhole.W) T0 x2).symm
    have step3 : N.source.str x4 = N.source.str x5 :=
      str_hom ((Γl.app (.mk (op T0))).toNatTrans.app xη)
    have hx1 : xη = ((schemeStack U).toSchPseudofunctor.map η.op.toLoc).toFunctor.obj (idObj U) :=
      rfl
    have step4 : N.source.str x5 = η ≫ fU := by
      show N.source.str ((p.app (.mk (op T0))).toFunctor.obj xη) = η ≫ fU
      rw [hx1]
      have hnat := (Cat.Hom.toNatIso (p.naturality η.op.toLoc)).inv.app (idObj U)
      have hstr := str_hom (Y := N.source) hnat
      erw [← hstr, str_map]
      show η ≫ N.source.str ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = η ≫ fU
      rw [← hfU]
    exact (hΓ.trans hof).symm.trans (step1.trans (step2.trans (step3.trans step4)))
  ext c
  have h1 : chartRationalPullback X W N U p hEt hSurj u (N.fieldIso (ιF c)) =
      (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk u)))).hom.hom
        ((e ≫ sS).appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)) := by
    rw [← hEq, hA c, hρ, Scheme.Hom.comp_appTop]
    rfl
  have L1 : ∀ s : U.presheaf.obj (op ⊤),
      algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))
          (U.presheaf.germ ⊤ u trivial s) =
        (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk u)))).hom.hom (η.appTop.hom s) := by
    intro s
    have h1 : η.appTop.hom s =
        (Spec.map (CommRingCat.ofHom
          (algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))))).appTop.hom
          ((U.fromSpecStalk u).appTop.hom s) := rfl
    rw [h1, Scheme.fromSpecStalk_appTop]
    have htmap : (Spec (U.presheaf.stalk u)).presheaf.map
          (homOfLE (le_top : (U.fromSpecStalk u) ⁻¹ᵁ ⊤ ≤ ⊤)).op
          (((Scheme.ΓSpecIso (U.presheaf.stalk u)).inv).hom
            ((U.presheaf.germ ⊤ u trivial).hom s)) =
        (((Scheme.ΓSpecIso (U.presheaf.stalk u)).inv).hom
          ((U.presheaf.germ ⊤ u trivial).hom s)) := by
      have e : (homOfLE (le_top : (U.fromSpecStalk u) ⁻¹ᵁ ⊤ ≤ ⊤)) = 𝟙 ⊤ :=
        Subsingleton.elim _ _
      rw [e]
      rfl
    erw [htmap]
    change algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))
        ((U.presheaf.germ ⊤ u trivial).hom s) =
      (((Spec.map (CommRingCat.ofHom
          (algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))))).appTop ≫
        (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk u)))).hom).hom)
        (((Scheme.ΓSpecIso (U.presheaf.stalk u)).inv).hom
          ((U.presheaf.germ ⊤ u trivial).hom s))
    rw [Scheme.ΓSpecIso_naturality]
    simp
    exact (ConcreteCategory.congr_hom
      (Iso.inv_hom_id (Scheme.ΓSpecIso (U.presheaf.stalk u)))
      ((U.presheaf.germ ⊤ u trivial).hom s)).symm
  have h2 : algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))
        ((@Scheme.baseRingToStalk K _ U ⟨fU⟩ u) c) =
      (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk u)))).hom.hom
        ((η ≫ fU).appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c)) := by
    rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply, L1]
    congr 1
  show chartRationalPullback X W N U p hEt hSurj u (N.fieldIso (ιF c)) =
    algebraMap (U.presheaf.stalk u) (FractionRing (U.presheaf.stalk u))
      ((@Scheme.baseRingToStalk K _ U ⟨fU⟩ u) c)
  rw [h1, h2, hB]

end HodgeAtoms.Stack.IntegralSubstack
