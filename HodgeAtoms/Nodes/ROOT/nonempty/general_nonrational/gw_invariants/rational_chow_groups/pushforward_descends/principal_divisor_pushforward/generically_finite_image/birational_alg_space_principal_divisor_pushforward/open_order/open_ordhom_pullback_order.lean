module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_field_iso
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order_generic_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order_dvr_flat_local
import Hironaka.Scheme.Smooth.Origin
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- The order of a chart pullback at a point of an étale surjective chart over a codimension-one
point of a dense open scheme chart equals the scheme order of the chart-induced rational
function at that point. The equality is in `WithZero (Multiplicative ℤ)`: the left side is
`Ring.ordFrac` of the stalk at the chart point, the right side is
`AlgebraicGeometry.Scheme.ordHom` at the open-chart point, and at the zero rational function
both sides are the adjoined zero element. -/
@[blueprint "birational_alg_space.open_order.scheme_order.open_ordhom_compatibility.pullback_order"]
theorem chartPullback_ordFrac_eq_openOrdHom {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack X)
    (N : normalizationDatum X W)
    (U : Scheme.{u}) [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
    (i : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hi : representableOpenImmersion _ _ i)
    (hi_dense : DenseRange (StackPoints.ofScheme i))
    (z : U) (hcoh : Order.coheight z = 1)
    (T : Scheme.{u}) [IsLocallyNoetherian T]
    (p : StackInGroupoids.Hom (schemeStack T) N.source.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (y : T)
    [IsDomain (T.presheaf.stalk y)] [IsDiscreteValuationRing (T.presheaf.stalk y)]
    [IsNoetherianRing (T.presheaf.stalk y)] [Ring.KrullDimLE 1 (T.presheaf.stalk y)]
    (hy : StackPoints.ofScheme p y = StackPoints.ofScheme i z)
    (hcohy : Order.coheight y = 1)
    (g : substackFunctionField N.source N.sourceWhole) :
    let e := (Classical.choice
      (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi hi_dense)).1
    Ring.ordFrac (T.presheaf.stalk y)
        (chartRationalPullback X W N T p hpEt hpSurj y g) =
      AlgebraicGeometry.Scheme.ordHom z hcoh (e g) := by
  classical
  show Ring.ordFrac (T.presheaf.stalk y)
        (chartRationalPullback X W N T p hpEt hpSurj y g) =
      AlgebraicGeometry.Scheme.ordHom z hcoh
        ((Classical.choice
          (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi hi_dense)).1 g)
  -- Step 0: common refinement and generic map for the dense open chart.
  obtain ⟨O, hyO, q, hqEt, hqy, tO, htO1, htO2⟩ :=
    exists_etaleCommonRefinement_open_chart X W N U i hi z T p hpEt hpSurj y hy
  subst hqy
  obtain ⟨ρU, pWU, eU, _hDomU, hLiftU, hCoarseU, hρU, hOrdU, hDVRU, hDomU⟩ :=
    chartPullback_genericMap_of_denseOpenImmersion X W N U i hi hi_dense _ hcoh
  haveI : IsDiscreteValuationRing (U.presheaf.stalk (q ⟨y, hyO⟩)) := hDVRU
  haveI : IsDomain (U.presheaf.stalk (q ⟨y, hyO⟩)) := hDomU
  haveI : IsDomain (T.presheaf.stalk (O.ι ⟨y, hyO⟩)) :=
    inferInstanceAs (IsDomain (T.presheaf.stalk y))
  haveI : IsDiscreteValuationRing (T.presheaf.stalk (O.ι ⟨y, hyO⟩)) :=
    inferInstanceAs (IsDiscreteValuationRing (T.presheaf.stalk y))
  haveI : IsLocallyNoetherian O.toScheme := by
    have : Etale O.ι := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian O.ι
  haveI : IsIso (O.ι.stalkMap ⟨y, hyO⟩) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  let eO : T.presheaf.stalk (O.ι ⟨y, hyO⟩) ≃+* O.toScheme.presheaf.stalk ⟨y, hyO⟩ :=
    RingEquiv.ofBijective (O.ι.stalkMap ⟨y, hyO⟩).hom
      (CategoryTheory.ConcreteCategory.bijective_of_isIso _)
  haveI : IsLocalRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩) := eO.isLocalRing
  haveI : IsNoetherianRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩) :=
    isNoetherianRing_of_ringEquiv _ eO
  -- Step 1: apply the flat local DVR lemma to both étale stalk maps into the refinement stalk.
  have hEt₁Flat : (O.ι.stalkMap ⟨y, hyO⟩).hom.Flat := by
    have : Etale O.ι := inferInstance
    exact Flat.stalkMap O.ι ⟨y, hyO⟩
  have hEt₂Flat : (q.stalkMap ⟨y, hyO⟩).hom.Flat := by
    have : Etale q := hqEt
    exact Flat.stalkMap q ⟨y, hyO⟩
  have hEt₁Max : (IsLocalRing.maximalIdeal (T.presheaf.stalk (O.ι ⟨y, hyO⟩))).map
        (O.ι.stalkMap ⟨y, hyO⟩).hom =
      IsLocalRing.maximalIdeal (O.toScheme.presheaf.stalk ⟨y, hyO⟩) := by
    have : Etale O.ι := inferInstance
    exact AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale O.ι ⟨y, hyO⟩
  have hEt₂Max : (IsLocalRing.maximalIdeal (U.presheaf.stalk (q ⟨y, hyO⟩))).map
        (q.stalkMap ⟨y, hyO⟩).hom =
      IsLocalRing.maximalIdeal (O.toScheme.presheaf.stalk ⟨y, hyO⟩) := by
    have : Etale q := hqEt
    exact AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale q ⟨y, hyO⟩
  obtain ⟨hAV_dom, hAV_dvr, Fφ₁, hF₁, hOrd₁⟩ :=
    ordFrac_eq_of_flat_local_dvr (O.ι.stalkMap ⟨y, hyO⟩).hom hEt₁Flat hEt₁Max
  haveI : IsLocalHom (q.stalkMap ⟨y, hyO⟩).hom :=
    AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra q ⟨y, hyO⟩
  obtain ⟨_, _, Fφ₂, hF₂, hOrd₂⟩ :=
    ordFrac_eq_of_flat_local_dvr (q.stalkMap ⟨y, hyO⟩).hom hEt₂Flat hEt₂Max
  have : IsDomain (O.toScheme.presheaf.stalk ⟨y, hyO⟩) := hAV_dom
  have : IsDiscreteValuationRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩) := hAV_dvr
  -- Step 2: compare the two fraction-field pullbacks in the refinement stalk via the coarse space.
  have hPullEq : Fφ₁.comp (chartRationalPullback X W N T p hpEt hpSurj (O.ι ⟨y, hyO⟩)) =
      Fφ₂.comp ρU := by
    obtain ⟨ρ₁, pW₁, e₁, hDom₁, hLift₁, hCoarse₁, hρ₁⟩ :=
      chartRationalPullback_genericMap X W N T p hpEt hpSurj (O.ι ⟨y, hyO⟩)
    have hEq₁ : chartRationalPullback X W N T p hpEt hpSurj (O.ι ⟨y, hyO⟩) = ρ₁ :=
      (chartRationalPullback_existsUnique X W N T p hpEt hpSurj (O.ι ⟨y, hyO⟩)).unique
        (chartRationalPullback_existsUnique X W N T p hpEt hpSurj (O.ι ⟨y, hyO⟩)).choose_spec.1
        (chartRationalPullback_representedValue X W N T p hpEt hpSurj (O.ι ⟨y, hyO⟩)
          ρ₁ pW₁ e₁ hDom₁ hLift₁ hCoarse₁ hρ₁)
    rw [hEq₁]
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    let : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    let : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let : IsAffine AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
    let M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} := AS.1.left
    let π_S : StackInGroupoids.Hom N.sourceWhole.W.toStack (ofAlgSpace M) := AS.2.1.left
    let V_S : Scheme.{u} := AS.2.2.1
    let j_S : yoneda.obj V_S ⟶ M.obj := AS.2.2.2.1
    have hj_S : (@IsOpenImmersion).presheaf j_S := AS.2.2.2.2.2.2.2.2.2.1
    have : Mono j_S := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hj_S
      intro _ _ g _
      exact inferInstance
    let algV : O.toScheme.presheaf.stalk ⟨y, hyO⟩ ⟶
        CommRingCat.of (FractionRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩)) :=
      CommRingCat.ofHom (algebraMap (O.toScheme.presheaf.stalk ⟨y, hyO⟩)
        (FractionRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩)))
    let alg₁ : T.presheaf.stalk (O.ι ⟨y, hyO⟩) ⟶
        CommRingCat.of (FractionRing (T.presheaf.stalk (O.ι ⟨y, hyO⟩))) :=
      CommRingCat.ofHom
        (algebraMap (T.presheaf.stalk (O.ι ⟨y, hyO⟩))
          (FractionRing (T.presheaf.stalk (O.ι ⟨y, hyO⟩))))
    let alg₂ : U.presheaf.stalk (q ⟨y, hyO⟩) ⟶
        CommRingCat.of (FractionRing (U.presheaf.stalk (q ⟨y, hyO⟩))) :=
      CommRingCat.ofHom
        (algebraMap (U.presheaf.stalk (q ⟨y, hyO⟩))
          (FractionRing (U.presheaf.stalk (q ⟨y, hyO⟩))))
    let fF₁ : CommRingCat.of (FractionRing (T.presheaf.stalk (O.ι ⟨y, hyO⟩))) ⟶
        CommRingCat.of (FractionRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩)) :=
      CommRingCat.ofHom Fφ₁
    let fF₂ : CommRingCat.of (FractionRing (U.presheaf.stalk (q ⟨y, hyO⟩))) ⟶
        CommRingCat.of (FractionRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩)) :=
      CommRingCat.ofHom Fφ₂
    let T_V : Scheme.{u} := Spec (.of (FractionRing (O.toScheme.presheaf.stalk ⟨y, hyO⟩)))
    let η_V : T_V ⟶ O.toScheme := Spec.map algV ≫ O.toScheme.fromSpecStalk ⟨y, hyO⟩
    let η₁ : Spec (.of (FractionRing (T.presheaf.stalk (O.ι ⟨y, hyO⟩)))) ⟶ T :=
      Spec.map alg₁ ≫ T.fromSpecStalk (O.ι ⟨y, hyO⟩)
    let η₂ : Spec (.of (FractionRing (U.presheaf.stalk (q ⟨y, hyO⟩)))) ⟶ U :=
      Spec.map alg₂ ≫ U.fromSpecStalk (q ⟨y, hyO⟩)
    have hη_compat₁ : Spec.map fF₁ ≫ η₁ = η_V ≫ O.ι := by
      have hcomm : alg₁ ≫ fF₁ = O.ι.stalkMap ⟨y, hyO⟩ ≫ algV :=
        CommRingCat.hom_ext (RingHom.ext hF₁)
      calc Spec.map fF₁ ≫ η₁
          = (Spec.map fF₁ ≫ Spec.map alg₁) ≫ T.fromSpecStalk (O.ι ⟨y, hyO⟩) := by
              simp [η₁, Category.assoc]
        _ = Spec.map (alg₁ ≫ fF₁) ≫ T.fromSpecStalk (O.ι ⟨y, hyO⟩) := by
              rw [Spec.map_comp alg₁ fF₁]
        _ = Spec.map (O.ι.stalkMap ⟨y, hyO⟩ ≫ algV) ≫ T.fromSpecStalk (O.ι ⟨y, hyO⟩) := by
              rw [hcomm]
        _ = Spec.map algV ≫ (Spec.map (O.ι.stalkMap ⟨y, hyO⟩) ≫
              T.fromSpecStalk (O.ι ⟨y, hyO⟩)) := by
              rw [Spec.map_comp (O.ι.stalkMap ⟨y, hyO⟩) algV, Category.assoc]
        _ = η_V ≫ O.ι := by
              have h := Scheme.SpecMap_stalkMap_fromSpecStalk (f := O.ι) (x := ⟨y, hyO⟩)
              simp only [η_V, ← Category.assoc, h]
    have hη_compat₂ : Spec.map fF₂ ≫ η₂ = η_V ≫ q := by
      have hcomm : alg₂ ≫ fF₂ = q.stalkMap ⟨y, hyO⟩ ≫ algV :=
        CommRingCat.hom_ext (RingHom.ext hF₂)
      calc Spec.map fF₂ ≫ η₂
          = (Spec.map fF₂ ≫ Spec.map alg₂) ≫ U.fromSpecStalk (q ⟨y, hyO⟩) := by
              simp [η₂, Category.assoc]
        _ = Spec.map (alg₂ ≫ fF₂) ≫ U.fromSpecStalk (q ⟨y, hyO⟩) := by
              rw [Spec.map_comp alg₂ fF₂]
        _ = Spec.map (q.stalkMap ⟨y, hyO⟩ ≫ algV) ≫ U.fromSpecStalk (q ⟨y, hyO⟩) := by
              rw [hcomm]
        _ = Spec.map algV ≫ (Spec.map (q.stalkMap ⟨y, hyO⟩) ≫
              U.fromSpecStalk (q ⟨y, hyO⟩)) := by
              rw [Spec.map_comp (q.stalkMap ⟨y, hyO⟩) algV, Category.assoc]
        _ = η_V ≫ q := by
              have h := Scheme.SpecMap_stalkMap_fromSpecStalk (f := q) (x := ⟨y, hyO⟩)
              simp only [η_V, ← Category.assoc, h]
    have he_eq : Spec.map fF₁ ≫ e₁ = Spec.map fF₂ ≫ eU := by
      apply yoneda.map_injective
      apply (cancel_mono j_S).mp
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      obtain ⟨μC₁⟩ := hCoarse₁
      obtain ⟨μC₂⟩ := hCoarseU
      obtain ⟨μL₁⟩ := hLift₁
      obtain ⟨μL₂⟩ := hLiftU
      obtain ⟨μr₁⟩ := htO1
      obtain ⟨μr₂⟩ := htO2
      let w₁ : (schemeStack (Spec (.of (FractionRing (T.presheaf.stalk (O.ι ⟨y, hyO⟩)))))).toSchPseudofunctor.obj ⟨op T_V⟩ :=
        ⟨⟨Spec.map fF₁⟩⟩
      let w₂ : (schemeStack (Spec (.of (FractionRing (U.presheaf.stalk (q ⟨y, hyO⟩)))))).toSchPseudofunctor.obj ⟨op T_V⟩ :=
        ⟨⟨Spec.map fF₂⟩⟩
      have hC1 : pt M.obj ((π_S.app ⟨op T_V⟩).toFunctor.obj
            ((pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₁ ≫ η₁⟩⟩)) =
          j_S.app (op T_V) (Spec.map fF₁ ≫ e₁) :=
        hom_eq M.obj ((μC₁.app ⟨op T_V⟩).toNatTrans.app w₁)
      have hC2 : pt M.obj ((π_S.app ⟨op T_V⟩).toFunctor.obj
            ((pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₂ ≫ η₂⟩⟩)) =
          j_S.app (op T_V) (Spec.map fF₂ ≫ eU) :=
        hom_eq M.obj ((μC₂.app ⟨op T_V⟩).toNatTrans.app w₂)
      rw [← hC1, ← hC2]
      have hpt1 : (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₁ ≫ η₁⟩⟩ =
          (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ O.ι⟩⟩ := by rw [hη_compat₁]
      have hpt2 : (pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₂ ≫ η₂⟩⟩ =
          (pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ q⟩⟩ := by rw [hη_compat₂]
      rw [hpt1, hpt2]
      let obj₁ := (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ O.ι⟩⟩
      let obj₂ := (pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ q⟩⟩
      let ιS := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
      let fL1 : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₁ ⟶ (p.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ O.ι⟩⟩ :=
        (μL₁.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V ≫ O.ι⟩⟩
      let fL2 : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₂ ⟶ (i.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ q⟩⟩ :=
        (μL₂.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V ≫ q⟩⟩
      let fr1 : (tO.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V⟩⟩ ⟶ (p.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ O.ι⟩⟩ :=
        (μr₁.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V⟩⟩
      let fr2 : (tO.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V⟩⟩ ⟶ (i.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ q⟩⟩ :=
        (μr₂.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V⟩⟩
      have hIso_fr1 : IsIso fr1 := (N.source.X.isGroupoid T_V).all_isIso fr1
      have hIso_fL2 : IsIso fL2 := (N.source.X.isGroupoid T_V).all_isIso fL2
      let fS : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₁ ⟶ (ιS.app ⟨op T_V⟩).toFunctor.obj obj₂ :=
        fL1 ≫ @inv _ _ _ _ fr1 hIso_fr1 ≫ fr2 ≫ @inv _ _ _ _ fL2 hIso_fL2
      let fW : obj₁ ⟶ obj₂ := ObjectProperty.homMk fS
      exact hom_eq M.obj ((π_S.app ⟨op T_V⟩).toFunctor.map fW)
    have : IsFractionRing Γ(V_S, ⊤) V_S.functionField :=
      functionField_isFractionRing_of_isAffineOpen V_S ⊤ (isAffineOpen_top V_S)
    refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(V_S, ⊤)) (RingHom.ext fun r => ?_)
    change Fφ₁ (ρ₁ (V_S.germToFunctionField ⊤ r)) = Fφ₂ (ρU (V_S.germToFunctionField ⊤ r))
    rw [hρ₁ r, hρU r]
    have hΓ : ∀ {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
        (e : Spec (.of R) ⟶ V_S),
        g ((Scheme.ΓSpecIso (.of R)).hom (e.appTop r)) =
          (Scheme.ΓSpecIso (.of S)).hom ((Spec.map (CommRingCat.ofHom g) ≫ e).appTop r) := by
      intro R S _ _ g e
      have hnat := congrArg (fun m => m (e.appTop r))
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g)))
      rw [Scheme.Hom.comp_appTop]
      exact hnat.symm
    rw [hΓ Fφ₁ e₁, hΓ Fφ₂ eU]
    exact congrArg (fun m : T_V ⟶ V_S => (Scheme.ΓSpecIso _).hom (m.appTop r)) he_eq
  -- Step 3: combine the order comparisons.
  calc Ring.ordFrac (T.presheaf.stalk y)
          (chartRationalPullback X W N T p hpEt hpSurj y g)
      = Ring.ordFrac (O.toScheme.presheaf.stalk ⟨y, hyO⟩)
          (Fφ₁ (chartRationalPullback X W N T p hpEt hpSurj (O.ι ⟨y, hyO⟩) g)) :=
        (hOrd₁ _).symm
    _ = Ring.ordFrac (O.toScheme.presheaf.stalk ⟨y, hyO⟩) (Fφ₂ (ρU g)) :=
        congrArg (Ring.ordFrac (O.toScheme.presheaf.stalk ⟨y, hyO⟩))
          (RingHom.congr_fun hPullEq g)
    _ = Ring.ordFrac (U.presheaf.stalk (q ⟨y, hyO⟩)) (ρU g) := hOrd₂ _
    _ = AlgebraicGeometry.Scheme.ordHom (q ⟨y, hyO⟩) hcoh
          ((Classical.choice
            (denseOpenFieldEquiv N.source N.sourceWhole N.source_is_whole U i hi hi_dense)).1 g) :=
        hOrdU g

end HodgeAtoms.Stack
