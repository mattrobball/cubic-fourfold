module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The fibre product of two chart objects over a common chart object, taken in the
etale site and then given the chart scheme which is the fibre product of the two chart
schemes over the common chart scheme: the projections compose to the given arrows, and
the induced chart maps are the two fibre-product projections. -/
private theorem chartRealization_compat_pullback_chart (X : AlgSpace.{u})
    {Cp Cq B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (κp : Cp ⟶ B') (κq : Cq ⟶ B') :
    ∃ (D : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
      (πp : D ⟶ Cp) (πq : D ⟶ Cq),
      πp ≫ κp = πq ≫ κq ∧
      ∀ {S : Scheme.{u}} (a : S ⟶ Cp.U) (b : S ⟶ Cq.U),
        a ≫ AlgSpace.ofScheme.preimage (Cp.chart.inv ≫ κp.hom.φ ≫ B'.chart.hom) =
          b ≫ AlgSpace.ofScheme.preimage (Cq.chart.inv ≫ κq.hom.φ ≫ B'.chart.hom) →
        ∃ tU : S ⟶ D.U,
          tU ≫ AlgSpace.ofScheme.preimage (D.chart.inv ≫ πp.hom.φ ≫ Cp.chart.hom) = a ∧
          tU ≫ AlgSpace.ofScheme.preimage (D.chart.inv ≫ πq.hom.φ ≫ Cq.chart.hom) = b := by
  let Ps := (ofAlgSpace X).toSchPseudofunctor
  obtain ⟨P, π₁, π₂, hπ, ⟨hlim, hPB⟩⟩ := underlyingPresheafOverlapPullback Ps
    Cp.object Cq.object B'.object κp.hom κq.hom
  let chartIso : ∀ C : InducedCategory (AlgebraicSpaceEtaleObject Ps)
      (fun A : SchemeChartEtaleObjectData Ps => A.object),
      (SchemeChartEtaleObjectData.object C).V.obj ≅ yoneda.obj C.U :=
    fun C => (ObjectProperty.ι _).mapIso (SchemeChartEtaleObjectData.chart C)
  have hMapYoneda : ∀ (C E : InducedCategory (AlgebraicSpaceEtaleObject Ps)
      (fun A : SchemeChartEtaleObjectData Ps => A.object)) (κ : C ⟶ E),
      yoneda.map (AlgSpace.ofScheme.preimage (C.chart.inv ≫ κ.hom.φ ≫ E.chart.hom)) =
        (chartIso C).inv ≫ (EtaleSiteHom.φ κ.hom).hom ≫ (chartIso E).hom := by
    intro C E κ
    rw [← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
    rfl
  set hMp : Cp.U ⟶ B'.U := AlgSpace.ofScheme.preimage
    (Cp.chart.inv ≫ κp.hom.φ ≫ B'.chart.hom) with hhMp
  set hMq : Cq.U ⟶ B'.U := AlgSpace.ofScheme.preimage
    (Cq.chart.inv ≫ κq.hom.φ ≫ B'.chart.hom) with hhMq
  have hPB2 : IsPullback (yoneda.map (Limits.pullback.fst hMp hMq))
      (yoneda.map (Limits.pullback.snd hMp hMq)) (yoneda.map hMp) (yoneda.map hMq) :=
    IsPullback.of_isLimit (Limits.isLimitPullbackConeMapOfIsLimit yoneda
      Limits.pullback.condition (Limits.pullbackIsPullback _ _))
  have hagreeα : ((EtaleSiteHom.φ π₁).hom ≫ (chartIso Cp).hom) ≫ yoneda.map hMp
      = ((EtaleSiteHom.φ π₂).hom ≫ (chartIso Cq).hom) ≫ yoneda.map hMq := by
    have hπφ : (EtaleSiteHom.φ π₁).hom ≫ (EtaleSiteHom.φ κp.hom).hom =
        (EtaleSiteHom.φ π₂).hom ≫ (EtaleSiteHom.φ κq.hom).hom :=
      congrArg (fun φ => φ.hom) (congrArg EtaleSiteHom.φ hπ)
    rw [hhMp, hhMq, hMapYoneda Cp B' κp, hMapYoneda Cq B' κq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Category.assoc, hπφ]
  have hagreeβ : (yoneda.map (Limits.pullback.fst hMp hMq) ≫ (chartIso Cp).inv) ≫
        (EtaleSiteHom.φ κp.hom).hom
      = (yoneda.map (Limits.pullback.snd hMp hMq) ≫ (chartIso Cq).inv) ≫
        (EtaleSiteHom.φ κq.hom).hom := by
    have keyp : (chartIso Cp).inv ≫ (EtaleSiteHom.φ κp.hom).hom =
        yoneda.map hMp ≫ (chartIso B').inv := by
      rw [hhMp, hMapYoneda Cp B' κp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    have keyq : (chartIso Cq).inv ≫ (EtaleSiteHom.φ κq.hom).hom =
        yoneda.map hMq ≫ (chartIso B').inv := by
      rw [hhMq, hMapYoneda Cq B' κq]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    calc (yoneda.map (Limits.pullback.fst hMp hMq) ≫ (chartIso Cp).inv) ≫
          (EtaleSiteHom.φ κp.hom).hom
        = yoneda.map (Limits.pullback.fst hMp hMq) ≫
          (yoneda.map hMp ≫ (chartIso B').inv) := by
          rw [Category.assoc, keyp]
      _ = yoneda.map (Limits.pullback.fst hMp hMq ≫ hMp) ≫ (chartIso B').inv := by
          rw [← Category.assoc, ← yoneda.map_comp]
      _ = yoneda.map (Limits.pullback.snd hMp hMq ≫ hMq) ≫ (chartIso B').inv := by
          rw [Limits.pullback.condition]
      _ = yoneda.map (Limits.pullback.snd hMp hMq) ≫
          (yoneda.map hMq ≫ (chartIso B').inv) := by
          rw [yoneda.map_comp, Category.assoc]
      _ = (yoneda.map (Limits.pullback.snd hMp hMq) ≫ (chartIso Cq).inv) ≫
          (EtaleSiteHom.φ κq.hom).hom := by
          rw [← keyq, ← Category.assoc]
  set αPS : P.V.obj ⟶ yoneda.obj (Limits.pullback hMp hMq) :=
    hPB2.lift ((EtaleSiteHom.φ π₁).hom ≫ (chartIso Cp).hom)
      ((EtaleSiteHom.φ π₂).hom ≫ (chartIso Cq).hom) hagreeα with hαPS
  set βPS : yoneda.obj (Limits.pullback hMp hMq) ⟶ P.V.obj :=
    hPB.lift (yoneda.map (Limits.pullback.fst hMp hMq) ≫ (chartIso Cp).inv)
      (yoneda.map (Limits.pullback.snd hMp hMq) ≫ (chartIso Cq).inv) hagreeβ with hβPS
  have hαβ : αPS ≫ βPS = 𝟙 P.V.obj := by
    rw [hαPS, hβPS]
    apply hPB.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, IsPullback.lift_fst,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, IsPullback.lift_snd, ← Category.assoc, IsPullback.lift_snd,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have hβα : βPS ≫ αPS = 𝟙 (yoneda.obj (Limits.pullback hMp hMq)) := by
    rw [hαPS, hβPS]
    apply hPB2.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, IsPullback.lift_fst,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, IsPullback.lift_snd, ← Category.assoc, IsPullback.lift_snd,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  let isoPS : P.V.obj ≅ yoneda.obj (Limits.pullback hMp hMq) := ⟨αPS, βPS, hαβ, hβα⟩
  let D : InducedCategory (AlgebraicSpaceEtaleObject Ps)
      (fun A : SchemeChartEtaleObjectData Ps => A.object) :=
    (⟨P, Limits.pullback hMp hMq, ObjectProperty.isoMk _ isoPS⟩ :
      SchemeChartEtaleObjectData Ps)
  have hchartD : chartIso D = isoPS := by
    rfl
  let πp : D ⟶ Cp := InducedCategory.homMk π₁
  let πq : D ⟶ Cq := InducedCategory.homMk π₂
  have hπind : πp ≫ κp = πq ≫ κq := by
    apply InducedCategory.hom_ext
    exact hπ
  have hfst : AlgSpace.ofScheme.preimage
        (D.chart.inv ≫ πp.hom.φ ≫ Cp.chart.hom)
      = Limits.pullback.fst hMp hMq := by
    apply yoneda.map_injective
    rw [hMapYoneda D Cp πp, hchartD]
    show βPS ≫ (EtaleSiteHom.φ π₁).hom ≫ (chartIso Cp).hom =
      yoneda.map (Limits.pullback.fst hMp hMq)
    rw [← Category.assoc, hβPS, IsPullback.lift_fst, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hsnd : AlgSpace.ofScheme.preimage
        (D.chart.inv ≫ πq.hom.φ ≫ Cq.chart.hom)
      = Limits.pullback.snd hMp hMq := by
    apply yoneda.map_injective
    rw [hMapYoneda D Cq πq, hchartD]
    show βPS ≫ (EtaleSiteHom.φ π₂).hom ≫ (chartIso Cq).hom =
      yoneda.map (Limits.pullback.snd hMp hMq)
    rw [← Category.assoc, hβPS, IsPullback.lift_snd, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  refine ⟨D, πp, πq, hπind, ?_⟩
  intro S a b hab
  refine ⟨Limits.pullback.lift a b hab ≫
    eqToHom (show Limits.pullback _ _ = D.U from rfl), ?_, ?_⟩
  · rw [Category.assoc, hfst]
    simp only [hhMp, hhMq, eqToHom_refl, Category.id_comp]
    exact Limits.pullback.lift_fst _ _ _
  · rw [Category.assoc, hsnd]
    simp only [hhMp, hhMq, eqToHom_refl, Category.id_comp]
    exact Limits.pullback.lift_snd _ _ _

/-- The transported big-site sections over two charts of a common chart object `Dd` agree
after restriction along the chart arrows, given that their small-site restrictions to `Dd`
agree: this is the bridge lemma applied at the two chart arrows, transported through the
chart fibre identifications. -/
private theorem chartRealization_compat_bridge_key (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {Cp Cq Dd : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (πp : Dd ⟶ Cp) (πq : Dd ⟶ Cq)
    (sp : (((PresheafOfModules.toPresheaf
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
      forget AddCommGrpCat).obj (Opposite.op Cp))
    (sq : (((PresheafOfModules.toPresheaf
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
      forget AddCommGrpCat).obj (Opposite.op Cq))
    (hsmall : (((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
        forget AddCommGrpCat).map (Opposite.op πp) sp =
      (((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
        forget AddCommGrpCat).map (Opposite.op πq) sq)
    (arrp : Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⟶
      Over.mk (schemeChartToBase Cp (HodgeAtoms.Stack.ofPresheafHom g.hom)))
    (arrq : Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⟶
      Over.mk (schemeChartToBase Cq (HodgeAtoms.Stack.ofPresheafHom g.hom)))
    (harrp : arrp.left = AlgSpace.ofScheme.preimage
      (Dd.chart.inv ≫ πp.hom.φ ≫ Cp.chart.hom))
    (harrq : arrq.left = AlgSpace.ofScheme.preimage
      (Dd.chart.inv ≫ πq.hom.φ ≫ Cq.chart.hom)) :
    Scheme.Modules.bigSectionsRestrict N arrp
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)) sp) =
      Scheme.Modules.bigSectionsRestrict N arrq
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)) sq) := by
  have hsmall' : (chartRealizationRestriction X Z g N hN (Opposite.op Cp) (Opposite.op Dd)
        (Opposite.op πp)).hom sp =
      (chartRealizationRestriction X Z g N hN (Opposite.op Cq) (Opposite.op Dd)
        (Opposite.op πq)).hom sq :=
    hsmall
  have earrp : arrp = Over.homMk
      (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
      (V := Over.mk (schemeChartToBase Cp (HodgeAtoms.Stack.ofPresheafHom g.hom)))
      (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πp.hom.φ ≫ Cp.chart.hom))
      (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cp) (Opposite.op Dd)
        (Opposite.op πp) (HodgeAtoms.Stack.ofPresheafHom g.hom)) := by
    ext
    exact harrp
  have earrq : arrq = Over.homMk
      (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
      (V := Over.mk (schemeChartToBase Cq (HodgeAtoms.Stack.ofPresheafHom g.hom)))
      (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πq.hom.φ ≫ Cq.chart.hom))
      (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cq) (Opposite.op Dd)
        (Opposite.op πq) (HodgeAtoms.Stack.ofPresheafHom g.hom)) := by
    ext
    exact harrq
  have hDp : cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd))
        ((chartRealizationRestriction X Z g N hN (Opposite.op Cp) (Opposite.op Dd)
          (Opposite.op πp)).hom sp) =
      Scheme.Modules.bigSectionsRestrict N arrp
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)) sp) := by
    have hb := chartRealization_bridge X Z g N hN (B' := Cp) Dd πp
      (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)) sp)
    rw [earrp]
    have hb' : (chartRealizationRestriction X Z g N hN (Opposite.op Cp) (Opposite.op Dd)
          (Opposite.op πp)).hom sp =
        cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd)).symm
          (Scheme.Modules.bigSectionsRestrict N
            (Over.homMk
              (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (V := Over.mk (schemeChartToBase Cp (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πp.hom.φ ≫ Cp.chart.hom))
              (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cp)
                (Opposite.op Dd) (Opposite.op πp)
                (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)) sp)) := by
      have hcast : cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)).symm
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)) sp) = sp := rfl
      exact (congrArg (chartRealizationRestriction X Z g N hN (Opposite.op Cp)
          (Opposite.op Dd) (Opposite.op πp)).hom hcast.symm).trans
        (hb.trans (congrArg
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd)).symm)
          (dmEtaleChartMap_bigSectionsRestrict_eq πp
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (cast (chartRealizationFibreCarrier X Z g N hN
              (Opposite.op Cp)) sp))))
    calc cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd))
          ((chartRealizationRestriction X Z g N hN (Opposite.op Cp) (Opposite.op Dd)
            (Opposite.op πp)).hom sp)
        = cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd))
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd)).symm
            (Scheme.Modules.bigSectionsRestrict N
              (Over.homMk
                (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
                (V := Over.mk (schemeChartToBase Cp (HodgeAtoms.Stack.ofPresheafHom g.hom)))
                (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πp.hom.φ ≫ Cp.chart.hom))
                (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cp)
                  (Opposite.op Dd) (Opposite.op πp)
                  (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)) sp))) :=
        congrArg _ hb'
      _ = Scheme.Modules.bigSectionsRestrict N
            (Over.homMk
              (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (V := Over.mk (schemeChartToBase Cp (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πp.hom.φ ≫ Cp.chart.hom))
              (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cp)
                (Opposite.op Dd) (Opposite.op πp)
                (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cp)) sp) := by
          simp
  have hDq : cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd))
        ((chartRealizationRestriction X Z g N hN (Opposite.op Cq) (Opposite.op Dd)
          (Opposite.op πq)).hom sq) =
      Scheme.Modules.bigSectionsRestrict N arrq
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)) sq) := by
    have hb := chartRealization_bridge X Z g N hN (B' := Cq) Dd πq
      (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)) sq)
    rw [earrq]
    have hb' : (chartRealizationRestriction X Z g N hN (Opposite.op Cq) (Opposite.op Dd)
          (Opposite.op πq)).hom sq =
        cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd)).symm
          (Scheme.Modules.bigSectionsRestrict N
            (Over.homMk
              (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (V := Over.mk (schemeChartToBase Cq (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πq.hom.φ ≫ Cq.chart.hom))
              (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cq)
                (Opposite.op Dd) (Opposite.op πq)
                (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)) sq)) := by
      have hcast : cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)).symm
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)) sq) = sq := rfl
      exact (congrArg (chartRealizationRestriction X Z g N hN (Opposite.op Cq)
          (Opposite.op Dd) (Opposite.op πq)).hom hcast.symm).trans
        (hb.trans (congrArg
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd)).symm)
          (dmEtaleChartMap_bigSectionsRestrict_eq πq
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (cast (chartRealizationFibreCarrier X Z g N hN
              (Opposite.op Cq)) sq))))
    calc cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd))
          ((chartRealizationRestriction X Z g N hN (Opposite.op Cq) (Opposite.op Dd)
            (Opposite.op πq)).hom sq)
        = cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd))
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd)).symm
            (Scheme.Modules.bigSectionsRestrict N
              (Over.homMk
                (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
                (V := Over.mk (schemeChartToBase Cq (HodgeAtoms.Stack.ofPresheafHom g.hom)))
                (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πq.hom.φ ≫ Cq.chart.hom))
                (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cq)
                  (Opposite.op Dd) (Opposite.op πq)
                  (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)) sq))) :=
        congrArg _ hb'
      _ = Scheme.Modules.bigSectionsRestrict N
            (Over.homMk
              (U := Over.mk (schemeChartToBase Dd (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (V := Over.mk (schemeChartToBase Cq (HodgeAtoms.Stack.ofPresheafHom g.hom)))
              (AlgSpace.ofScheme.preimage (Dd.chart.inv ≫ πq.hom.φ ≫ Cq.chart.hom))
              (chartRealizationRestrictionBaseCompatibility _ Z (Opposite.op Cq)
                (Opposite.op Dd) (Opposite.op πq)
                (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Cq)) sq) := by
          simp
  exact hDp.symm.trans ((congrArg
    (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op Dd))) hsmall').trans hDq)

/-- Let `R` be a presieve on the chart object `A'` whose image in the étale site of the
stack of `X` is a covering presieve for the étale precoverage, let `k : B' ⟶ A'`, and let
`y` be a compatible family (`Presieve.FamilyOfElements.Compatible`) of chart-realization
sections indexed by the arrows of the sieve `Sieve.pullback k (Sieve.generate R)` on `B'`.
Put `gT := ofPresheafHom g.hom`, the strong transformation from the pseudofunctor of the
stack of `X` to that of `Z`. Index by an object `p` of the pulled presieve's category, with underlying arrow
`κ : C ⟶ B'` in the pulled sieve. The big-`Over Z`-site arrow `arr p` goes from
`Over.mk (schemeChartToBase C gT)` to the common target
`Over.mk (schemeChartToBase B' gT)`, underlying the chart map induced by `κ`. Transporting
`y` at `κ` through the chart fibre identification gives a section over
`Over.mk (schemeChartToBase C gT)`. These transported sections are compatible
(`Presieve.Arrows.Compatible`) for the arrows `arr p` over that common target: two
restrictions to a common test object agree whenever the square commutes over the chart
of `B'` over `Z`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.compat_sections"]
theorem chartRealization_compat_sections (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {A' B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (k : B' ⟶ A') (R : Presieve A')
    (hR : R.map (inducedFunctor (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace X).toSchPseudofunctor => A.object)) ∈
      etalePrecoverage (ofAlgSpace X).toSchPseudofunctor
        ((inducedFunctor (fun A : SchemeChartEtaleObjectData
          (ofAlgSpace X).toSchPseudofunctor => A.object)).obj A'))
    (y : Presieve.FamilyOfElements
      (((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
        forget AddCommGrpCat)
      (Sieve.pullback k (Sieve.generate R)).arrows)
    (hy : Presieve.FamilyOfElements.Compatible y) :
    let Ps := (ofAlgSpace X).toSchPseudofunctor
    let gT : Ps.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let cover := (Sieve.pullback k (Sieve.generate R)).arrows
    let arr : ∀ p : cover.category, Over.mk (schemeChartToBase p.obj.left gT) ⟶
        Over.mk (schemeChartToBase B' gT) :=
      fun p => Over.homMk (AlgSpace.ofScheme.preimage
        (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom))
        (chartRealizationRestrictionBaseCompatibility Ps Z (Opposite.op B') (Opposite.op p.obj.left)
          (Opposite.op p.obj.hom) gT)
    Presieve.Arrows.Compatible (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat) arr
      ((fun p => cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op p.obj.left))
        (y p.obj.hom p.property)) : (p : cover.category) → ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
          (Opposite.op (Over.mk (schemeChartToBase p.obj.left gT))))) := by
  intro Ps gT cover arr p q W u v huv
  obtain ⟨D, πp, πq, hπind, hfactor⟩ :=
    chartRealization_compat_pullback_chart X p.obj.hom q.obj.hom
  have hsmall := hy πp πq p.property q.property hπind
  let arrpD : Over.mk (schemeChartToBase D gT) ⟶
      Over.mk (schemeChartToBase p.obj.left gT) :=
    Over.homMk (AlgSpace.ofScheme.preimage
      (D.chart.inv ≫ πp.hom.φ ≫ p.obj.left.chart.hom))
      (chartRealizationRestrictionBaseCompatibility Ps Z (Opposite.op p.obj.left)
        (Opposite.op D) (Opposite.op πp) gT)
  let arrqD : Over.mk (schemeChartToBase D gT) ⟶
      Over.mk (schemeChartToBase q.obj.left gT) :=
    Over.homMk (AlgSpace.ofScheme.preimage
      (D.chart.inv ≫ πq.hom.φ ≫ q.obj.left.chart.hom))
      (chartRealizationRestrictionBaseCompatibility Ps Z (Opposite.op q.obj.left)
        (Opposite.op D) (Opposite.op πq) gT)
  have hover : u.left ≫ AlgSpace.ofScheme.preimage
        (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom)
      = v.left ≫ AlgSpace.ofScheme.preimage
        (q.obj.left.chart.inv ≫ q.obj.hom.hom.φ ≫ B'.chart.hom) :=
    congrArg Over.Hom.left huv
  have htU : ∃ tU : W.left ⟶ D.U,
      tU ≫ AlgSpace.ofScheme.preimage
          (D.chart.inv ≫ πp.hom.φ ≫ p.obj.left.chart.hom) = u.left ∧
      tU ≫ AlgSpace.ofScheme.preimage
          (D.chart.inv ≫ πq.hom.φ ≫ q.obj.left.chart.hom) = v.left :=
    hfactor u.left v.left hover
  obtain ⟨tU, ht_pU, ht_qU⟩ := htU
  have hoverZD : tU ≫ schemeChartToBase D gT = W.hom := by
    calc tU ≫ schemeChartToBase D gT
        = (tU ≫ AlgSpace.ofScheme.preimage
            (D.chart.inv ≫ πp.hom.φ ≫ p.obj.left.chart.hom)) ≫
          schemeChartToBase p.obj.left gT := by
          rw [Category.assoc]
          exact (congrArg (fun m => tU ≫ m)
            (chartRealizationRestrictionBaseCompatibility Ps Z
              (Opposite.op p.obj.left) (Opposite.op D) (Opposite.op πp) gT)).symm
      _ = u.left ≫ schemeChartToBase p.obj.left gT := by rw [ht_pU]
      _ = W.hom := Over.w u
  let t : W ⟶ Over.mk (schemeChartToBase D gT) := Over.homMk tU hoverZD
  have ht_p : t ≫ arrpD = u := by
    ext
    exact ht_pU
  have ht_q : t ≫ arrqD = v := by
    ext
    exact ht_qU
  have e1 : Scheme.Modules.bigSectionsRestrict N u
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op p.obj.left))
          (y p.obj.hom p.property)) =
      Scheme.Modules.bigSectionsRestrict N t
        (Scheme.Modules.bigSectionsRestrict N arrpD
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op p.obj.left))
            (y p.obj.hom p.property))) := by
    rw [← ht_p]
    exact Scheme.Modules.bigSectionsRestrict_comp N t arrpD _
  have e2 : Scheme.Modules.bigSectionsRestrict N v
        (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op q.obj.left))
          (y q.obj.hom q.property)) =
      Scheme.Modules.bigSectionsRestrict N t
        (Scheme.Modules.bigSectionsRestrict N arrqD
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op q.obj.left))
            (y q.obj.hom q.property))) := by
    rw [← ht_q]
    exact Scheme.Modules.bigSectionsRestrict_comp N t arrqD _
  have key : Scheme.Modules.bigSectionsRestrict N t
        (Scheme.Modules.bigSectionsRestrict N arrpD
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op p.obj.left))
            (y p.obj.hom p.property))) =
      Scheme.Modules.bigSectionsRestrict N t
        (Scheme.Modules.bigSectionsRestrict N arrqD
          (cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op q.obj.left))
            (y q.obj.hom q.property))) :=
    congrArg _ (chartRealization_compat_bridge_key X Z g N hN πp πq
      (y p.obj.hom p.property) (y q.obj.hom q.property) hsmall arrpD arrqD rfl rfl)
  rw [Scheme.Modules.bigPresheaf_presheaf_comp_forget_map_apply,
    Scheme.Modules.bigPresheaf_presheaf_comp_forget_map_apply]
  exact e1.trans (key.trans e2.symm)

end HodgeAtoms.Stack
