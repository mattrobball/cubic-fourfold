module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.restriction_sheafifies
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.site_differential_realization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.Intertwines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSquareDifferentialsDerivation
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeNormalization
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Comparison of the project relative differential chart with the StacksFrontier
space-level chart square: for a big fppf site containing the target chart scheme and
the source chart scheme, the restriction of the project stack differential sheaf to
the chart and the project's ordinary chart module are identified with the transports
along a functor from `Space.Modules` of the source scheme space of the inverse image
of `Space.sheafOfDifferentials` of the chart map and of the associated module of the
Zariski differentials of the chart map; the chart comparison isomorphism is the
transport of `Space.chartSquareDifferentialsAssociatedIso`, the transported
associated derivation agrees with the universal derivation transported along that
isomorphism by `Space.universalDerivation_chartSquareDifferentialsAssociatedIso`
(Stacks Tags 04CS, 04CU), and the resulting isomorphism intertwines the project
derivations. -/
@[blueprint "stack_relative_differential_chart_comparison_space"]
theorem etaleDifferentialPair_chartComparison_space
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
    ∀ (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSW : Bsite.Contains c.target.U)
      (hSV : Bsite.Contains c.source.U),
    let pOverMap : Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap ⟶
        Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSW (𝟙 c.target.U) :=
      Over.homMk (ObjectProperty.homMk c.schemeMap)
        (by exact congrArg ObjectProperty.homMk (Category.comp_id c.schemeMap))
    let pSpaceMap := Stacks.AlgebraicGeometry.schemeSpaceMap pOverMap
    ∃ (w1 : Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap) ⟶
        Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap))
      (hw1 : w1 = 𝟙 _)
      (hw : Stacks.AlgebraicGeometry.Space.IsEtale Bsite c.target.U hSW w1.hom)
      (w2 : Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSW (𝟙 c.target.U)) ⟶
        Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSW (𝟙 c.target.U)))
      (hv1 : w2 = 𝟙 _)
      (hv : Stacks.AlgebraicGeometry.Space.IsEtale Bsite c.target.U hSW w2.hom)
      (GY : Stacks.AlgebraicGeometry.Space.Modules Bsite c.target.U hSW
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).obj
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).property ⥤
        SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
      (eRestrict : (relativeChartRestriction c.source.object).obj
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ≅
        GY.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite c.target.U hSW
            w1).obj
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite c.target.U hSW
            pSpaceMap)))
      (eOrd : c.ordinaryModule ≅
        GY.obj ((Stacks.AlgebraicGeometry.Space.representedAssociatedModule Bsite c.target.U hSW
            (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).property).obj
          (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite c.target.U hSW).map
              pOverMap))))
      (hsq : w1 ≫ pSpaceMap = Stacks.AlgebraicGeometry.schemeSpaceMap pOverMap ≫ w2)
      (chartIso : (Stacks.AlgebraicGeometry.Space.modulePullback Bsite c.target.U hSW
            w1).obj
          (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite c.target.U hSW
            pSpaceMap) ≅
        (Stacks.AlgebraicGeometry.Space.representedAssociatedModule Bsite c.target.U hSW
            (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).property).obj
          (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite c.target.U hSW).map
              pOverMap)))
      (hchartIso : chartIso =
        Stacks.AlgebraicGeometry.Space.chartSquareDifferentialsAssociatedIso Bsite c.target.U hSW
          pSpaceMap w1 w2 pOverMap hw hv hsq)
      (hderivlib : ∀ {E : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite c.target.U hSW
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).obj)ᵒᵖ}
          (x : (Stacks.AlgebraicGeometry.Space.structureRingSheaf Bsite c.target.U hSW
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap))).obj.obj E),
        (Stacks.AlgebraicGeometry.Space.derivationEtalePullbackEquiv Bsite c.target.U hSW
            w1 hw
            pSpaceMap
            ((Stacks.AlgebraicGeometry.Space.representedAssociatedModule Bsite c.target.U hSW
                (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)
                (Stacks.AlgebraicGeometry.schemeSpace
                  (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV
                    c.schemeMap)).property).obj
              (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite c.target.U hSW).map
                  pOverMap)))
            (Stacks.AlgebraicGeometry.Space.chartSquareDifferentialsAssociatedIso Bsite c.target.U hSW
            pSpaceMap w1 w2
            pOverMap hw hv hsq).hom).d x =
          (Stacks.AlgebraicGeometry.Space.transportedAssociatedDerivation Bsite c.target.U hSW
            pOverMap).d x)
      (hderivlib_eq : ∀ {E : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite c.target.U hSW
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).obj)ᵒᵖ}
          (x : (Stacks.AlgebraicGeometry.Space.structureRingSheaf Bsite c.target.U hSW
            (Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap))).obj.obj E),
        hderivlib x =
          Stacks.AlgebraicGeometry.Space.universalDerivation_chartSquareDifferentialsAssociatedIso
            Bsite c.target.U hSW pSpaceMap w1 w2
            pOverMap hw hv hsq x)
      (e : (relativeChartRestriction c.source.object).obj
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ≅
        c.ordinaryModule)
      (he : e.hom = eRestrict.hom ≫ GY.map chartIso.hom ≫ eOrd.inv),
      c.Intertwines
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2 e := by
  intro Bsite hSW hSV
  dsimp only
  letI : HasWeakSheafify (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1} :=
    instHasWeakSheafifyOfHasSheafify (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}
  obtain ⟨e₂, h₂⟩ := chartSiteDifferential_realization c
  obtain ⟨e₁, h₁⟩ := relativeChartRestriction_sheafifies hX
    (inducedEtaleRingedToposMorphism f hY hX).structureMap (V := c.source.object)
  have hInter : c.Intertwines
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2
      (e₁ ≪≫ e₂) := by
    intro T a
    have h₁' := h₁ T ((toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app
      (op ((relativeChartSiteFunctor c.source.object).obj T)) a)
    have h₂' := h₂ T a
    change (e₂.hom.val.app (op T)) ((e₁.hom.val.app (op T)) _) = _
    rw [h₁']
    exact h₂'
  let pOverMap : Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap ⟶
      Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSW (𝟙 c.target.U) :=
    Over.homMk (ObjectProperty.homMk c.schemeMap)
      (by exact congrArg ObjectProperty.homMk (Category.comp_id c.schemeMap))
  let pSpaceMap : Stacks.AlgebraicGeometry.schemeSpace
      (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap) ⟶
      Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSW (𝟙 c.target.U)) :=
    Stacks.AlgebraicGeometry.schemeSpaceMap pOverMap
  let w1 : Stacks.AlgebraicGeometry.schemeSpace
      (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap) ⟶
      Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap) := 𝟙 _
  let w2 : Stacks.AlgebraicGeometry.schemeSpace
      (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSW (𝟙 c.target.U)) ⟶
      Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSW (𝟙 c.target.U)) := 𝟙 _
  have hw : Stacks.AlgebraicGeometry.Space.IsEtale Bsite c.target.U hSW w1.hom := by
    dsimp [w1]
    exact Stacks.AlgebraicGeometry.Space.isEtale_id Bsite c.target.U hSW _
  have hv : Stacks.AlgebraicGeometry.Space.IsEtale Bsite c.target.U hSW w2.hom := by
    dsimp [w2]
    exact Stacks.AlgebraicGeometry.Space.isEtale_id Bsite c.target.U hSW _
  have hsq : w1 ≫ pSpaceMap = Stacks.AlgebraicGeometry.schemeSpaceMap pOverMap ≫ w2 := by
    dsimp [w1, w2, pSpaceMap]
    simp
  let GY : Stacks.AlgebraicGeometry.Space.Modules.{u, u} Bsite c.target.U hSW
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).obj
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).property ⥤
    SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩ :=
    { obj := fun _ => c.ordinaryModule
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.id_comp (𝟙 _)).symm }
  let eRestrict : (relativeChartRestriction c.source.object).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ≅
      GY.obj ((Stacks.AlgebraicGeometry.Space.modulePullback Bsite c.target.U hSW w1).obj
        (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite c.target.U hSW pSpaceMap)) :=
    e₁ ≪≫ e₂
  let eOrd : c.ordinaryModule ≅
      GY.obj ((Stacks.AlgebraicGeometry.Space.representedAssociatedModule Bsite c.target.U hSW
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).property).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite c.target.U hSW).map pOverMap))) :=
    Iso.refl _
  let chartIso : (Stacks.AlgebraicGeometry.Space.modulePullback Bsite c.target.U hSW w1).obj
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials Bsite c.target.U hSW pSpaceMap) ≅
      (Stacks.AlgebraicGeometry.Space.representedAssociatedModule Bsite c.target.U hSW
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).property).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite c.target.U hSW).map pOverMap)) :=
    Stacks.AlgebraicGeometry.Space.chartSquareDifferentialsAssociatedIso Bsite c.target.U hSW
      pSpaceMap w1 w2 pOverMap hw hv hsq
  let hderivlib : ∀ {E : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite c.target.U hSW
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).obj)ᵒᵖ}
      (x : (Stacks.AlgebraicGeometry.Space.structureRingSheaf Bsite c.target.U hSW
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap))).obj.obj E),
      (Stacks.AlgebraicGeometry.Space.derivationEtalePullbackEquiv Bsite c.target.U hSW
          w1 hw pSpaceMap
          ((Stacks.AlgebraicGeometry.Space.representedAssociatedModule Bsite c.target.U hSW
              (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)
              (Stacks.AlgebraicGeometry.schemeSpace
                (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).property).obj
            (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite c.target.U hSW).map pOverMap)))
          (Stacks.AlgebraicGeometry.Space.chartSquareDifferentialsAssociatedIso Bsite c.target.U hSW
            pSpaceMap w1 w2 pOverMap hw hv hsq).hom).d x =
        (Stacks.AlgebraicGeometry.Space.transportedAssociatedDerivation Bsite c.target.U hSW
          pOverMap).d x :=
    fun {_} x => Stacks.AlgebraicGeometry.Space.universalDerivation_chartSquareDifferentialsAssociatedIso
      Bsite c.target.U hSW pSpaceMap w1 w2 pOverMap hw hv hsq x
  have hderivlib_eq : ∀ {E : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite c.target.U hSW
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap)).obj)ᵒᵖ}
      (x : (Stacks.AlgebraicGeometry.Space.structureRingSheaf Bsite c.target.U hSW
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite c.target.U hSW hSV c.schemeMap))).obj.obj E),
      hderivlib x =
        Stacks.AlgebraicGeometry.Space.universalDerivation_chartSquareDifferentialsAssociatedIso
          Bsite c.target.U hSW pSpaceMap w1 w2 pOverMap hw hv hsq x := by
    intro E x
    rfl
  refine ⟨w1, rfl, hw, w2, rfl, hv, GY, eRestrict, eOrd, hsq, chartIso, rfl,
    ?_, ?_, eRestrict, ?_, hInter⟩
  · exact hderivlib
  · exact hderivlib_eq
  · dsimp [GY, eOrd]
    simp

end HodgeAtoms.Stack
