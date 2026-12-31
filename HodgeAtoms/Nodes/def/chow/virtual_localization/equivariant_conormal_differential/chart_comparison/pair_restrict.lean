module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent

/-!
# Restricting the data relating conormal classes and conormal sections
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

/-- The arrows from the étale schemes over a chart to the chart itself are compatible with the
morphisms of the small étale site of the chart. -/
theorem relativeChartSiteFunctor_map_sliceChartArrow {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {T T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)}
    (g : T' ⟶ T) :
    (relativeChartSiteFunctor V).map g ≫ sliceChartArrow hX V T.object =
      sliceChartArrow hX V T'.object := by
  have hφ : g.hom.φ ≫ sliceMap T.object = sliceMap T'.object := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext S
    ext x
    exact (hom_eq V.V.obj (T := S.unop) (g.hom.α S x).hom).symm
  refine EtaleSiteHom.ext_α hφ (fun S x => ?_)
  have key : ∀ (F0 : Scheme.{u}ᵒᵖ ⥤ Type u) (R : Scheme.{u}ᵒᵖ) {D : Type (u + 1)}
      [Category.{u} D] (G : (Pseudofunctor.ofPresheaf.{u + 1} F0).obj (.mk R) ⥤ D)
      {a b : (Pseudofunctor.ofPresheaf.{u + 1} F0).obj (.mk R)} (m : a ⟶ b),
      HEq (G.map m ≫ 𝟙 _) (𝟙 (G.obj a)) := by
    intro F0 R D _ G a b m
    obtain rfl : a = b :=
      (Pseudofunctor.ofPresheaf.objEquiv R).injective (Pseudofunctor.ofPresheaf.eq_of_hom m)
    have hm : m = 𝟙 a := (IsDiscrete.subsingleton a a).elim _ _
    rw [hm, G.map_id, Category.comp_id]
  have hof : ∀ {U W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (φ : U.V ⟶ W.V)
      (α : ∀ (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
        (U.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
          (W.v.app ⟨R⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app R y))))
      nat (R : Scheme.{u}ᵒᵖ) (y : U.V.obj.obj R),
      ((EtaleSiteHom.ofComponents φ α nat).α R y).hom = (α R y).hom := by
    intro U W φ α nat R y
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α nat).iso ⟨R⟩)).hom.app
        (ULift.up (Discrete.mk y)) = (α R y).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have h1 : (((relativeChartSiteFunctor V).map g).α S x).hom =
      (V.v.app ⟨S⟩).toFunctor.map (g.hom.α S x).hom := hof _ _ _ _ _
  have h2 : ∀ (Q : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object))
      (y : Q.object.V.obj.obj S),
      ((sliceChartArrow hX V Q.object).α S y).hom = 𝟙 _ := fun Q y => hof _ _ _ _ _
  refine (heq_of_eq (EtaleSiteHom.comp_α_hom _ _ S x)).trans ?_
  rw [h1]
  refine (heq_of_eq (congrArg (_ ≫ ·) (h2 T _))).trans ?_
  refine HEq.trans ?_ (heq_of_eq (h2 T' x).symm)
  exact key V.V.obj S (V.v.app ⟨S⟩).toFunctor (g.hom.α S x).hom

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

local notation3 (prettyPrint := false) "fb(" W ", " ρ ", " j ") " s:max =>
  (show Γ(W, ⊤) from Scheme.Modules.Hom.app
    (CategoryStruct.comp
      (CategoryTheory.Functor.map (Scheme.Modules.pullback ρ)
        (Scheme.IdealSheafData.sheafι (Scheme.Hom.ker j)))
      (Iso.hom (Scheme.Modules.pullbackObjUnitIso ρ))) ⊤ s)

local notation3 (prettyPrint := false) "cs(" t ", " ρ ", " q ", " j ", " w ") " s:max =>
  Scheme.Modules.Hom.app
    (CategoryTheory.Functor.map (Scheme.Modules.pullback q)
      (Iso.inv (Scheme.Hom.conormalObjIsoPullbackKer j))) ⊤
    (Scheme.Modules.Hom.app
      (schemeModulePullbackSquare t ρ q j w (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤
      (Scheme.Hom.pullbackSections t
        (CategoryTheory.Functor.obj (Scheme.Modules.pullback ρ)
          (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤ s))

/-- A section pair into a chart of the target over the restricted chart square makes the
corresponding square of schemes commute. -/
theorem dmChartPairMap_comp_eq (c : Chart) (T : c.site)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T) :
    dmChartPairMap c T W a ≫ dmEtaleChartMap π = dmChartMap c T ≫ c.schemeMap := by
  rw [dmChartRestrictedSquare_def] at ha
  have h1 := relativeChartMap_map i hF hX ⟨c.inStack T, T.U, T.chart⟩ π a
  rw [ha] at h1
  have h2 := relativeChartMap_restrict i hF hX (V := c.source) (V' := ⟨c.inStack T, T.U, T.chart⟩)
    (sliceChartArrow hF c.source.object T.object) c.target c.square
  have h3 : dmEtaleChartMap (W := c.source) (W' := ⟨c.inStack T, T.U, T.chart⟩)
      (sliceChartArrow hF c.source.object T.object) = dmChartMap c T := by
    refine (dmEtaleChartMap_def _).trans ?_
    apply AlgSpace.ofScheme.map_injective
    refine (AlgSpace.ofScheme.map_preimage _).trans ?_
    apply ObjectProperty.hom_ext
    have hcomp : ∀ {A B C : Scheme.{u}ᵒᵖ ⥤ Type u}
        (f : (Pseudofunctor.ofPresheaf.{u + 1} A : SchPseudofunctor.{u}) ⟶
          Pseudofunctor.ofPresheaf.{u + 1} B)
        (g : (Pseudofunctor.ofPresheaf.{u + 1} B : SchPseudofunctor.{u}) ⟶
          Pseudofunctor.ofPresheaf.{u + 1} C),
        homOfStrongTrans (f ≫ g) = homOfStrongTrans f ≫ homOfStrongTrans g :=
      fun f g => (homOfStrongTrans_functorial (C := Scheme.{u})).2.1 f g
    have h4 : yoneda.map (dmChartMap c T) =
        homOfStrongTrans ((HodgeAtoms.Stack.ofPresheafHom T.chart.inv.hom ≫ T.object.v) ≫
          HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom) := by
      change yoneda.map (schemeChartToBase T
        (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)) = _
      dsimp only [schemeChartToBase]
      rw [yoneda.map_preimage]
      rfl
    change _ = yoneda.map (dmChartMap c T)
    refine Eq.trans ?_ (h4.trans ((hcomp _ _).trans
      (congrArg (· ≫ _) (hcomp _ _)))).symm
    rfl
  rw [dmChartPairMap_def]
  exact h1.symm.trans (h2.trans (congrArg (· ≫ c.schemeMap) h3))

/-- The data relating a conormal class and a conormal section pull back along a morphism of the
étale site of the source chart and a morphism of charts of the target under it. -/
theorem exists_dmConormalDatum_pull (c : Chart) [IsClosedImmersion c.schemeMap]
    {T T' : c.site} (g : T' ⟶ T)
    (W W' : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (π : W.object ⟶ c.target.object) (ρ : W'.object ⟶ W.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op (c.inStack T')))
    (ha' : ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T')) a' =
      ((sectionPairFunctor i hX hF).obj W.object).obj.map
        ((relativeChartSiteFunctor c.source.object).map g).op a)
    (ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T)
    (s : Γ((Scheme.Modules.pullback (dmEtaleChartMap π)).obj c.schemeMap.ker.sheaf, ⊤))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T)))
    (hx : dmConormalKernelInclusion i hX hF _ x =
      dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
        (dmChartFunction W (fb(W.U, dmEtaleChartMap π, c.schemeMap) s))) :
    ∃ s' : Γ((Scheme.Modules.pullback (dmEtaleChartMap (ρ ≫ π))).obj c.schemeMap.ker.sheaf, ⊤),
      ((sectionPairFunctor i hX hF).map (ρ ≫ π)).hom.app (op (c.inStack T')) a' =
          dmChartRestrictedSquare c T' ∧
        fb(W'.U, dmEtaleChartMap (ρ ≫ π), c.schemeMap) s' =
          (dmEtaleChartMap ρ).appTop (fb(W.U, dmEtaleChartMap π, c.schemeMap) s) ∧
        (dmConormalAmbientRing i hX hF).obj.map
            ((relativeChartSiteFunctor c.source.object).map g).op
            (dmConormalKernelInclusion i hX hF _ x) =
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a')
            (dmChartFunction W' (fb(W'.U, dmEtaleChartMap (ρ ≫ π), c.schemeMap) s')) ∧
        ∀ (w : dmChartPairMap c T W a ≫ dmEtaleChartMap π = dmChartMap c T ≫ c.schemeMap)
          (w' : dmChartPairMap c T' W' a' ≫ dmEtaleChartMap (ρ ≫ π) =
            dmChartMap c T' ≫ c.schemeMap)
          (hq : dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom ≫
            dmChartMap c T = dmChartMap c T'),
          Scheme.Modules.bigSectionsRestrict c.schemeMap.conormal.obj
              (Over.homMk (U := Over.mk (dmChartMap c T')) (V := Over.mk (dmChartMap c T))
                (dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom) hq)
              (cs(dmChartPairMap c T W a, dmEtaleChartMap π, dmChartMap c T, c.schemeMap, w) s) =
            cs(dmChartPairMap c T' W' a', dmEtaleChartMap (ρ ≫ π), dmChartMap c T',
              c.schemeMap, w') s' := by
  let v : c.inStack T' ⟶ c.inStack T := (relativeChartSiteFunctor c.source.object).map g
  let h : T'.U ⟶ T.U :=
    dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom
  change ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T')) a' =
    ((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a at ha'
  have hvh : dmEtaleChartMap (Z := F) (W := ⟨c.inStack T, T.U, T.chart⟩)
      (W' := ⟨c.inStack T', T'.U, T'.chart⟩) v = h := by
    dsimp only [h]
    rw [dmEtaleChartMap_def, dmEtaleChartMap_def]
    rfl
  have hres : ((sectionPairFunctor i hX hF).map (ρ ≫ π)).hom.app (op (c.inStack T')) a' =
      dmChartRestrictedSquare c T' := by
    have h1 : ((sectionPairFunctor i hX hF).map (ρ ≫ π)).hom.app (op (c.inStack T')) a' =
        ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T'))
          (((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T')) a') := by
      rw [Functor.map_comp]
      rfl
    have h2 : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T'))
          (((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a) =
        ((sectionPairFunctor i hX hF).obj c.target.object).obj.map v.op
          (((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a) :=
      NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map π).hom v.op a
    rw [h1, ha', h2, ha, dmChartRestrictedSquare_def, dmChartRestrictedSquare_def]
    have h3 : v ≫ sliceChartArrow hF c.source.object T.object =
        sliceChartArrow hF c.source.object T'.object :=
      relativeChartSiteFunctor_map_sliceChartArrow hF c.source.object g
    rw [← h3]
    exact (ConcreteCategory.congr_hom
      (((sectionPairFunctor i hX hF).obj c.target.object).obj.map_comp
        (sliceChartArrow hF c.source.object T.object).op v.op) c.square).symm
  have htρ : dmChartPairMap c T' W' a' ≫ dmEtaleChartMap ρ = h ≫ dmChartPairMap c T W a := by
    rw [dmChartPairMap_def, dmChartPairMap_def]
    refine (relativeChartMap_map i hF hX ⟨c.inStack T', T'.U, T'.chart⟩ ρ a').symm.trans ?_
    rw [ha']
    refine (relativeChartMap_restrict i hF hX (V := ⟨c.inStack T, T.U, T.chart⟩)
      (V' := ⟨c.inStack T', T'.U, T'.chart⟩) v W a).trans ?_
    rw [hvh]
  have main : ∀ (r : W'.U ⟶ c.target.U) (_ : dmEtaleChartMap ρ ≫ dmEtaleChartMap π = r),
      ∃ s' : Γ((Scheme.Modules.pullback r).obj c.schemeMap.ker.sheaf, ⊤),
        fb(W'.U, r, c.schemeMap) s' =
          (dmEtaleChartMap ρ).appTop (fb(W.U, dmEtaleChartMap π, c.schemeMap) s) ∧
        ∀ (w : dmChartPairMap c T W a ≫ dmEtaleChartMap π = dmChartMap c T ≫ c.schemeMap)
          (q' : T'.U ⟶ c.source.U) (w' : dmChartPairMap c T' W' a' ≫ r = q' ≫ c.schemeMap)
          (hq : h ≫ dmChartMap c T = q'),
          Scheme.Modules.bigSectionsRestrict c.schemeMap.conormal.obj
              (Over.homMk (U := Over.mk q') (V := Over.mk (dmChartMap c T)) h hq)
              (cs(dmChartPairMap c T W a, dmEtaleChartMap π, dmChartMap c T, c.schemeMap, w) s) =
            cs(dmChartPairMap c T' W' a', r, q', c.schemeMap, w') s' := by
    intro r hr
    subst hr
    have w := dmChartPairMap_comp_eq c T W π a ha
    have w1 : (dmChartPairMap c T' W' a' ≫ dmEtaleChartMap ρ) ≫ dmEtaleChartMap π =
        (h ≫ dmChartMap c T) ≫ c.schemeMap := by
      rw [htρ, Category.assoc, w, Category.assoc]
    have w2 : dmChartPairMap c T' W' a' ≫ dmEtaleChartMap ρ ≫ dmEtaleChartMap π =
        (h ≫ dmChartMap c T) ≫ c.schemeMap := by
      rw [← Category.assoc]
      exact w1
    obtain ⟨s', hs1, hs2⟩ := exists_conormalSection_refine c.schemeMap (dmEtaleChartMap π)
      (h ≫ dmChartMap c T) (dmEtaleChartMap ρ) (dmChartPairMap c T' W' a') w2 w1 s
    refine ⟨s', hs1, ?_⟩
    intro _ q' w' hq
    subst hq
    rw [hs2]
    exact bigSectionsRestrict_conormalSection c.schemeMap (dmEtaleChartMap π)
      (dmChartPairMap c T W a) (dmChartMap c T) w h (h ≫ dmChartMap c T) rfl _ htρ w1 s
  obtain ⟨s', hs1, hs2⟩ := main (dmEtaleChartMap (ρ ≫ π)) (dmEtaleChartMap_comp ρ π).symm
  refine ⟨s', hres, hs1, ?_, fun w w' hq => hs2 w _ w' hq⟩
  have hp : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj W.object))).obj.map v.op (dmSectionPairPoint i hX hF a) =
      ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.map
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map ρ))).hom.app (op (c.inStack T')) (dmSectionPairPoint i hX hF a') := by
    refine (dmSectionPairPoint_res i hX hF v a).trans ?_
    rw [← ha']
    exact (dmSectionPairPoint_map i hX hF ρ a').symm
  rw [hx, dmConormalPulledBackFunction_def, dmConormalPulledBackFunction_def, hs1,
    ← dmChartFunction_map]
  exact pulledBackRingSections_restrict _ (structureSheafCommRing X.toSchPseudofunctor) ρ v
    (dmSectionPairPoint i hX hF a) (dmSectionPairPoint i hX hF a') hp _

end HodgeAtoms
