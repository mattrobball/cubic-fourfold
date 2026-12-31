module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_sieve
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_ops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift_api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale

/-!
# A related class and section vanish together

A conormal class is zero exactly when locally its kernel section lies in the square of the kernel,
and a conormal section is zero exactly when locally its function lies in the square of the ideal
sheaf. Chart by chart these two conditions agree.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- A function in an ideal sheaf pulls back to a function in the inverse-image ideal sheaf. -/
theorem appTop_mem_comap_sections_top {Y W : Scheme.{u}} (J : Y.IdealSheafData) (e : W ⟶ Y)
    (b : Γ(Y, ⊤)) (hb : b ∈ J.sections ⊤) : e.appTop b ∈ (J.comap e).sections ⊤ :=
  J.app_mem_sections_comap e hb

/-- Membership in the square of the inverse-image ideal is stable under pulling back functions. -/
theorem appTop_mem_comap_sections_sq {Y Z W : Scheme.{u}} (J : Z.IdealSheafData) (f : Y ⟶ Z)
    (e : W ⟶ Y) (b : Γ(Y, ⊤)) (hb : b ∈ ((J.comap f).sections ⊤) ^ 2) :
    e.appTop b ∈ ((J.comap (e ≫ f)).sections ⊤) ^ 2 := by
  have h : ((J.comap f).sections ⊤) ≤ ((J.comap (e ≫ f)).sections ⊤).comap e.appTop.hom := by
    intro x hx
    rw [Ideal.mem_comap, Scheme.IdealSheafData.comap_comp]
    exact appTop_mem_comap_sections_top (J.comap f) e x hx
  have h2 := (Ideal.pow_right_mono h 2).trans (Ideal.le_comap_pow e.appTop.hom 2)
  exact h2 hb

/-- A section of a sheaf of modules that vanishes on the members of a covering sieve is zero. -/
theorem sheafOfModules_eq_zero_of_locally {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (M : SheafOfModules.{w} R) {T : C} (y : M.val.obj (op T))
    {S : Sieve T} (hS : S ∈ J T)
    (h : ∀ ⦃T' : C⦄ (g : T' ⟶ T), S g → M.val.map g.op y = 0) : y = 0 := by
  have hsep := M.isSheaf.isSeparated
  exact hsep T S hS y 0 (fun _ g hg => (h g hg).trans (map_zero (M.val.map g.op).hom).symm)

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

local notation3 (prettyPrint := false) "Mc " c:max =>
  CategoryTheory.Functor.obj
    (relativeChartRestriction (RelativeDifferentialChart.source c).object)
    (dmConormalModule i hX hF)

local notation3 (prettyPrint := false) "Nc " c:max =>
  etaleModuleRealization (RelativeDifferentialChart.source c).object.V
    (RelativeDifferentialChart.source c).U (RelativeDifferentialChart.source c).chart.hom
    (Scheme.Hom.conormal (RelativeDifferentialChart.schemeMap c)).obj
    (conormalSheaf_isQuasicoherent (RelativeDifferentialChart.schemeMap c))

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

/-- The function on a chart of the target, pulled back to a section of `i⁻¹ O_X` along a section
pair. -/
local notation3 (prettyPrint := false) "pb(" W ", " a ", " b ")" =>
  dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a) (dmChartFunction W b)

/-- The restriction of a section of `i⁻¹ O_X`. -/
local notation3 (prettyPrint := false) "res(" v ") " z:max =>
  (dmConormalAmbientRing i hX hF).obj.map (Quiver.Hom.op v) z

/-- The kernel of `i⁻¹ O_X → O_F` over an étale object of `F`. -/
local notation3 (prettyPrint := false) "Ker " V:max =>
  RingHom.ker ((inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op V)).hom

/-- The map of chart schemes of a morphism of étale objects with scheme charts is étale. -/
theorem etale_dmEtaleChartMap {Z : StackInGroupoids.{u}}
    {W W' : SchemeChartEtaleObjectData Z.toSchPseudofunctor} (π : W'.object ⟶ W.object) :
    Etale (dmEtaleChartMap π) := by
  rw [dmEtaleChartMap_def]
  have h : AlgSpace.ofScheme.preimage (W'.chart.inv ≫ π.φ ≫ W.chart.hom) =
      yoneda.preimage (W'.chart.inv.hom ≫ π.φ.hom ≫ W.chart.hom.hom) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    exact congrArg (fun f => f.hom) (AlgSpace.ofScheme.map_preimage _)
  rw [h]
  exact affineEtaleObject_hom_etale _ W'.chart W.chart π

/-- Restricting a pulled-back function pulls the function back along a refinement of charts. -/
theorem dmConormalPulledBackFunction_chart_restrict
    {W W' : SchemeChartEtaleObjectData X.toSchPseudofunctor} (ρ : W'.object ⟶ W.object)
    {V V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor} (v : V' ⟶ V)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op V))
    (a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op V'))
    (h : ((sectionPairFunctor i hX hF).map ρ).hom.app (op V') a' =
      ((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a)
    (b : Γ(W.U, ⊤)) :
    res(v) (pb(W, a, b)) = pb(W', a', (dmEtaleChartMap ρ).appTop b) := by
  rw [dmConormalPulledBackFunction_def, dmConormalPulledBackFunction_def, ← dmChartFunction_map]
  exact pulledBackRingSections_restrict (inducedEtaleRingedToposMorphism i hX hF).geometric
    (structureSheafCommRing X.toSchPseudofunctor) ρ v (dmSectionPairPoint i hX hF a)
    (dmSectionPairPoint i hX hF a')
    ((dmSectionPairPoint_res i hX hF v a).trans
      (h ▸ (dmSectionPairPoint_map i hX hF ρ a').symm)) (dmChartFunction W b)

/-- A pulled-back function lies in the kernel exactly when the function vanishes on the chart
scheme of the source. -/
theorem dmConormalPulledBackFunction_mem_ker_iff (Q : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op Q.object)) (b : Γ(W.U, ⊤)) :
    pb(W, a, b) ∈ Ker Q.object ↔ (relativeChartMap i hF hX Q W a).appTop b = 0 := by
  have h : (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op Q.object)
      (pb(W, a, b)) = dmChartFunction Q ((relativeChartMap i hF hX Q W a).appTop b) :=
    (congrArg _ (dmConormalPulledBackFunction_def i hX hF _ _)).trans
      (dmStructureMap_chartFunction i hX hF Q W a b)
  obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv (Z := F) Q
  rw [RingHom.mem_ker]
  refine (Eq.congr_left h).trans ?_
  rw [hρ]
  exact map_eq_zero_iff ρ ρ.injective

/-- Along a chart morphism, the pulled-back functions of a product and a sum behave like a ring
homomorphism. -/
theorem exists_dmPulledBackFunctionHom (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op V)) :
    ∃ φ : Γ(W.U, ⊤) →+* (dmConormalAmbientRing i hX hF).obj.obj (op V),
      ∀ b, pb(W, a, b) = φ b := by
  obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv (Z := X) W
  refine ⟨(cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism i hX hF).geometric
    (𝟙 (dmConormalAmbientRing i hX hF)) (dmSectionPairPoint i hX hF a)).comp ρ.toRingHom,
    fun b => ?_⟩
  rw [dmConormalPulledBackFunction_def, hρ]
  rfl

/-- The map of chart schemes of a section pair over a restriction, composed with a refinement of
target charts, is the restriction of the map of chart schemes. -/
theorem dmChartPairMap_of_map_eq (c : Chart) {T T' : c.site} (g : T' ⟶ T)
    {W W' : SchemeChartEtaleObjectData X.toSchPseudofunctor} (ρ : W'.object ⟶ W.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op (c.inStack T')))
    (h : ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T')) a' =
      ((sectionPairFunctor i hX hF).obj W.object).obj.map
        ((relativeChartSiteFunctor c.source.object).map g).op a) :
    dmChartPairMap c T' W' a' ≫ dmEtaleChartMap ρ =
      dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom ≫
        dmChartPairMap c T W a := by
  let v : c.inStack T' ⟶ c.inStack T := (relativeChartSiteFunctor c.source.object).map g
  have hv : dmEtaleChartMap (Z := F) (W := ⟨c.inStack T, T.U, T.chart⟩)
      (W' := ⟨c.inStack T', T'.U, T'.chart⟩) v =
        dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom := by
    rw [dmEtaleChartMap_def, dmEtaleChartMap_def]
    rfl
  rw [dmChartPairMap_def, dmChartPairMap_def, ← hv,
    ← relativeChartMap_map i hF hX ⟨c.inStack T', T'.U, T'.chart⟩ ρ a', h]
  exact relativeChartMap_restrict i hF hX (V := ⟨c.inStack T, T.U, T.chart⟩)
    (V' := ⟨c.inStack T', T'.U, T'.chart⟩) v W a

/-- A pulled-back function in the kernel lies, after refining the chart of the target, in the
inverse-image ideal. -/
theorem exists_dmChart_refine_mem_ideal (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T)
    (b : Γ(W.U, ⊤)) (hb : pb(W, a, b) ∈ Ker (c.inStack T)) :
    ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor) (ρ : W'.object ⟶ W.object)
      (a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op (c.inStack T))),
      ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T)) a' = a ∧
        (dmEtaleChartMap ρ).appTop b ∈
          (c.schemeMap.ker.comap (dmEtaleChartMap (ρ ≫ π))).sections ⊤ := by
  have w := dmChartPairMap_comp_eq c T W π a ha
  have hb0 : (dmChartPairMap c T W a).appTop b = 0 := by
    rw [dmChartPairMap_def]
    exact (dmConormalPulledBackFunction_mem_ker_iff ⟨c.inStack T, T.U, T.chart⟩ W a b).mp hb
  have : Etale (dmEtaleChartMap π) := etale_dmEtaleChartMap π
  have : Etale (dmChartMap c T) := schemeChartToBase_etale c.source.chart T
  obtain ⟨W₁, hmem, s, hs⟩ := schemeConormal_lift (j := c.schemeMap) (π := dmEtaleChartMap π)
    (t := dmChartPairMap c T W a) (q := dmChartMap c T) w b hb0
  rw [schemeConormalBeta_apply] at hs
  obtain ⟨W', ρ, e, hρ, hlift⟩ := exists_dmChart_over hX W W₁.ι
  have hrange : Set.range (dmChartPairMap c T W a) ⊆ Set.range W₁.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact hmem z
  let t₁ : T.U ⟶ W₁.toScheme := IsOpenImmersion.lift W₁.ι (dmChartPairMap c T W a) hrange
  have ht₁ : t₁ ≫ W₁.ι = dmChartPairMap c T W a := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨a', ha'π, -⟩ := hlift i hF ⟨c.inStack T, T.U, T.chart⟩ a t₁
    (ht₁.trans (dmChartPairMap_def c T W a))
  refine ⟨W', ρ, a', ha'π, ?_⟩
  have h1 : W₁.ι.appTop b ∈
      (c.schemeMap.ker.comap (W₁.ι ≫ dmEtaleChartMap π)).sections ⊤ := by
    have h := conormalFunction_eq_sheafι c.schemeMap (W₁.ι ≫ dmEtaleChartMap π) s
    rw [← hs]
    exact Eq.mpr (congrArg (fun z => z ∈
        (c.schemeMap.ker.comap (W₁.ι ≫ dmEtaleChartMap π)).sections ⊤) h)
      ((c.schemeMap.ker.comap (W₁.ι ≫ dmEtaleChartMap π)).sheafι_app_mem ⊤ _)
  have h2 := (c.schemeMap.ker.comap (W₁.ι ≫ dmEtaleChartMap π)).app_mem_sections_comap e.hom h1
  have e2 : e.hom ≫ W₁.ι ≫ dmEtaleChartMap π = dmEtaleChartMap (ρ ≫ π) := by
    rw [dmEtaleChartMap_comp, hρ, Category.assoc]
  rw [← Scheme.IdealSheafData.comap_comp, e2] at h2
  rw [hρ, Scheme.Hom.comp_appTop]
  exact h2

/-- Every element of the square of the kernel is, locally and over any chart datum, the pull back of
a function in the square of the inverse-image ideal of a refined chart. -/
theorem exists_dmChart_function_mem_sq (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (z : (dmConormalAmbientRing i hX hF).obj.obj (op (c.inStack T)))
    (hz : z ∈ (Ker (c.inStack T)) ^ 2) :
    ∀ ⦃T' : c.site⦄ (g : T' ⟶ T) (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
      (π : W.object ⟶ c.target.object)
      (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T'))),
      ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T')) a =
        dmChartRestrictedSquare c T' →
      ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T',
        ∀ ⦃T'' : c.site⦄ (h : T'' ⟶ T'), S h →
          ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor) (ρ : W'.object ⟶ W.object)
            (a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op (c.inStack T''))),
            ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T'')) a' =
              ((sectionPairFunctor i hX hF).obj W.object).obj.map
                ((relativeChartSiteFunctor c.source.object).map h).op a ∧
            ∃ b : Γ(W'.U, ⊤),
              b ∈ ((c.schemeMap.ker.comap (dmEtaleChartMap (ρ ≫ π))).sections ⊤) ^ 2 ∧
              pb(W', a', b) =
                res((relativeChartSiteFunctor c.source.object).map (h ≫ g)) z := by
  have restr : ∀ {A B : c.site} (h : A ⟶ B) (ρ : SchemeChartEtaleObjectData X.toSchPseudofunctor)
      (π : ρ.object ⟶ c.target.object)
      (a : ((sectionPairFunctor i hX hF).obj ρ.object).obj.obj (op (c.inStack B))),
      ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack B)) a =
        dmChartRestrictedSquare c B →
      ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack A))
        (((sectionPairFunctor i hX hF).obj ρ.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map h).op a) =
        dmChartRestrictedSquare c A := by
    intro A B h ρ π a ha
    refine (NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map π).hom
      ((relativeChartSiteFunctor c.source.object).map h).op a).trans ?_
    rw [ha]
    exact dmChartRestrictedSquare_restrict c h
  have comp : ∀ {A B C : c.site} (f : A ⟶ B) (g : B ⟶ C)
      (x : (dmConormalAmbientRing i hX hF).obj.obj (op (c.inStack C))),
      res((relativeChartSiteFunctor c.source.object).map (f ≫ g)) x =
        res((relativeChartSiteFunctor c.source.object).map f)
          (res((relativeChartSiteFunctor c.source.object).map g) x) := by
    intro A B C f g x
    rw [Functor.map_comp, op_comp, Functor.map_comp]
    rfl
  have compW : ∀ {A B C : c.site} (f : A ⟶ B) (g : B ⟶ C)
      (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
      (x : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack C))),
      ((sectionPairFunctor i hX hF).obj W.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map (f ≫ g)).op x =
        ((sectionPairFunctor i hX hF).obj W.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map f).op
          (((sectionPairFunctor i hX hF).obj W.object).obj.map
            ((relativeChartSiteFunctor c.source.object).map g).op x) := by
    intro A B C f g W x
    rw [Functor.map_comp, op_comp, Functor.map_comp]
    rfl
  have mapW : ∀ {A B : c.site} (h : A ⟶ B)
      {W W' : SchemeChartEtaleObjectData X.toSchPseudofunctor} (ρ : W'.object ⟶ W.object)
      (x : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op (c.inStack B))),
      ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack A))
          (((sectionPairFunctor i hX hF).obj W'.object).obj.map
            ((relativeChartSiteFunctor c.source.object).map h).op x) =
        ((sectionPairFunctor i hX hF).obj W.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map h).op
          (((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack B)) x) :=
    fun h _ _ ρ x => NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map ρ).hom
      ((relativeChartSiteFunctor c.source.object).map h).op x
  have compρ : ∀ {A : c.site} {W W' W'' : SchemeChartEtaleObjectData X.toSchPseudofunctor}
      (σ : W''.object ⟶ W'.object) (ρ : W'.object ⟶ W.object)
      (x : ((sectionPairFunctor i hX hF).obj W''.object).obj.obj (op (c.inStack A))),
      ((sectionPairFunctor i hX hF).map (σ ≫ ρ)).hom.app (op (c.inStack A)) x =
        ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack A))
          (((sectionPairFunctor i hX hF).map σ).hom.app (op (c.inStack A)) x) := by
    intro A W W' W'' σ ρ x
    rw [CategoryTheory.Functor.map_comp]
    rfl
  have mono : ∀ {A B : c.site} (h : A ⟶ B)
      (x : (dmConormalAmbientRing i hX hF).obj.obj (op (c.inStack B))),
      x ∈ Ker (c.inStack B) →
      res((relativeChartSiteFunctor c.source.object).map h) x ∈ Ker (c.inStack A) := by
    intro A B h x hx
    rw [RingHom.mem_ker] at hx ⊢
    refine (NatTrans.naturality_apply
      (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom
      ((relativeChartSiteFunctor c.source.object).map h).op x).trans ?_
    rw [hx]
    exact map_zero _
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · intro T' g W π a ha
    obtain ⟨R₁, hR₁, h₁⟩ := dmPoint_function_data i hX hF W.object
      (V := c.inStack T') (dmSectionPairPoint i hX hF a)
      (res((relativeChartSiteFunctor c.source.object).map g) x)
    obtain ⟨S₁, hS₁, h₁'⟩ := exists_dmSite_sieve c T' hR₁
    refine exists_covering_of_covering
      (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) hS₁
      (fun T'' h => ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor)
        (ρ : W'.object ⟶ W.object)
        (a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op (c.inStack T''))),
        ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T'')) a' =
          ((sectionPairFunctor i hX hF).obj W.object).obj.map
            ((relativeChartSiteFunctor c.source.object).map h).op a ∧
        ∃ b : Γ(W'.U, ⊤),
          b ∈ ((c.schemeMap.ker.comap (dmEtaleChartMap (ρ ≫ π))).sections ⊤) ^ 2 ∧
          pb(W', a', b) =
            res((relativeChartSiteFunctor c.source.object).map (h ≫ g)) (x * y))
      (fun T₁ g₁ hg₁ => ?_)
    obtain ⟨W₁, ρ₁, q₁, b₁, hq₁, hpb₁⟩ := h₁ _ (h₁' g₁ hg₁)
    obtain ⟨a₁, rfl⟩ := dmSectionPairPoint_surjective i hX hF W₁.object (c.inStack T₁) q₁
    have hρ₁ : ((sectionPairFunctor i hX hF).map ρ₁).hom.app (op (c.inStack T₁)) a₁ =
        ((sectionPairFunctor i hX hF).obj W.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map g₁).op a :=
      dmSectionPairPoint_injective W.object (c.inStack T₁)
        ((dmSectionPairPoint_map i hX hF ρ₁ a₁).symm.trans
          (hq₁.trans (dmSectionPairPoint_res i hX hF _ a)))
    replace hpb₁ : pb(W₁, a₁, b₁) =
        res((relativeChartSiteFunctor c.source.object).map g₁)
          (res((relativeChartSiteFunctor c.source.object).map g) x) :=
      (dmConormalPulledBackFunction_def i hX hF _ _).trans hpb₁
    obtain ⟨R₂, hR₂, h₂⟩ := dmPoint_function_data i hX hF W₁.object
      (V := c.inStack T₁) (dmSectionPairPoint i hX hF a₁)
      (res((relativeChartSiteFunctor c.source.object).map (g₁ ≫ g)) y)
    obtain ⟨S₂, hS₂, h₂'⟩ := exists_dmSite_sieve c T₁ hR₂
    refine ⟨S₂, hS₂, fun T₂ g₂ hg₂ => ?_⟩
    obtain ⟨W₂, ρ₂, q₂, b₂, hq₂, hpb₂⟩ := h₂ _ (h₂' g₂ hg₂)
    obtain ⟨a₂, rfl⟩ := dmSectionPairPoint_surjective i hX hF W₂.object (c.inStack T₂) q₂
    have hρ₂ : ((sectionPairFunctor i hX hF).map ρ₂).hom.app (op (c.inStack T₂)) a₂ =
        ((sectionPairFunctor i hX hF).obj W₁.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map g₂).op a₁ :=
      dmSectionPairPoint_injective W₁.object (c.inStack T₂)
        ((dmSectionPairPoint_map i hX hF ρ₂ a₂).symm.trans
          (hq₂.trans (dmSectionPairPoint_res i hX hF _ a₁)))
    replace hpb₂ : pb(W₂, a₂, b₂) =
        res((relativeChartSiteFunctor c.source.object).map g₂)
          (res((relativeChartSiteFunctor c.source.object).map (g₁ ≫ g)) y) :=
      (dmConormalPulledBackFunction_def i hX hF _ _).trans hpb₂
    have ha₂ : ((sectionPairFunctor i hX hF).map ((ρ₂ ≫ ρ₁) ≫ π)).hom.app (op (c.inStack T₂)) a₂ =
        dmChartRestrictedSquare c T₂ := by
      rw [compρ, compρ, hρ₂, mapW, hρ₁, ← compW]
      exact restr (g₂ ≫ g₁) W π a ha
    have hx₂ : pb(W₂, a₂, (dmEtaleChartMap ρ₂).appTop b₁) =
        res((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁ ≫ g)) x := by
      rw [← dmConormalPulledBackFunction_chart_restrict ρ₂ _ a₁ a₂ hρ₂, hpb₁, ← comp, ← comp,
        Category.assoc]
    have hy₂ : pb(W₂, a₂, b₂) =
        res((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁ ≫ g)) y := by
      rw [hpb₂, ← comp]
    have hxK : pb(W₂, a₂, (dmEtaleChartMap ρ₂).appTop b₁) ∈ Ker (c.inStack T₂) := by
      rw [hx₂]
      exact mono _ x hx
    obtain ⟨W₃, ρ₃, a₃, hρ₃, hm₃⟩ := exists_dmChart_refine_mem_ideal c T₂ W₂ _ a₂ ha₂ _ hxK
    have hy₃ : pb(W₃, a₃, (dmEtaleChartMap ρ₃).appTop b₂) =
        res((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁ ≫ g)) y := by
      rw [← hy₂]
      have h := dmConormalPulledBackFunction_chart_restrict (i := i) (hF := hF) (hX := hX) ρ₃
        (𝟙 (c.inStack T₂)) a₂ a₃ (by rw [op_id, CategoryTheory.Functor.map_id]; exact hρ₃) b₂
      rw [op_id, CategoryTheory.Functor.map_id] at h
      exact h.symm
    have ha₃ : ((sectionPairFunctor i hX hF).map (ρ₃ ≫ (ρ₂ ≫ ρ₁) ≫ π)).hom.app
        (op (c.inStack T₂)) a₃ = dmChartRestrictedSquare c T₂ := by
      rw [compρ, hρ₃, ha₂]
    have hyK : pb(W₃, a₃, (dmEtaleChartMap ρ₃).appTop b₂) ∈ Ker (c.inStack T₂) := by
      rw [hy₃]
      exact mono _ y hy
    obtain ⟨W₄, ρ₄, a₄, hρ₄, hm₄⟩ := exists_dmChart_refine_mem_ideal c T₂ W₃ _ a₃ ha₃ _ hyK
    have hρ : ((sectionPairFunctor i hX hF).map (ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁)).hom.app
        (op (c.inStack T₂)) a₄ = ((sectionPairFunctor i hX hF).obj W.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁)).op a := by
      rw [compρ, compρ, compρ, hρ₄, hρ₃, hρ₂, mapW, hρ₁, ← compW]
    have hxm : (dmEtaleChartMap ρ₄).appTop ((dmEtaleChartMap ρ₃).appTop
        ((dmEtaleChartMap ρ₂).appTop b₁)) ∈
        (c.schemeMap.ker.comap (dmEtaleChartMap ((ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁) ≫ π))).sections ⊤ := by
      have h := appTop_mem_comap_sections_top _ (dmEtaleChartMap ρ₄) _ hm₃
      rw [← Scheme.IdealSheafData.comap_comp, ← dmEtaleChartMap_comp] at h
      simpa only [Category.assoc] using h
    have hym : (dmEtaleChartMap ρ₄).appTop ((dmEtaleChartMap ρ₃).appTop b₂) ∈
        (c.schemeMap.ker.comap (dmEtaleChartMap ((ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁) ≫ π))).sections ⊤ := by
      simpa only [Category.assoc] using hm₄
    refine ⟨W₄, ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁, a₄, hρ,
      (dmEtaleChartMap ρ₄).appTop ((dmEtaleChartMap ρ₃).appTop
        ((dmEtaleChartMap ρ₂).appTop b₁)) *
        (dmEtaleChartMap ρ₄).appTop ((dmEtaleChartMap ρ₃).appTop b₂), by
      rw [pow_two]; exact Ideal.mul_mem_mul hxm hym, ?_⟩
    obtain ⟨φ, hφ⟩ := exists_dmPulledBackFunctionHom (i := i) (hF := hF) (hX := hX) W₄ a₄
    have hres : ∀ {W₅ W₆ : SchemeChartEtaleObjectData X.toSchPseudofunctor}
        (σ : W₆.object ⟶ W₅.object)
        (p : ((sectionPairFunctor i hX hF).obj W₅.object).obj.obj (op (c.inStack T₂)))
        (p' : ((sectionPairFunctor i hX hF).obj W₆.object).obj.obj (op (c.inStack T₂))),
        ((sectionPairFunctor i hX hF).map σ).hom.app (op (c.inStack T₂)) p' = p →
        ∀ b, pb(W₆, p', (dmEtaleChartMap σ).appTop b) = pb(W₅, p, b) := by
      intro W₅ W₆ σ p p' hp b
      have h := dmConormalPulledBackFunction_chart_restrict (i := i) (hF := hF) (hX := hX) σ
        (𝟙 (c.inStack T₂)) p p' (by rw [op_id, CategoryTheory.Functor.map_id]; exact hp) b
      rw [op_id, CategoryTheory.Functor.map_id] at h
      exact h.symm
    have h1 := (hres ρ₄ a₃ a₄ hρ₄ _).trans ((hres ρ₃ a₂ a₃ hρ₃ _).trans hx₂)
    have h2 := (hres ρ₄ a₃ a₄ hρ₄ _).trans hy₃
    rw [Category.assoc, hφ, map_mul, ← hφ, ← hφ, h1, h2]
    exact (map_mul _ _ _).symm
  · intro T' g W π a ha
    obtain ⟨S₁, hS₁, h₁⟩ := hx g W π a ha
    refine exists_covering_of_covering
      (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) hS₁
      (fun T'' h => ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor)
        (ρ : W'.object ⟶ W.object)
        (a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op (c.inStack T''))),
        ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T'')) a' =
          ((sectionPairFunctor i hX hF).obj W.object).obj.map
            ((relativeChartSiteFunctor c.source.object).map h).op a ∧
        ∃ b : Γ(W'.U, ⊤),
          b ∈ ((c.schemeMap.ker.comap (dmEtaleChartMap (ρ ≫ π))).sections ⊤) ^ 2 ∧
          pb(W', a', b) =
            res((relativeChartSiteFunctor c.source.object).map (h ≫ g)) (x + y))
      (fun T₁ g₁ hg₁ => ?_)
    obtain ⟨W₁, ρ₁, a₁, hρ₁, b₁, hm₁, hpb₁⟩ := h₁ g₁ hg₁
    have ha₁ : ((sectionPairFunctor i hX hF).map (ρ₁ ≫ π)).hom.app (op (c.inStack T₁)) a₁ =
        dmChartRestrictedSquare c T₁ := by
      rw [compρ, hρ₁]
      exact restr g₁ W π a ha
    obtain ⟨S₂, hS₂, h₂⟩ := hy (g₁ ≫ g) W₁ (ρ₁ ≫ π) a₁ ha₁
    refine ⟨S₂, hS₂, fun T₂ g₂ hg₂ => ?_⟩
    obtain ⟨W₂, ρ₂, a₂, hρ₂, b₂, hm₂, hpb₂⟩ := h₂ g₂ hg₂
    have hρ : ((sectionPairFunctor i hX hF).map (ρ₂ ≫ ρ₁)).hom.app (op (c.inStack T₂)) a₂ =
        ((sectionPairFunctor i hX hF).obj W.object).obj.map
          ((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁)).op a := by
      rw [compρ, hρ₂, mapW, hρ₁, ← compW]
    have hm₁' : (dmEtaleChartMap ρ₂).appTop b₁ ∈
        ((c.schemeMap.ker.comap (dmEtaleChartMap ((ρ₂ ≫ ρ₁) ≫ π))).sections ⊤) ^ 2 := by
      have h := appTop_mem_comap_sections_sq _ _ (dmEtaleChartMap ρ₂) _ hm₁
      rw [← dmEtaleChartMap_comp] at h
      simpa only [Category.assoc] using h
    have hm₂' : b₂ ∈
        ((c.schemeMap.ker.comap (dmEtaleChartMap ((ρ₂ ≫ ρ₁) ≫ π))).sections ⊤) ^ 2 := by
      simpa only [Category.assoc] using hm₂
    refine ⟨W₂, ρ₂ ≫ ρ₁, a₂, hρ, _, add_mem hm₁' hm₂', ?_⟩
    obtain ⟨φ, hφ⟩ := exists_dmPulledBackFunctionHom (i := i) (hF := hF) (hX := hX) W₂ a₂
    have h1 : pb(W₂, a₂, (dmEtaleChartMap ρ₂).appTop b₁) =
        res((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁ ≫ g)) x := by
      rw [← dmConormalPulledBackFunction_chart_restrict ρ₂ _ a₁ a₂ hρ₂, hpb₁, ← comp]
    have h2 : pb(W₂, a₂, b₂) =
        res((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁ ≫ g)) y := by
      rw [hpb₂]
    rw [hφ, map_add, ← hφ, ← hφ, h1, h2, Category.assoc]
    exact (map_add _ _ _).symm

/-- If the class of a related pair is zero, the section is locally zero. -/
theorem exists_conormalSection_eq_zero_of_class_eq_zero (c : Chart)
    [IsClosedImmersion c.schemeMap] (hi : Stack.IsClosedImmersion i) (T : c.site)
    (y : (dmConormalModule i hX hF).val.obj (op (c.inStack T))) (n : (Nc c).val.obj (op T))
    (h : IsDmConormalLocalPair c T y n.down) (hy : y = 0) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g → (Nc c).val.map g.op n = 0 := by
  obtain ⟨W, π, a, s, x, ha, hx, hcl, hn⟩ := (isDmConormalLocalPair_iff c T y _).mp h
  have w := dmChartPairMap_comp_eq c T W π a ha
  have hcl0 := hcl.trans hy
  obtain ⟨R, hR, h0⟩ := ((dmConormalClass_quotient hX hF hi (c.inStack T)).2 x).mp hcl0
  obtain ⟨S₀, hS₀, h₀⟩ := exists_dmSite_sieve c T hR
  refine exists_covering_of_covering
    (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) hS₀
    (fun T' g => (Nc c).val.map g.op n = 0) (fun T₁ g₁ hg₁ => ?_)
  let v₁ : c.inStack T₁ ⟶ c.inStack T := (relativeChartSiteFunctor c.source.object).map g₁
  have hz := h0 v₁ (h₀ g₁ hg₁)
  rw [hx] at hz
  have ha₁ : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T₁))
      (((sectionPairFunctor i hX hF).obj W.object).obj.map v₁.op a) =
        dmChartRestrictedSquare c T₁ := by
    refine (NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map π).hom v₁.op a).trans ?_
    rw [ha]
    exact dmChartRestrictedSquare_restrict c g₁
  obtain ⟨S₁, hS₁, h₁⟩ := exists_dmChart_function_mem_sq c T₁ _ hz (𝟙 T₁) W π _ ha₁
  refine exists_covering_of_covering
    (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) hS₁
    (fun T' g => (Nc c).val.map (g ≫ g₁).op n = 0) (fun T₂ g₂ hg₂ => ?_)
  obtain ⟨W₂, ρ₂, a₂, hρ₂, b, hm, hpb⟩ := h₁ g₂ hg₂
  let v₂ : c.inStack T₂ ⟶ c.inStack T₁ := (relativeChartSiteFunctor c.source.object).map g₂
  have hρ : ((sectionPairFunctor i hX hF).map ρ₂).hom.app (op (c.inStack T₂)) a₂ =
      ((sectionPairFunctor i hX hF).obj W.object).obj.map (v₂ ≫ v₁).op a := by
    rw [hρ₂, op_comp, Functor.map_comp]
    rfl
  have heq : pb(W₂, a₂, b) = pb(W₂, a₂, (dmEtaleChartMap ρ₂).appTop (fb(W.U, dmEtaleChartMap π,
      c.schemeMap) s)) := by
    rw [hpb, ← dmConormalPulledBackFunction_chart_restrict ρ₂ (v₂ ≫ v₁) a a₂ hρ, Category.comp_id,
      op_comp, Functor.map_comp]
    rfl
  obtain ⟨R₃, hR₃, h₃⟩ := dmPoint_function_eq_data i hX hF W₂ (V := c.inStack T₂)
    (dmSectionPairPoint i hX hF a₂) _ _
    ((dmConormalPulledBackFunction_def i hX hF _ _).symm.trans
      (heq.trans (dmConormalPulledBackFunction_def i hX hF _ _)))
  obtain ⟨S₃, hS₃, h₃'⟩ := exists_dmSite_sieve c T₂ hR₃
  refine ⟨S₃, hS₃, fun T₃ g₃ hg₃ => ?_⟩
  obtain ⟨W₃, σ, q, hq, hfun⟩ := h₃ _ (h₃' g₃ hg₃)
  obtain ⟨a₃, rfl⟩ := dmSectionPairPoint_surjective i hX hF W₃.object (c.inStack T₃) q
  let v₃ : c.inStack T₃ ⟶ c.inStack T₂ := (relativeChartSiteFunctor c.source.object).map g₃
  have hσ : ((sectionPairFunctor i hX hF).map σ).hom.app (op (c.inStack T₃)) a₃ =
      ((sectionPairFunctor i hX hF).obj W₂.object).obj.map v₃.op a₂ :=
    dmSectionPairPoint_injective W₂.object (c.inStack T₃)
      ((dmSectionPairPoint_map i hX hF σ a₃).symm.trans
        (hq.trans (dmSectionPairPoint_res i hX hF v₃ a₂)))
  let G : T₃ ⟶ T := g₃ ≫ g₂ ≫ g₁
  have hG : ((sectionPairFunctor i hX hF).map (σ ≫ ρ₂)).hom.app (op (c.inStack T₃)) a₃ =
      ((sectionPairFunctor i hX hF).obj W.object).obj.map
        ((relativeChartSiteFunctor c.source.object).map G).op a := by
    have e : (relativeChartSiteFunctor c.source.object).map G = v₃ ≫ v₂ ≫ v₁ := by
      simp only [G, Functor.map_comp]
      rfl
    rw [e, CategoryTheory.Functor.map_comp]
    change ((sectionPairFunctor i hX hF).map ρ₂).hom.app (op (c.inStack T₃))
      (((sectionPairFunctor i hX hF).map σ).hom.app (op (c.inStack T₃)) a₃) = _
    rw [hσ]
    refine (NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map ρ₂).hom v₃.op a₂).trans ?_
    rw [hρ, op_comp (f := v₃) (g := v₂ ≫ v₁), Functor.map_comp]
    rfl
  have ht := dmChartPairMap_of_map_eq c G (σ ≫ ρ₂) a a₃ hG
  have ha₃ : ((sectionPairFunctor i hX hF).map ((σ ≫ ρ₂) ≫ π)).hom.app (op (c.inStack T₃)) a₃ =
      dmChartRestrictedSquare c T₃ := by
    rw [CategoryTheory.Functor.map_comp]
    change ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T₃))
      (((sectionPairFunctor i hX hF).map (σ ≫ ρ₂)).hom.app (op (c.inStack T₃)) a₃) = _
    rw [hG]
    refine (NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map π).hom
      ((relativeChartSiteFunctor c.source.object).map G).op a).trans ?_
    rw [ha]
    exact dmChartRestrictedSquare_restrict c G
  have w₃ := dmChartPairMap_comp_eq c T₃ W₃ ((σ ≫ ρ₂) ≫ π) a₃ ha₃
  rw [dmEtaleChartMap_comp] at w₃
  have w₃' : (dmChartPairMap c T₃ W₃ a₃ ≫ dmEtaleChartMap (σ ≫ ρ₂)) ≫ dmEtaleChartMap π =
      dmChartMap c T₃ ≫ c.schemeMap := by
    rw [Category.assoc]
    exact w₃
  obtain ⟨s', hfs, hcs⟩ := exists_conormalSection_refine c.schemeMap (dmEtaleChartMap π)
    (dmChartMap c T₃) (dmEtaleChartMap (σ ≫ ρ₂)) (dmChartPairMap c T₃ W₃ a₃) w₃ w₃' s
  have hmem : fb(W₃.U, dmEtaleChartMap (σ ≫ ρ₂) ≫ dmEtaleChartMap π, c.schemeMap) s' ∈
      ((c.schemeMap.ker.comap (dmEtaleChartMap (σ ≫ ρ₂) ≫ dmEtaleChartMap π)).sections ⊤) ^ 2 := by
    have h := appTop_mem_comap_sections_sq c.schemeMap.ker _ (dmEtaleChartMap σ) b hm
    rw [hfun, dmEtaleChartMap_comp ρ₂ π, ← Category.assoc] at h
    rw [hfs, dmEtaleChartMap_comp σ ρ₂, Scheme.Hom.comp_appTop]
    exact h
  have : Etale (dmEtaleChartMap π) := etale_dmEtaleChartMap π
  have : Etale (dmEtaleChartMap (σ ≫ ρ₂)) := etale_dmEtaleChartMap _
  have hzero := conormalSection_eq_zero_of_mem_sq c.schemeMap
    (dmEtaleChartMap (σ ≫ ρ₂) ≫ dmEtaleChartMap π) (dmChartPairMap c T₃ W₃ a₃)
    (dmChartMap c T₃) w₃ s' hmem
  have hq : dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T₃) G.hom ≫
      dmChartMap c T = dmChartMap c T₃ :=
    dmEtaleChartMap_comp_schemeChartToBase G
      (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)
  have w'' : (dmChartPairMap c T₃ W₃ a₃ ≫ dmEtaleChartMap (σ ≫ ρ₂)) ≫ dmEtaleChartMap π =
      dmChartMap c T₃ ≫ c.schemeMap := w₃'
  have hr := bigSectionsRestrict_conormalSection c.schemeMap (dmEtaleChartMap π)
    (dmChartPairMap c T W a) (dmChartMap c T) w
    (dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T₃) G.hom)
    (dmChartMap c T₃) hq (dmChartPairMap c T₃ W₃ a₃ ≫ dmEtaleChartMap (σ ≫ ρ₂)) ht w'' s
  have hdown : ((Nc c).val.map G.op n).down = 0 := by
    refine (etaleModuleRealization_map_down_eq c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) G n).trans ?_
    rw [← hn w]
    refine hr.trans (hcs.symm.trans hzero)
  have e : (g₃ ≫ g₂) ≫ g₁ = G := Category.assoc _ _ _
  rw [e]
  exact ULift.down_injective hdown

/-- If the section of a related pair is zero, the class is locally zero. -/
theorem exists_conormalClass_eq_zero_of_section_eq_zero (c : Chart)
    [IsClosedImmersion c.schemeMap] (hi : Stack.IsClosedImmersion i) (T : c.site)
    (y : (Mc c).val.obj (op T))
    (n : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤))
    (h : IsDmConormalLocalPair c T y n) (hn0 : n = 0) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g → (Mc c).val.map g.op y = 0 := by
  obtain ⟨W, π, a, s, x, ha, hx, hcl, hn⟩ := (isDmConormalLocalPair_iff c T y _).mp h
  have w := dmChartPairMap_comp_eq c T W π a ha
  have hcs := (hn w).trans hn0
  have : Etale (dmEtaleChartMap π) := etale_dmEtaleChartMap π
  have : Etale (dmChartMap c T) := schemeChartToBase_etale c.source.chart T
  have hv := fun x₀ : T.U => exists_isAffineOpen_conormalFunction_mem_sq c.schemeMap
    (dmEtaleChartMap π) (dmChartPairMap c T W a) (dmChartMap c T) w s hcs x₀
  choose O hO hxO hmemO using hv
  have hV : ∀ x₀ : T.U, ∃ V : T.U.Opens, x₀ ∈ V ∧ V ≤ dmChartPairMap c T W a ⁻¹ᵁ O x₀ :=
    fun x₀ => ⟨_, hxO x₀, le_rfl⟩
  choose V hxV hVO using hV
  have hV' : TopologicalSpace.IsOpenCover V :=
    eq_top_iff.mpr fun x₀ _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x₀, hxV x₀⟩
  obtain ⟨S, hS, hfac⟩ := exists_dmSite_sieve_of_openCover T (T.U.openCoverOfIsOpenCover V hV')
  refine ⟨S, hS, fun T' g hg => ?_⟩
  obtain ⟨(x₀ : T.U), k, hk⟩ := hfac g hg
  change T'.U ⟶ (V x₀).toScheme at k
  change k ≫ (V x₀).ι =
    dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom at hk
  let v : c.inStack T' ⟶ c.inStack T := (relativeChartSiteFunctor c.source.object).map g
  obtain ⟨W', ρ, e, hρ, hlift⟩ := exists_dmChart_over hX W (O x₀).ι
  let a₁ := ((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a
  have hv : dmEtaleChartMap (Z := F) (W := ⟨c.inStack T, T.U, T.chart⟩)
      (W' := ⟨c.inStack T', T'.U, T'.chart⟩) v =
        dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom := by
    rw [dmEtaleChartMap_def, dmEtaleChartMap_def]
    rfl
  have ha₁ : relativeChartMap i hF hX ⟨c.inStack T', T'.U, T'.chart⟩ W a₁ =
      (k ≫ (V x₀).ι) ≫ dmChartPairMap c T W a := by
    rw [hk, ← hv, dmChartPairMap_def]
    exact relativeChartMap_restrict i hF hX (V := ⟨c.inStack T, T.U, T.chart⟩)
      (V' := ⟨c.inStack T', T'.U, T'.chart⟩) v W a
  let f' : (V x₀).toScheme ⟶ (O x₀).toScheme :=
    (dmChartPairMap c T W a).resLE (O x₀) (V x₀) (hVO x₀)
  have hf' : f' ≫ (O x₀).ι = (V x₀).ι ≫ dmChartPairMap c T W a := Scheme.Hom.resLE_comp_ι _ _
  have ht : (k ≫ f') ≫ (O x₀).ι =
      relativeChartMap i hF hX ⟨c.inStack T', T'.U, T'.chart⟩ W a₁ := by
    rw [ha₁, Category.assoc, hf', Category.assoc]
  obtain ⟨a', ha'π, -⟩ := hlift i hF ⟨c.inStack T', T'.U, T'.chart⟩ a₁ (k ≫ f') ht
  have ha'' : ((sectionPairFunctor i hX hF).map (ρ ≫ π)).hom.app (op (c.inStack T')) a' =
      dmChartRestrictedSquare c T' := by
    rw [CategoryTheory.Functor.map_comp]
    change ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T'))
      (((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T')) a') = _
    rw [ha'π]
    refine (NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map π).hom v.op a).trans ?_
    rw [ha]
    exact dmChartRestrictedSquare_restrict c g
  have hmem : (dmEtaleChartMap ρ).appTop (fb(W.U, dmEtaleChartMap π, c.schemeMap) s) ∈
      ((c.schemeMap.ker.comap (dmEtaleChartMap (ρ ≫ π))).sections ⊤) ^ 2 := by
    have h := appTop_mem_comap_sections_sq c.schemeMap.ker ((O x₀).ι ≫ dmEtaleChartMap π)
      e.hom _ (hmemO x₀)
    rw [dmEtaleChartMap_comp, hρ, Scheme.Hom.comp_appTop, Category.assoc]
    exact h
  change (dmConormalModule i hX hF).val.map v.op y = 0
  let x' : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T')) :=
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x
  have hcl' : dmConormalClass i hX hF (c.inStack T') x' =
      (dmConormalModule i hX hF).val.map v.op y := by
    rw [← hcl]
    exact (dmConormalClass_restrict hF hX i v x).symm
  have hι : dmConormalKernelInclusion i hX hF (c.inStack T') x' =
      pb(W', a', (dmEtaleChartMap ρ).appTop (fb(W.U, dmEtaleChartMap π, c.schemeMap) s)) := by
    refine (dmConormalKernelInclusion_naturality v x).trans ?_
    rw [hx]
    exact dmConormalPulledBackFunction_chart_restrict ρ v a a' ha'π _
  have hK : dmConormalKernelInclusion i hX hF (c.inStack T') x' ∈ (Ker (c.inStack T')) ^ 2 := by
    rw [hι]
    obtain ⟨φ, hφ⟩ := exists_dmPulledBackFunctionHom (i := i) (hF := hF) (hX := hX) W' a'
    have hle : (c.schemeMap.ker.comap (dmEtaleChartMap (ρ ≫ π))).sections ⊤ ≤
        (Ker (c.inStack T')).comap φ := by
      intro β hβ
      rw [Ideal.mem_comap, ← hφ]
      refine (dmConormalPulledBackFunction_mem_ker_iff ⟨c.inStack T', T'.U, T'.chart⟩ W' a' β).mpr
        ?_
      rw [← dmChartPairMap_def c T' W' a']
      exact appTop_eq_zero_of_mem_comap_ker c.schemeMap (dmEtaleChartMap (ρ ≫ π))
        (dmChartPairMap c T' W' a') (dmChartMap c T')
        (dmChartPairMap_comp_eq c T' W' (ρ ≫ π) a' ha'') β hβ
    rw [hφ]
    exact (Ideal.pow_right_mono hle 2).trans (Ideal.le_comap_pow φ 2) hmem
  have h0 : dmConormalClass i hX hF (c.inStack T') x' = 0 := by
    refine ((dmConormalClass_quotient hX hF hi (c.inStack T')).2 x').mpr
      ⟨⊤, (etaleTopology F.toSchPseudofunctor).top_mem _, fun V' m _ => ?_⟩
    have h := Ideal.mem_map_of_mem ((dmConormalAmbientRing i hX hF).obj.map m.op).hom hK
    rw [Ideal.map_pow] at h
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_) 2 h
    rw [Ideal.mem_comap, RingHom.mem_ker]
    refine (NatTrans.naturality_apply
      (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom m.op z).trans ?_
    rw [RingHom.mem_ker] at hz
    rw [hz]
    exact map_zero _
  rw [← hcl']
  exact h0

/-- A conormal class and a conormal section related by the graph of the chart comparison vanish
together. -/
theorem isDmConormalGraph_eq_zero_iff (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site) (y : (Mc c).val.obj (op T))
    (n : (Nc c).val.obj (op T)) (h : IsDmConormalGraph c T y n) : y = 0 ↔ n = 0 := by
  obtain ⟨S, hS, hrel⟩ := (isDmConormalGraph_iff c T y n).mp h
  constructor
  · intro hy
    obtain ⟨S', hS', h'⟩ := sheafOfModules_locally_of_covering (Nc c)
      (fun _ z => z = 0) n hS (fun T₁ g₁ hg₁ => by
        have hr := (isDmConormalRelated_iff c T₁ _ _).mp (hrel g₁ hg₁)
        refine exists_conormalSection_eq_zero_of_class_eq_zero c hi T₁ _ _ hr ?_
        rw [hy]
        exact map_zero _)
    exact sheafOfModules_eq_zero_of_locally (Nc c) n hS' h'
  · intro hn
    obtain ⟨S', hS', h'⟩ := sheafOfModules_locally_of_covering (Mc c)
      (fun _ z => z = 0) y hS (fun T₁ g₁ hg₁ => by
        have hr := (isDmConormalRelated_iff c T₁ _ _).mp (hrel g₁ hg₁)
        refine exists_conormalClass_eq_zero_of_section_eq_zero c hi T₁ _ _ hr ?_
        rw [hn, map_zero]
        rfl)
    exact sheafOfModules_eq_zero_of_locally (Mc c) y hS' h'

end HodgeAtoms
