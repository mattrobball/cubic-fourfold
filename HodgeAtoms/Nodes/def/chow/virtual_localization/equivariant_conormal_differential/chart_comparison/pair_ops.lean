module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.cocontinuous

/-!
# Restrictions, sums and multiples of related conormal classes and conormal sections
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

local notation3 (prettyPrint := false) "nres(" c ", " g ") " n:max =>
  Scheme.Modules.bigSectionsRestrict
    (Scheme.Hom.conormal (RelativeDifferentialChart.schemeMap c)).obj
    (Over.homMk
      (U := Over.mk (dmChartMap c _)) (V := Over.mk (dmChartMap c _))
      (dmEtaleChartMap (Z := ofAlgSpace (RelativeDifferentialChart.source c).object.V)
        (InducedCategory.Hom.hom g))
      (dmEtaleChartMap_comp_schemeChartToBase g
        (HodgeAtoms.Stack.ofPresheafHom (RelativeDifferentialChart.source c).chart.hom.hom))) n

local notation3 (prettyPrint := false) "yres(" c ", " g ") " y:max =>
  PresheafOfModules.map
    (SheafOfModules.val (dmConormalModule (RelativeDifferentialChart.source c |> fun _ => i)
      hX hF))
    (Quiver.Hom.op (CategoryTheory.Functor.map
      (relativeChartSiteFunctor (RelativeDifferentialChart.source c).object) g)) y

/-- A covering of an object of the site of the stack refines to a covering on the site of the
chart. -/
theorem exists_dmSite_sieve (c : Chart) (T : c.site) {R : Sieve (c.inStack T)}
    (hR : R ∈ etaleTopology F.toSchPseudofunctor (c.inStack T)) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        R ((relativeChartSiteFunctor c.source.object).map g) := by
  have := relativeChartSiteFunctor_isCocontinuous hF c.source.object
  exact ⟨R.functorPullback (relativeChartSiteFunctor c.source.object),
    (relativeChartSiteFunctor c.source.object).cover_lift
      (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
      (etaleTopology F.toSchPseudofunctor) hR, fun _ _ h => h⟩

/-- The classes of sections of the kernel form a morphism of sheaves of modules. -/
theorem exists_dmConormalClassHom :
    ∃ κ : cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap ⟶
      (SheafOfModules.restrictScalars.{u + 1}
        ((sheafCompose (etaleTopology F.toSchPseudofunctor)
          (forget₂ CommRingCat RingCat.{u + 1})).map
            (inducedEtaleRingedToposMorphism i hX hF).structureMap)).obj
        (dmConormalModule i hX hF),
      ∀ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (x),
        κ.val.app (op V) x = dmConormalClass i hX hF V x := by
  obtain ⟨e, he⟩ := dmConormalClass_homEquiv i hX hF (dmConormalModule i hX hF)
  exact ⟨e (𝟙 _), fun V x => (he (𝟙 _) V x).trans rfl⟩

/-- The inclusion of the kernel into `i⁻¹ O_X` commutes with restriction. -/
theorem dmConormalKernelInclusion_naturality
    {V V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor} (v : V' ⟶ V)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    dmConormalKernelInclusion i hX hF V'
        ((cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x) =
      (dmConormalAmbientRing i hX hF).obj.map v.op (dmConormalKernelInclusion i hX hF V x) := by
  obtain ⟨j, hj, -⟩ := dmConormalKernelInclusion_spec i hX hF
  exact (hj _ _).symm.trans ((PresheafOfModules.naturality_apply j.val v.op x).trans
    (congrArg _ (hj V x)))

/-- A section pair is determined by its point of the inverse image of the sheaf represented by the
target chart. -/
theorem dmSectionPairPoint_injective (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) :
    Function.Injective (dmSectionPairPoint i hX hF (W := W) (V := V)) := by
  obtain ⟨ι, -, hι⟩ := exists_dmSectionPairPoint_iso i hX hF
  intro a b h
  rw [hι W V a, hι W V b] at h
  have key := fun z => ConcreteCategory.congr_hom
    (congrArg (fun m => m.hom.app (op V)) (ι.inv_hom_id_app W)) z
  exact (key a).symm.trans ((congrArg ((ι.hom.app W).hom.app (op V)) h).trans (key b))

/-- The restricted chart square is compatible with morphisms of the site of the source chart. -/
theorem dmChartRestrictedSquare_restrict (c : Chart) {T T' : c.site} (g : T' ⟶ T) :
    ((sectionPairFunctor i hX hF).obj c.target.object).obj.map
        ((relativeChartSiteFunctor c.source.object).map g).op (dmChartRestrictedSquare c T) =
      dmChartRestrictedSquare c T' := by
  rw [dmChartRestrictedSquare_def, dmChartRestrictedSquare_def]
  have h3 : (relativeChartSiteFunctor c.source.object).map g ≫
      sliceChartArrow hF c.source.object T.object =
        sliceChartArrow hF c.source.object T'.object :=
    relativeChartSiteFunctor_map_sliceChartArrow hF c.source.object g
  rw [← h3]
  exact (ConcreteCategory.congr_hom
    (((sectionPairFunctor i hX hF).obj c.target.object).obj.map_comp
      (sliceChartArrow hF c.source.object T.object).op
      ((relativeChartSiteFunctor c.source.object).map g).op) c.square).symm

/-- Locally on the source chart there is a section pair into a chart of the target over the
restricted chart square. -/
theorem exists_dmChartSquare_lift (c : Chart) (T : c.site) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        ∃ (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
          (π : W.object ⟶ c.target.object)
          (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T'))),
          ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T')) a =
            dmChartRestrictedSquare c T' := by
  obtain ⟨R, hR, h⟩ := dmPoint_lift_chart i hX hF c.target.object
    (V := c.inStack T) (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
  obtain ⟨S, hS, hSR⟩ := exists_dmSite_sieve c T hR
  refine ⟨S, hS, fun T' g hg => ?_⟩
  obtain ⟨W, π, q, hq⟩ := h _ (hSR g hg)
  obtain ⟨a, rfl⟩ := dmSectionPairPoint_surjective i hX hF W.object (c.inStack T') q
  refine ⟨W, π, a, dmSectionPairPoint_injective c.target.object (c.inStack T') ?_⟩
  rw [← dmSectionPairPoint_map, hq, dmSectionPairPoint_res, dmChartRestrictedSquare_restrict]

/-- Related classes and sections stay related after restriction. -/
theorem isDmConormalLocalPair_restrict (c : Chart) [IsClosedImmersion c.schemeMap]
    {T T' : c.site} (g : T' ⟶ T)
    (y : (dmConormalModule i hX hF).val.obj (op (c.inStack T)))
    (n : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤))
    (h : IsDmConormalLocalPair c T y n) :
    IsDmConormalLocalPair c T'
      ((dmConormalModule i hX hF).val.map
        ((relativeChartSiteFunctor c.source.object).map g).op y)
      (nres(c, g) n) := by
  obtain ⟨W, π, a, s, x, ha, hx, hcl, hn⟩ := (isDmConormalLocalPair_iff c T y n).mp h
  obtain ⟨κ, hκ⟩ := exists_dmConormalClassHom (i := i) (hF := hF) (hX := hX)
  let v : c.inStack T' ⟶ c.inStack T := (relativeChartSiteFunctor c.source.object).map g
  let a' := ((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a
  have ha' : ((sectionPairFunctor i hX hF).map (𝟙 W.object)).hom.app (op (c.inStack T')) a' =
      a' := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨s', h1, -, h3, h4⟩ :=
    exists_dmConormalDatum_pull c g W W π (𝟙 W.object) a a' ha' ha s x hx
  refine (isDmConormalLocalPair_iff c T' _ _).mpr ⟨W, 𝟙 W.object ≫ π, a', s',
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x, h1,
    (dmConormalKernelInclusion_naturality v x).trans h3, ?_, fun w' => ?_⟩
  · exact (hκ _ _).symm.trans ((PresheafOfModules.naturality_apply κ.val v.op x).trans
      (congrArg _ ((hκ _ _).trans hcl)))
  · have w := dmChartPairMap_comp_eq c T W π a ha
    rw [← hn w]
    exact (h4 w w' _).symm

/-- Locally on the source chart, zero is related to zero. -/
theorem exists_isDmConormalLocalPair_zero (c : Chart) [IsClosedImmersion c.schemeMap]
    (T : c.site) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g → IsDmConormalLocalPair c T' 0 0 := by
  obtain ⟨S, hS, h⟩ := exists_dmChartSquare_lift (i := i) (hF := hF) (hX := hX) c T
  refine ⟨S, hS, fun T' g hg => ?_⟩
  obtain ⟨W, π, a, ha⟩ := h g hg
  obtain ⟨κ, hκ⟩ := exists_dmConormalClassHom (i := i) (hF := hF) (hX := hX)
  obtain ⟨j, hj, -⟩ := dmConormalKernelInclusion_spec i hX hF
  obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv W
  refine (isDmConormalLocalPair_iff c T' _ _).mpr ⟨W, π, a, 0, 0, ha, ?_, ?_, fun w => ?_⟩
  · have h0 : (((Scheme.Modules.pullback (dmEtaleChartMap π)).map c.schemeMap.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso (dmEtaleChartMap π)).hom).app ⊤)
          (0 : Γ((Scheme.Modules.pullback (dmEtaleChartMap π)).obj c.schemeMap.ker.sheaf, ⊤)) =
        (0 : Γ(W.U, ⊤)) := map_zero _
    rw [h0, hρ, map_zero, dmConormalPulledBackFunction_def, map_zero, ← hj, map_zero]
    rfl
  · rw [← hκ, map_zero]
    rfl
  · exact conormalSection_zero c.schemeMap (dmEtaleChartMap π) (dmChartPairMap c T' W a)
      (dmChartMap c T') w

/-- Sums of related classes and sections are locally related. -/
theorem exists_isDmConormalLocalPair_add (c : Chart) [IsClosedImmersion c.schemeMap]
    (T : c.site) (y₁ y₂ : (dmConormalModule i hX hF).val.obj (op (c.inStack T)))
    (n₁ n₂ : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤))
    (h₁ : IsDmConormalLocalPair c T y₁ n₁) (h₂ : IsDmConormalLocalPair c T y₂ n₂) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        IsDmConormalLocalPair c T'
          ((dmConormalModule i hX hF).val.map
            ((relativeChartSiteFunctor c.source.object).map g).op (y₁ + y₂))
          (nres(c, g) (n₁ + n₂)) := by
  obtain ⟨W₁, π₁, a₁, s₁, x₁, ha₁, hx₁, hc₁, hn₁⟩ := (isDmConormalLocalPair_iff c T y₁ n₁).mp h₁
  obtain ⟨W₂, π₂, a₂, s₂, x₂, ha₂, hx₂, hc₂, hn₂⟩ := (isDmConormalLocalPair_iff c T y₂ n₂).mp h₂
  obtain ⟨κ, hκ⟩ := exists_dmConormalClassHom (i := i) (hF := hF) (hX := hX)
  obtain ⟨j, hj, -⟩ := dmConormalKernelInclusion_spec i hX hF
  have hq : ((inducedEtaleGeometricMorphism i hX hF).L.map
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map π₁))).hom.app (op (c.inStack T)) (dmSectionPairPoint i hX hF a₁) =
      ((inducedEtaleGeometricMorphism i hX hF).L.map
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map π₂))).hom.app (op (c.inStack T)) (dmSectionPairPoint i hX hF a₂) := by
    refine (dmSectionPairPoint_map i hX hF π₁ a₁).trans
      (Eq.trans ?_ (dmSectionPairPoint_map i hX hF π₂ a₂).symm)
    rw [ha₁, ha₂]
  obtain ⟨R, hR, h⟩ := dmPoint_common_data i hX hF W₁ W₂ π₁ π₂ _ _ hq
  obtain ⟨S, hS, hSR⟩ := exists_dmSite_sieve c T hR
  refine ⟨S, hS, fun T' g hg => ?_⟩
  obtain ⟨W, ρ₁, ρ₂, q, hρ, hq₁, hq₂⟩ := h _ (hSR g hg)
  obtain ⟨a, rfl⟩ := dmSectionPairPoint_surjective i hX hF W.object (c.inStack T') q
  let v : c.inStack T' ⟶ c.inStack T := (relativeChartSiteFunctor c.source.object).map g
  have ha'₁ : ((sectionPairFunctor i hX hF).map ρ₁).hom.app (op (c.inStack T')) a =
      ((sectionPairFunctor i hX hF).obj W₁.object).obj.map v.op a₁ :=
    dmSectionPairPoint_injective W₁.object (c.inStack T')
      ((dmSectionPairPoint_map i hX hF ρ₁ a).symm.trans
        (hq₁.trans (dmSectionPairPoint_res i hX hF v a₁)))
  have ha'₂ : ((sectionPairFunctor i hX hF).map ρ₂).hom.app (op (c.inStack T')) a =
      ((sectionPairFunctor i hX hF).obj W₂.object).obj.map v.op a₂ :=
    dmSectionPairPoint_injective W₂.object (c.inStack T')
      ((dmSectionPairPoint_map i hX hF ρ₂ a).symm.trans
        (hq₂.trans (dmSectionPairPoint_res i hX hF v a₂)))
  obtain ⟨t₁, h1, -, h3, h4⟩ :=
    exists_dmConormalDatum_pull c g W₁ W π₁ ρ₁ a₁ a ha'₁ ha₁ s₁ x₁ hx₁
  have H := exists_dmConormalDatum_pull c g W₂ W π₂ ρ₂ a₂ a ha'₂ ha₂ s₂ x₂ hx₂
  rw [← hρ] at H
  obtain ⟨t₂, -, -, h3', h4'⟩ := H
  obtain ⟨ρ, hρW⟩ := exists_dmChartFunction_equiv W
  refine (isDmConormalLocalPair_iff c T' _ _).mpr ⟨W, ρ₁ ≫ π₁, a, t₁ + t₂,
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x₁ +
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x₂,
    h1, ?_, ?_, fun w' => ?_⟩
  · have hpb : ∀ b₁ b₂ : Γ(W.U, ⊤),
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
            (dmChartFunction W (b₁ + b₂)) =
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
              (dmChartFunction W b₁) +
            dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
              (dmChartFunction W b₂) := by
      intro b₁ b₂
      rw [hρW, map_add, ← hρW, ← hρW, dmConormalPulledBackFunction_def,
        dmConormalPulledBackFunction_def, dmConormalPulledBackFunction_def, map_add]
    refine ((hj _ _).symm.trans ((map_add _ _ _).trans (congrArg₂ (· + ·)
      ((hj _ _).trans ((dmConormalKernelInclusion_naturality v x₁).trans h3))
      ((hj _ _).trans ((dmConormalKernelInclusion_naturality v x₂).trans h3'))))).trans
      ((hpb _ _).symm.trans (congrArg (fun b => dmConormalPulledBackFunction i hX hF
        (dmSectionPairPoint i hX hF a) (dmChartFunction W b)) (map_add _ t₁ t₂).symm))
  · have k1 : κ.val.app (op (c.inStack T'))
          ((cotangentKernelInSourceRing.{u + 1}
            (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x₁) =
        (dmConormalModule i hX hF).val.map v.op y₁ :=
      (PresheafOfModules.naturality_apply κ.val v.op x₁).trans
        (congrArg _ ((hκ _ _).trans hc₁))
    have k2 : κ.val.app (op (c.inStack T'))
          ((cotangentKernelInSourceRing.{u + 1}
            (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x₂) =
        (dmConormalModule i hX hF).val.map v.op y₂ :=
      (PresheafOfModules.naturality_apply κ.val v.op x₂).trans
        (congrArg _ ((hκ _ _).trans hc₂))
    exact (hκ _ _).symm.trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) k1 k2).trans (map_add _ y₁ y₂).symm))
  · have w₁ := dmChartPairMap_comp_eq c T W₁ π₁ a₁ ha₁
    have w₂ := dmChartPairMap_comp_eq c T W₂ π₂ a₂ ha₂
    have e₁ := (h4 w₁ w' (dmEtaleChartMap_comp_schemeChartToBase g
      (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom))).symm
    have e₂ := (h4' w₂ w' (dmEtaleChartMap_comp_schemeChartToBase g
      (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom))).symm
    rw [hn₁ w₁] at e₁
    rw [hn₂ w₂] at e₂
    refine (conormalSection_add c.schemeMap (dmEtaleChartMap (ρ₁ ≫ π₁))
      (dmChartPairMap c T' W a) (dmChartMap c T') w' t₁ t₂).trans ?_
    exact (congrArg₂ (· + ·) e₁ e₂).trans (map_add _ n₁ n₂).symm

/-- Restriction of conormal sections on the site of a chart is functorial. -/
theorem dmConormal_bigSectionsRestrict_comp (c : Chart) [IsClosedImmersion c.schemeMap]
    {T T' T'' : c.site} (g : T' ⟶ T) (g' : T'' ⟶ T')
    (n : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤)) :
    nres(c, g' ≫ g) n = nres(c, g') (nres(c, g) n) := by
  let N := etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
    c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)
  let m : N.val.obj (op T) := ULift.up n
  have h : N.val.map (g' ≫ g).op m = N.val.map g'.op (N.val.map g.op m) :=
    PresheafOfModules.map_comp_apply N.val g.op g'.op m
  have h1 : ∀ {A B : c.site} (f : B ⟶ A) (z : N.val.obj (op A)),
      (N.val.map f.op z).down = nres(c, f) z.down := fun f z =>
    etaleModuleRealization_map_down_eq c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) f z
  exact (h1 (g' ≫ g) m).symm.trans ((congrArg ULift.down h).trans
    ((h1 g' _).trans (congrArg (fun z => nres(c, g') z) (h1 g m))))

/-- Multiples of related classes and sections by a function on the chart are locally related. -/
theorem exists_isDmConormalLocalPair_smul (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site) (b : Γ(T.U, ⊤))
    (y : (dmConormalModule i hX hF).val.obj (op (c.inStack T)))
    (n : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤))
    (h : IsDmConormalLocalPair c T y n) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        IsDmConormalLocalPair c T'
          ((dmConormalModule i hX hF).val.map
            ((relativeChartSiteFunctor c.source.object).map g).op
              ((show (structureSheafCommRing F.toSchPseudofunctor).obj.obj (op (c.inStack T)) from
                  dmChartFunction (Z := F) ⟨c.inStack T, T.U, T.chart⟩ b) • y))
          (nres(c, g) (b • n)) := by
  obtain ⟨κ, hκ⟩ := exists_dmConormalClassHom (i := i) (hF := hF) (hX := hX)
  obtain ⟨j, hj, -⟩ := dmConormalKernelInclusion_spec i hX hF
  have hfn : ∀ {A B : c.site} (g : B ⟶ A) (e : Γ(A.U, ⊤)),
      (structureSheafCommRing F.toSchPseudofunctor).obj.map
          ((relativeChartSiteFunctor c.source.object).map g).op
          (dmChartFunction (Z := F) ⟨c.inStack A, A.U, A.chart⟩ e) =
        dmChartFunction (Z := F) ⟨c.inStack B, B.U, B.chart⟩
          ((dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := A) (W' := B) g.hom).appTop
            e) := by
    intro A B g e
    have hv : dmEtaleChartMap (Z := F) (W := ⟨c.inStack A, A.U, A.chart⟩)
        (W' := ⟨c.inStack B, B.U, B.chart⟩) ((relativeChartSiteFunctor c.source.object).map g) =
          dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := A) (W' := B) g.hom := by
      rw [dmEtaleChartMap_def, dmEtaleChartMap_def]
      rfl
    rw [← hv]
    exact dmChartFunction_map (Z := F) (W := ⟨c.inStack A, A.U, A.chart⟩)
      (W' := ⟨c.inStack B, B.U, B.chart⟩) ((relativeChartSiteFunctor c.source.object).map g) e
  have hsurj := isLocallySurjective_structureMap_of_isClosedImmersion hX hF hi
  have hR := Presheaf.imageSieve_mem (etaleTopology F.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom
    (dmChartFunction (Z := F) ⟨c.inStack T, T.U, T.chart⟩ b)
  obtain ⟨S₁, hS₁, hS₁R⟩ := exists_dmSite_sieve c T hR
  refine exists_covering_of_covering
    (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) hS₁ _
    (fun T₁ g₁ hg₁ => ?_)
  obtain ⟨α, hα⟩ := hS₁R g₁ hg₁
  obtain ⟨W, π, a, s, x, ha, hx, hc, hn⟩ := (isDmConormalLocalPair_iff c T₁ _ _).mp
    (isDmConormalLocalPair_restrict c g₁ y n h)
  obtain ⟨R, hR', h'⟩ := dmPoint_function_data i hX hF W.object
    (V := c.inStack T₁) (dmSectionPairPoint i hX hF a) α
  obtain ⟨S₂, hS₂, hS₂R⟩ := exists_dmSite_sieve c T₁ hR'
  refine ⟨S₂, hS₂, fun T₂ g₂ hg₂ => ?_⟩
  obtain ⟨W', ρ, q, b', hq, hpb⟩ := h' _ (hS₂R g₂ hg₂)
  obtain ⟨a', rfl⟩ := dmSectionPairPoint_surjective i hX hF W'.object (c.inStack T₂) q
  let v : c.inStack T₂ ⟶ c.inStack T₁ := (relativeChartSiteFunctor c.source.object).map g₂
  have ha' : ((sectionPairFunctor i hX hF).map ρ).hom.app (op (c.inStack T₂)) a' =
      ((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a :=
    dmSectionPairPoint_injective W.object (c.inStack T₂)
      ((dmSectionPairPoint_map i hX hF ρ a').symm.trans
        (hq.trans (dmSectionPairPoint_res i hX hF v a)))
  obtain ⟨s', h1, -, h3, h4⟩ :=
    exists_dmConormalDatum_pull c g₂ W W' π ρ a a' ha' ha s x hx
  let h₁ : T₁.U ⟶ T.U :=
    dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T₁) g₁.hom
  let h₂ : T₂.U ⟶ T₁.U :=
    dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T₁) (W' := T₂) g₂.hom
  have hαv : (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op (c.inStack T₂))
        ((dmConormalAmbientRing i hX hF).obj.map v.op α) =
      dmChartFunction (Z := F) ⟨c.inStack T₂, T₂.U, T₂.chart⟩ (h₂.appTop (h₁.appTop b)) := by
    refine (NatTrans.naturality_apply
      (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom v.op α).trans ?_
    refine (congrArg ((structureSheafCommRing F.toSchPseudofunctor).obj.map v.op)
      (hα.trans (hfn g₁ b))).trans ?_
    exact hfn g₂ _
  have htb : (dmChartPairMap c T₂ W' a').appTop b' = h₂.appTop (h₁.appTop b) := by
    obtain ⟨σ, hσ⟩ :=
      exists_dmChartFunction_equiv (Z := F) ⟨c.inStack T₂, T₂.U, T₂.chart⟩
    have k := dmStructureMap_chartFunction i hX hF ⟨c.inStack T₂, T₂.U, T₂.chart⟩ W' a' b'
    rw [hpb] at k
    have k' := k.symm.trans hαv
    rw [dmChartPairMap_def]
    apply σ.injective
    rw [← hσ, ← hσ]
    exact k'
  obtain ⟨ρW, hρW⟩ := exists_dmChartFunction_equiv W'
  have hmul : ∀ b₁ b₂ : Γ(W'.U, ⊤),
      dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a')
          (dmChartFunction W' (b₁ * b₂)) =
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a')
            (dmChartFunction W' b₁) *
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a')
            (dmChartFunction W' b₂) := by
    intro b₁ b₂
    rw [hρW, map_mul, ← hρW, ← hρW, dmConormalPulledBackFunction_def,
      dmConormalPulledBackFunction_def, dmConormalPulledBackFunction_def, map_mul]
  have hyc : (dmConormalModule i hX hF).val.map
        ((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁)).op
        ((show (structureSheafCommRing F.toSchPseudofunctor).obj.obj (op (c.inStack T)) from
          dmChartFunction (Z := F) ⟨c.inStack T, T.U, T.chart⟩ b) • y) =
      (show (structureSheafCommRing F.toSchPseudofunctor).obj.obj (op (c.inStack T₂)) from
          dmChartFunction (Z := F) ⟨c.inStack T₂, T₂.U, T₂.chart⟩ (h₂.appTop (h₁.appTop b))) •
        (dmConormalModule i hX hF).val.map v.op
          ((dmConormalModule i hX hF).val.map
            ((relativeChartSiteFunctor c.source.object).map g₁).op y) := by
    have e1 : (dmConormalModule i hX hF).val.map
          ((relativeChartSiteFunctor c.source.object).map (g₂ ≫ g₁)).op
          ((show (structureSheafCommRing F.toSchPseudofunctor).obj.obj (op (c.inStack T)) from
            dmChartFunction (Z := F) ⟨c.inStack T, T.U, T.chart⟩ b) • y) =
        (dmConormalModule i hX hF).val.map v.op
          ((dmConormalModule i hX hF).val.map
            ((relativeChartSiteFunctor c.source.object).map g₁).op
            ((show (structureSheafCommRing F.toSchPseudofunctor).obj.obj (op (c.inStack T)) from
              dmChartFunction (Z := F) ⟨c.inStack T, T.U, T.chart⟩ b) • y)) := by
      rw [CategoryTheory.Functor.map_comp, op_comp]
      exact PresheafOfModules.map_comp_apply (dmConormalModule i hX hF).val
        ((relativeChartSiteFunctor c.source.object).map g₁).op v.op _
    refine e1.trans ?_
    refine (congrArg ((dmConormalModule i hX hF).val.map v.op)
      ((dmConormalModule i hX hF).val.map_smul
        ((relativeChartSiteFunctor c.source.object).map g₁).op _ y)).trans ?_
    refine ((dmConormalModule i hX hF).val.map_smul v.op _ _).trans ?_
    exact congrArg (fun r => r • (dmConormalModule i hX hF).val.map v.op
      ((dmConormalModule i hX hF).val.map
        ((relativeChartSiteFunctor c.source.object).map g₁).op y))
      ((congrArg ((structureSheafCommRing F.toSchPseudofunctor).obj.map v.op) (hfn g₁ b)).trans
        (hfn g₂ _))
  have hnc : nres(c, g₂ ≫ g₁) (b • n) =
      (h₂.appTop (h₁.appTop b) : Γ(T₂.U, ⊤)) • nres(c, g₂) (nres(c, g₁) n) := by
    rw [dmConormal_bigSectionsRestrict_comp]
    refine (congrArg (fun z => nres(c, g₂) z) (map_smulₛₗ _ b n)).trans ?_
    exact map_smulₛₗ _ (h₁.appTop b) _
  rw [hyc, hnc]
  refine (isDmConormalLocalPair_iff c T₂ _ _).mpr ⟨W', ρ ≫ π, a', b' • s',
    (show (dmConormalAmbientRing i hX hF).obj.obj (op (c.inStack T₂)) from
      (dmConormalAmbientRing i hX hF).obj.map v.op α) •
      (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x,
    h1, ?_, ?_, fun w' => ?_⟩
  · have hβ : (((Scheme.Modules.pullback (dmEtaleChartMap (ρ ≫ π))).map
          c.schemeMap.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso (dmEtaleChartMap (ρ ≫ π))).hom).app ⊤ (b' • s') :
          Γ(W'.U, ⊤)) =
        b' * (show Γ(W'.U, ⊤) from
          ((Scheme.Modules.pullback (dmEtaleChartMap (ρ ≫ π))).map c.schemeMap.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso (dmEtaleChartMap (ρ ≫ π))).hom).app ⊤ s') :=
      conormalFunction_smul c.schemeMap (dmEtaleChartMap (ρ ≫ π)) b' s'
    refine ((hj _ _).symm.trans ((map_smul (j.val.app (op (c.inStack T₂))).hom _ _).trans
      (congrArg₂ (· * ·) hpb.symm
        ((hj _ _).trans ((dmConormalKernelInclusion_naturality v x).trans h3))))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => dmConormalPulledBackFunction i hX hF
      (dmSectionPairPoint i hX hF a') (dmChartFunction W' z)) hβ).symm
    refine Eq.trans ?_ (hmul _ _).symm
    rw [dmConormalPulledBackFunction_def i hX hF (dmSectionPairPoint i hX hF a')
      (dmChartFunction W' b')]
    rfl
  · have k1 : κ.val.app (op (c.inStack T₂))
          ((cotangentKernelInSourceRing.{u + 1}
            (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x) =
        (dmConormalModule i hX hF).val.map v.op
          ((dmConormalModule i hX hF).val.map
            ((relativeChartSiteFunctor c.source.object).map g₁).op y) :=
      (PresheafOfModules.naturality_apply κ.val v.op x).trans
        (congrArg _ ((hκ _ _).trans hc))
    refine (hκ _ _).symm.trans ((map_smul (κ.val.app (op (c.inStack T₂))).hom _ _).trans ?_)
    change (show (structureSheafCommRing F.toSchPseudofunctor).obj.obj (op (c.inStack T₂)) from
        (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op (c.inStack T₂))
          ((dmConormalAmbientRing i hX hF).obj.map v.op α)) •
      (show (dmConormalModule i hX hF).val.obj (op (c.inStack T₂)) from
        κ.val.app (op (c.inStack T₂))
          ((cotangentKernelInSourceRing.{u + 1}
            (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map v.op x)) = _
    exact congrArg₂ (fun (r : (structureSheafCommRing F.toSchPseudofunctor).obj.obj
      (op (c.inStack T₂))) (m : (dmConormalModule i hX hF).val.obj (op (c.inStack T₂))) => r • m)
      hαv k1
  · have w₁ := dmChartPairMap_comp_eq c T₁ W π a ha
    have e₁ := (h4 w₁ w' (dmEtaleChartMap_comp_schemeChartToBase g₂
      (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom))).symm
    rw [hn w₁] at e₁
    refine (conormalSection_smul c.schemeMap (dmEtaleChartMap (ρ ≫ π))
      (dmChartPairMap c T₂ W' a') (dmChartMap c T₂) w' b' s').trans ?_
    exact congrArg₂ (fun (r : Γ(T₂.U, ⊤)) m => r • m) htb e₁

end HodgeAtoms
