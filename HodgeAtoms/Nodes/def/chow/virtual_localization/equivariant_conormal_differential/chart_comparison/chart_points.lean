module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.structure_sheaf_scheme_chart_sections
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski

/-!
# Chart data for functions pulled back along a morphism of Deligne–Mumford stacks
-/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- The functions on the scheme of a chart are the sections of the structure sheaf over it. -/
theorem exists_dmChartFunction_equiv {Z : StackInGroupoids.{u}}
    (W : SchemeChartEtaleObjectData Z.toSchPseudofunctor) :
    ∃ ρ : Γ(W.U, ⊤) ≃+* (structureSheafCommRing Z.toSchPseudofunctor).obj.obj (op W.object),
      ∀ b, dmChartFunction W b = ρ b := by
  obtain ⟨ρ, hρ, -⟩ := exists_structureSheaf_schemeChart_equiv W.object W.chart
  refine ⟨ρ.symm, fun b => ?_⟩
  apply ρ.injective
  rw [ρ.apply_symm_apply, dmChartFunction_def, hρ]
  refine (globalFunctionsMap_apply_val _ _ _).trans ?_
  have e : W.chart.inv.hom ≫ W.chart.hom.hom = 𝟙 (yoneda.obj W.U) :=
    congrArg InducedCategory.Hom.hom W.chart.inv_hom_id
  have e' : W.chart.hom.hom.app (op W.U) (W.chart.inv.hom.app (op W.U) (𝟙 W.U)) = 𝟙 W.U :=
    congr($(e).app (op W.U) (𝟙 W.U))
  change ((representedGlobalSectionsEvaluation W.U).symm b).1
    ((yoneda.obj W.U).elementsMk (op W.U)
      (W.chart.hom.hom.app (op W.U) (W.chart.inv.hom.app (op W.U) (𝟙 W.U)))) = b
  rw [e', ← representedGlobalSectionsEvaluation_apply, RingEquiv.apply_symm_apply]

/-- Restricting a chart function along a morphism of charted étale objects pulls it back along the
map of chart schemes. -/
theorem dmChartFunction_map {Z : StackInGroupoids.{u}}
    {W W' : SchemeChartEtaleObjectData Z.toSchPseudofunctor} (π : W'.object ⟶ W.object)
    (b : Γ(W.U, ⊤)) :
    (structureSheafCommRing Z.toSchPseudofunctor).obj.map π.op (dmChartFunction W b) =
      dmChartFunction W' ((dmEtaleChartMap π).appTop b) := by
  rw [dmChartFunction_def, dmChartFunction_def]
  have nat := NatTrans.naturality_apply (toSheafify (etaleTopology Z.toSchPseudofunctor)
    (structurePresheaf Z.toSchPseudofunctor)) π.op
    (globalFunctionsMap W.chart.hom.hom ((representedGlobalSectionsEvaluation W.U).symm b))
  refine nat.symm.trans (congrArg _ ?_)
  have h : (EtaleSiteHom.φ π).hom ≫ W.chart.hom.hom =
      W'.chart.hom.hom ≫ yoneda.map (dmEtaleChartMap π) := by
    have h' : AlgSpace.ofScheme.map (dmEtaleChartMap π) =
        W'.chart.inv ≫ π.φ ≫ W.chart.hom := by
      rw [dmEtaleChartMap_def, Functor.map_preimage]
    have h'' := congrArg InducedCategory.Hom.hom h'
    rw [AlgSpace.ofScheme_map_hom] at h''
    have e : W'.chart.hom.hom ≫ W'.chart.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom W'.chart.hom_inv_id
    rw [h'']
    change _ = W'.chart.hom.hom ≫ W'.chart.inv.hom ≫ π.φ.hom ≫ W.chart.hom.hom
    rw [reassoc_of% e]
  change ((structurePresheaf Z.toSchPseudofunctor).map π.op).hom _ = _
  rw [structurePresheaf_map_hom, ← representedGlobalSectionsEvaluation_transport W.U W'.U]
  change globalFunctionsMap (EtaleSiteHom.φ π).hom (globalFunctionsMap W.chart.hom.hom _) =
    globalFunctionsMap W'.chart.hom.hom (globalFunctionsMap (yoneda.map (dmEtaleChartMap π)) _)
  exact (globalFunctionsMap_comp_apply _ _ _).trans
    ((congrArg (fun m => globalFunctionsMap m ((representedGlobalSectionsEvaluation W.U).symm b))
      h).trans (globalFunctionsMap_comp_apply _ _ _).symm)

variable {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
  (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)

local notation "gi" => inducedEtaleGeometricMorphism i hX hF
local notation3 (prettyPrint := false) "aX " W:max =>
  CategoryTheory.Functor.obj (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type _))
    (CategoryTheory.Functor.obj yoneda W)
local notation3 (prettyPrint := false) "aXm " k:max =>
  CategoryTheory.Functor.map (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type _))
    (CategoryTheory.Functor.map yoneda k)

/-- The point of a section pair is its image under the identification of section-pair sheaves with
inverse images of representables. -/
theorem exists_dmSectionPairPoint_iso :
    ∃ ι : yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
        (gi).L ≅ sectionPairFunctor i hX hF,
      (∀ {G : Sheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))}
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (x : (sectionPairFunctor i hX hF).obj V ⟶ G)
        (W : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
        (sp : ((sectionPairFunctor i hX hF).obj V).obj.obj (op W)),
        evaluateDirectImageSection gi ((ι.inv.app V).hom.app (op W) sp) x =
          x.hom.app (op W) sp) ∧
      ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
        (a : ((sectionPairFunctor i hX hF).obj W).obj.obj (op V)),
        dmSectionPairPoint i hX hF a = (ι.inv.app W).hom.app (op V) a := by
  obtain ⟨ι, h₁, h₂⟩ := exists_sheafifiedRepresentableIso_inducedEtale i hX hF
  refine ⟨ι, h₁, fun W V a => ?_⟩
  rw [dmSectionPairPoint_eq, h₂, inverse_image_sheafified_representable_inv]
  rfl

/-- Points of section pairs are natural in the étale object of the target. -/
theorem dmSectionPairPoint_map {W W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (k : W' ⟶ W) {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((sectionPairFunctor i hX hF).obj W').obj.obj (op V)) :
    ((gi).L.map (aXm k)).hom.app (op V) (dmSectionPairPoint i hX hF a) =
      dmSectionPairPoint i hX hF
        (((sectionPairFunctor i hX hF).map k).hom.app (op V) a) := by
  obtain ⟨ι, -, h⟩ := exists_dmSectionPairPoint_iso i hX hF
  rw [h, h]
  exact congr($((ι.inv.naturality k).symm).hom.app (op V) a)

/-- Points of section pairs are natural in the étale object of the source. -/
theorem dmSectionPairPoint_res {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor} (v : V' ⟶ V)
    (a : ((sectionPairFunctor i hX hF).obj W).obj.obj (op V)) :
    ((gi).L.obj (aX W)).obj.map v.op (dmSectionPairPoint i hX hF a) =
      dmSectionPairPoint i hX hF
        (((sectionPairFunctor i hX hF).obj W).obj.map v.op a) := by
  obtain ⟨ι, -, h⟩ := exists_dmSectionPairPoint_iso i hX hF
  rw [h, h]
  exact (NatTrans.naturality_apply (ι.inv.app W).hom v.op a).symm

/-- Every point of the inverse image of a representable is a section pair. -/
theorem dmSectionPairPoint_surjective (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) :
    Function.Surjective (dmSectionPairPoint i hX hF (W := W) (V := V)) := by
  obtain ⟨ι, -, h⟩ := exists_dmSectionPairPoint_iso i hX hF
  intro p
  refine ⟨(ι.hom.app W).hom.app (op V) p, ?_⟩
  rw [h]
  exact congr($(ι.hom_inv_id_app W).hom.app (op V) p)

/-- The structure map takes the function pulled back along a section pair to the pullback of the
function along the map of chart schemes. -/
theorem dmStructureMap_chartFunction (Q : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op Q.object))
    (b : Γ(W.U, ⊤)) :
    (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op Q.object)
        (cotangentPulledBackRingSections gi (𝟙 (dmConormalAmbientRing i hX hF))
          (dmSectionPairPoint i hX hF a) (dmChartFunction W b)) =
      dmChartFunction Q ((relativeChartMap i hF hX Q W a).appTop b) := by
  obtain ⟨ι, hι, h⟩ := exists_dmSectionPairPoint_iso i hX hF
  have hs := (ringedInverseImage_sections_locally_pulledBack gi
    (structureSheafCommRing X.toSchPseudofunctor)).2
    (inducedEtaleRingedToposMorphism i hX hF).structureMap
    (dmSectionPairPoint i hX hF a) (dmChartFunction W b)
  refine hs.symm.trans ?_
  let s := globalFunctionsMap W.chart.hom.hom ((representedGlobalSectionsEvaluation W.U).symm b)
  have key : cotangentPulledBackRingSections gi
      (inducedEtaleRingedToposMorphism i hX hF).structureMap
      (dmSectionPairPoint i hX hF a) (dmChartFunction W b) =
      (toSheafify (etaleTopology F.toSchPseudofunctor)
        (structurePresheaf F.toSchPseudofunctor)).app (op Q.object)
          (globalFunctionsMap a.1.hom s) := by
    rw [h, dmChartFunction_def]
    refine (evaluateDirectImageSection_ring _ _ _ _).symm.trans ?_
    have hu := HodgeAtoms.Stack.EtaleDiffLF.inducedEtale_unit_comp_structureMap_public i hX hF
    have hk : (RingedToposMorphism.ringedInverseDirectAdjunction gi).homEquiv
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing F.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism i hX hF).structureMap =
          structureSheafRingMap i hX hF :=
      (Adjunction.homEquiv_unit _ _ _ _).trans hu
    refine (congrArg (fun m : structureSheafCommRing X.toSchPseudofunctor ⟶
        (ringedDirectImage gi).obj (structureSheafCommRing F.toSchPseudofunctor) =>
      evaluateDirectImageSection gi ((ι.inv.app W.object).hom.app (op Q.object) a)
        (m.hom.app (op W.object) ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op W.object) s))) hk).trans ?_
    refine (congrArg (evaluateDirectImageSection gi
      ((ι.inv.app W.object).hom.app (op Q.object) a))
      (structureSheafRingMap_toSheafify_app i hX hF W.object s)).trans ?_
    exact (hι W.object (sectionwiseValue i hX hF W.object s) Q.object a).trans
      (sectionwiseValue_hom_app_apply i hX hF W.object s (op Q.object) a)
  refine key.trans ?_
  rw [dmChartFunction_def]
  refine congrArg _ ?_
  have ht : a.1.hom ≫ W.chart.hom.hom =
      Q.chart.hom.hom ≫ yoneda.map (relativeChartMap i hF hX Q W a) := by
    rw [relativeChartMap_yonedaMap]
    have e : Q.chart.hom.hom ≫ Q.chart.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom Q.chart.hom_inv_id
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ (a.1.hom ≫ W.chart.hom.hom)) e).trans (Category.id_comp _))).symm
  change globalFunctionsMap a.1.hom (globalFunctionsMap W.chart.hom.hom
      ((representedGlobalSectionsEvaluation W.U).symm b)) =
    globalFunctionsMap Q.chart.hom.hom ((representedGlobalSectionsEvaluation Q.U).symm
      ((relativeChartMap i hF hX Q W a).appTop b))
  exact (globalFunctionsMap_comp_apply _ _ _).trans
    ((congrArg (fun m => globalFunctionsMap m ((representedGlobalSectionsEvaluation W.U).symm b))
      ht).trans ((globalFunctionsMap_comp_apply _ _ _).symm.trans
        (congrArg (globalFunctionsMap Q.chart.hom.hom)
          (representedGlobalSectionsEvaluation_transport W.U Q.U _ b))))

/-- A point of the inverse image of an étale object locally comes from a charted étale object. -/
theorem dmPoint_lift_chart (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (p : ((gi).L.obj (aX Z)).obj.obj (op V)) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ Z)
        (q : ((gi).L.obj (aX W.object)).obj.obj (op V')),
        ((gi).L.map (aXm π)).hom.app (op V') q = ((gi).L.obj (aX Z)).obj.map v.op p := by
  have := schemeChart_coverDense X.toSchPseudofunctor
  have hcover := Functor.IsCoverDense.is_cover
    (G := inducedFunctor (fun Q : SchemeChartEtaleObjectData X.toSchPseudofunctor => Q.object))
    (K := etaleTopology X.toSchPseudofunctor) Z
  obtain ⟨R, hR, h⟩ := inverseImage_representable_locally_lifts gi hcover p
  refine ⟨R, hR, fun V' v hv => ?_⟩
  obtain ⟨Z', m, ⟨⟨W, l, π, fac⟩⟩, q, hq⟩ := h v hv
  refine ⟨W, π, ((gi).L.map (aXm l)).hom.app (op V') q, ?_⟩
  rw [← hq, ← fac, yoneda.map_comp, Functor.map_comp, Functor.map_comp]
  rfl

/-- Every section of `i⁻¹ O_X` is locally a chart function pulled back along a point of a chart
lying over a given point. -/
theorem dmPoint_function_data (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (p : ((gi).L.obj (aX Z)).obj.obj (op V))
    (α : (dmConormalAmbientRing i hX hF).obj.obj (op V)) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ Z)
        (q : ((gi).L.obj (aX W.object)).obj.obj (op V')) (b : Γ(W.U, ⊤)),
        ((gi).L.map (aXm π)).hom.app (op V') q = ((gi).L.obj (aX Z)).obj.map v.op p ∧
          cotangentPulledBackRingSections gi (𝟙 (dmConormalAmbientRing i hX hF)) q
            (dmChartFunction W b) = (dmConormalAmbientRing i hX hF).obj.map v.op α := by
  have := etaleSite_hasBinaryProducts X hX
  obtain ⟨S, hS, hloc⟩ := (ringedInverseImage_sections_locally_pulledBack gi
    (structureSheafCommRing X.toSchPseudofunctor)).1 V α
  refine exists_covering_of_covering _ hS _ fun V₁ v₁ hv₁ => ?_
  obtain ⟨V₀, p₀, x₀, hx₀⟩ := hloc v₁ hv₁
  obtain ⟨q₁, hfst, hsnd⟩ := inversePoint_exists_of_isLimit_binaryFan gi
    (BinaryFan.mk (prod.fst : Z ⨯ V₀ ⟶ Z) prod.snd) (prodIsProd Z V₀)
    (((gi).L.obj (aX Z)).obj.map v₁.op p) p₀
  obtain ⟨R, hR, h⟩ := dmPoint_lift_chart i hX hF (Z ⨯ V₀) q₁
  refine ⟨R, hR, fun V' v hv => ?_⟩
  obtain ⟨W, π, q, hq⟩ := h v hv
  have push : ∀ (Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (m : Z ⨯ V₀ ⟶ Y),
      ((gi).L.map (aXm (π ≫ m))).hom.app (op V') q =
        ((gi).L.obj (aX Y)).obj.map v.op (((gi).L.map (aXm m)).hom.app (op V₁) q₁) := by
    intro Y m
    have e : ((gi).L.map (aXm (π ≫ m))).hom.app (op V') q =
        ((gi).L.map (aXm m)).hom.app (op V') (((gi).L.map (aXm π)).hom.app (op V') q) := by
      rw [yoneda.map_comp, Functor.map_comp, Functor.map_comp]
      rfl
    rw [e, hq]
    exact NatTrans.naturality_apply ((gi).L.map (aXm m)).hom v.op q₁
  obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv W
  let x := (structureSheafCommRing X.toSchPseudofunctor).obj.map (π ≫ prod.snd).op x₀
  have hb : dmChartFunction W (ρ.symm x) = x := by rw [hρ, ρ.apply_symm_apply]
  refine ⟨W, π ≫ prod.fst, q, ρ.symm x, ?_, ?_⟩
  · refine (push Z prod.fst).trans ?_
    erw [hfst]
    rw [op_comp, Functor.map_comp]
    rfl
  · have e₂ : ((gi).L.obj (aX V₀)).obj.map v.op p₀ =
        ((gi).L.map (aXm (π ≫ prod.snd))).hom.app (op V') q := by
      refine Eq.trans ?_ (push V₀ prod.snd).symm
      erw [hsnd]
    rw [hb]
    have hr := pulledBackRingSections_restrict gi
      (structureSheafCommRing X.toSchPseudofunctor) (π ≫ prod.snd) v p₀ q e₂ x₀
    refine hr.symm.trans ?_
    erw [hx₀]
    rw [op_comp, Functor.map_comp]
    rfl

/-- Two chart data over the same point have a common refinement, locally. -/
theorem dmPoint_common_data {Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (W₁ W₂ : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (π₁ : W₁.object ⟶ Z) (π₂ : W₂.object ⟶ Z)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (q₁ : ((gi).L.obj (aX W₁.object)).obj.obj (op V))
    (q₂ : ((gi).L.obj (aX W₂.object)).obj.obj (op V))
    (hq : ((gi).L.map (aXm π₁)).hom.app (op V) q₁ = ((gi).L.map (aXm π₂)).hom.app (op V) q₂) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (ρ₁ : W.object ⟶ W₁.object)
        (ρ₂ : W.object ⟶ W₂.object) (q : ((gi).L.obj (aX W.object)).obj.obj (op V')),
        ρ₁ ≫ π₁ = ρ₂ ≫ π₂ ∧
          ((gi).L.map (aXm ρ₁)).hom.app (op V') q =
            ((gi).L.obj (aX W₁.object)).obj.map v.op q₁ ∧
          ((gi).L.map (aXm ρ₂)).hom.app (op V') q =
            ((gi).L.obj (aX W₂.object)).obj.map v.op q₂ := by
  have := etaleSite_hasPullbacks X.toSchPseudofunctor
  obtain ⟨r, h₁, h₂⟩ := inversePoint_exists_of_isPullback gi (IsPullback.of_hasPullback π₁ π₂)
    q₁ q₂ hq
  obtain ⟨R, hR, h⟩ := dmPoint_lift_chart i hX hF (pullback π₁ π₂) r
  refine ⟨R, hR, fun V' v hv => ?_⟩
  obtain ⟨W, π, q, hπ⟩ := h v hv
  have push : ∀ (Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (m : pullback π₁ π₂ ⟶ Y),
      ((gi).L.map (aXm (π ≫ m))).hom.app (op V') q =
        ((gi).L.obj (aX Y)).obj.map v.op (((gi).L.map (aXm m)).hom.app (op V) r) := by
    intro Y m
    have e : ((gi).L.map (aXm (π ≫ m))).hom.app (op V') q =
        ((gi).L.map (aXm m)).hom.app (op V') (((gi).L.map (aXm π)).hom.app (op V') q) := by
      rw [yoneda.map_comp, Functor.map_comp, Functor.map_comp]
      rfl
    rw [e, hπ]
    exact NatTrans.naturality_apply ((gi).L.map (aXm m)).hom v.op r
  refine ⟨W, π ≫ pullback.fst π₁ π₂, π ≫ pullback.snd π₁ π₂, q, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · refine (push _ _).trans ?_
    erw [h₁]
  · refine (push _ _).trans ?_
    erw [h₂]

/-- If two chart functions agree when pulled back along a point, they agree after a refinement of
the chart, locally. -/
theorem dmPoint_function_eq_data (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (p : ((gi).L.obj (aX W.object)).obj.obj (op V)) (b b' : Γ(W.U, ⊤))
    (h : cotangentPulledBackRingSections gi (𝟙 (dmConormalAmbientRing i hX hF)) p
        (dmChartFunction W b) =
      cotangentPulledBackRingSections gi (𝟙 (dmConormalAmbientRing i hX hF)) p
        (dmChartFunction W b')) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor) (ρ : W'.object ⟶ W.object)
        (q : ((gi).L.obj (aX W'.object)).obj.obj (op V')),
        ((gi).L.map (aXm ρ)).hom.app (op V') q = ((gi).L.obj (aX W.object)).obj.map v.op p ∧
          (dmEtaleChartMap ρ).appTop b = (dmEtaleChartMap ρ).appTop b' := by
  obtain ⟨S, hS, hloc⟩ := inversePoint_locally_of_pulledBack_eq gi
    (structureSheafCommRing X.toSchPseudofunctor) p _ _ h
  refine exists_covering_of_covering _ hS _ fun V₁ v₁ hv₁ => ?_
  obtain ⟨W₀, k, q₀, hq₀, hx⟩ := hloc v₁ hv₁
  obtain ⟨R, hR, hl⟩ := dmPoint_lift_chart i hX hF W₀ q₀
  refine ⟨R, hR, fun V' v hv => ?_⟩
  obtain ⟨W', π, q, hπ⟩ := hl v hv
  refine ⟨W', π ≫ k, q, ?_, ?_⟩
  · have e : ((gi).L.map (aXm (π ≫ k))).hom.app (op V') q =
        ((gi).L.map (aXm k)).hom.app (op V') (((gi).L.map (aXm π)).hom.app (op V') q) := by
      rw [yoneda.map_comp, Functor.map_comp, Functor.map_comp]
      rfl
    rw [e, hπ]
    refine (NatTrans.naturality_apply ((gi).L.map (aXm k)).hom v.op q₀).trans ?_
    erw [hq₀]
    rw [op_comp, Functor.map_comp]
    rfl
  · have hx' : (structureSheafCommRing X.toSchPseudofunctor).obj.map (π ≫ k).op
          (dmChartFunction W b) =
        (structureSheafCommRing X.toSchPseudofunctor).obj.map (π ≫ k).op
          (dmChartFunction W b') := by
      rw [op_comp, Functor.map_comp]
      exact congrArg ((structureSheafCommRing X.toSchPseudofunctor).obj.map π.op) hx
    rw [dmChartFunction_map, dmChartFunction_map] at hx'
    obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv W'
    rw [hρ, hρ] at hx'
    exact ρ.injective hx'

end HodgeAtoms
