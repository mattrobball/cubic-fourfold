module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_sieve
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_ops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api

/-!
# The graph of the chart comparison is closed under restriction, sums and scalars
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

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

/-- A relation which comes from one section of the ideal sheaf on each member of a covering sieve
belongs to the graph. -/
theorem isDmConormalGraph_of_pairs (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : (Mc c).val.obj (op T)) (n : (Nc c).val.obj (op T))
    (h : ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        IsDmConormalLocalPair c T' ((Mc c).val.map g.op y) ((Nc c).val.map g.op n).down) :
    IsDmConormalGraph c T y n := by
  obtain ⟨S, hS, hp⟩ := h
  exact (isDmConormalGraph_iff c T y n).mpr
    ⟨S, hS, fun T' g hg => (isDmConormalRelated_iff c T' _ _).mpr (hp g hg)⟩

/-- Restricting a related pair gives the restriction of the related sections of the two sheaves. -/
theorem isDmConormalLocalPair_map (c : Chart) [IsClosedImmersion c.schemeMap] {T T' : c.site}
    (g : T' ⟶ T) (y : (Mc c).val.obj (op T)) (n : (Nc c).val.obj (op T))
    (h : IsDmConormalLocalPair c T y n.down) :
    IsDmConormalLocalPair c T' ((Mc c).val.map g.op y) ((Nc c).val.map g.op n).down := by
  have h1 := isDmConormalLocalPair_restrict c g y n.down h
  have h2 := etaleModuleRealization_map_down_eq c.source.object.V c.source.U c.source.chart.hom
    c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) g n
  rw [h2]
  exact h1

/-- A related pair belongs to the graph. -/
theorem isDmConormalGraph_of_pair (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : (Mc c).val.obj (op T)) (n : (Nc c).val.obj (op T))
    (h : IsDmConormalLocalPair c T y n.down) :
    IsDmConormalGraph c T y n :=
  isDmConormalGraph_of_pairs c T y n ⟨⊤, GrothendieckTopology.top_mem _ _,
    fun _ g _ => isDmConormalLocalPair_map c g y n h⟩

/-- The graph is stable under restriction. -/
theorem isDmConormalGraph_map (c : Chart) [IsClosedImmersion c.schemeMap] {T T' : c.site}
    (g : T' ⟶ T) (y : (Mc c).val.obj (op T)) (n : (Nc c).val.obj (op T))
    (h : IsDmConormalGraph c T y n) :
    IsDmConormalGraph c T' ((Mc c).val.map g.op y) ((Nc c).val.map g.op n) := by
  obtain ⟨S, hS, hp⟩ := (isDmConormalGraph_iff c T y n).mp h
  refine (isDmConormalGraph_iff c T' _ _).mpr
    ⟨S.pullback g, (schemeObjectSite _).pullback_stable g hS, fun U f hf => ?_⟩
  have hy : (Mc c).val.map f.op ((Mc c).val.map g.op y) = (Mc c).val.map (f ≫ g).op y :=
    (PresheafOfModules.map_comp_apply (Mc c).val g.op f.op y).symm
  have hn : (Nc c).val.map f.op ((Nc c).val.map g.op n) = (Nc c).val.map (f ≫ g).op n :=
    (PresheafOfModules.map_comp_apply (Nc c).val g.op f.op n).symm
  rw [hy, hn]
  exact hp (f ≫ g) hf

/-- Zero corresponds to zero. -/
theorem isDmConormalGraph_zero (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site) :
    IsDmConormalGraph (hF := hF) (hX := hX) c T 0 0 := by
  obtain ⟨S, hS, h⟩ := exists_isDmConormalLocalPair_zero (i := i) (hF := hF) (hX := hX) c T
  refine isDmConormalGraph_of_pairs c T 0 0 ⟨S, hS, fun T' g hg => ?_⟩
  have hy : (Mc c).val.map g.op 0 = 0 := map_zero _
  have hn : (Nc c).val.map g.op 0 = 0 := map_zero _
  rw [hy, hn]
  exact h g hg

/-- Related pairs have related sum, locally. -/
theorem exists_isDmConormalLocalPair_add_sections (c : Chart) [IsClosedImmersion c.schemeMap]
    (T : c.site) (y₁ y₂ : (Mc c).val.obj (op T)) (n₁ n₂ : (Nc c).val.obj (op T))
    (h₁ : IsDmConormalLocalPair c T y₁ n₁.down) (h₂ : IsDmConormalLocalPair c T y₂ n₂.down) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        IsDmConormalRelated c T' ((Mc c).val.map g.op (y₁ + y₂))
          ((Nc c).val.map g.op (n₁ + n₂)) := by
  obtain ⟨R, hR, hp⟩ := exists_isDmConormalLocalPair_add c T _ _ _ _ h₁ h₂
  refine ⟨R, hR, fun T' g hg => (isDmConormalRelated_iff c T' _ _).mpr ?_⟩
  have h2 := etaleModuleRealization_map_down_eq c.source.object.V c.source.U c.source.chart.hom
    c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) g (n₁ + n₂)
  rw [h2]
  exact hp g hg

/-- The graph is local. -/
theorem isDmConormalGraph_of_covering (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : (Mc c).val.obj (op T)) (n : (Nc c).val.obj (op T))
    {S : Sieve T} (hS : S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T)
    (h : ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
      IsDmConormalGraph c T' ((Mc c).val.map g.op y) ((Nc c).val.map g.op n)) :
    IsDmConormalGraph c T y n := by
  have k := fun ⦃T' : c.site⦄ (g : T' ⟶ T) (hg : S g) =>
    (isDmConormalGraph_iff c T' _ _).mp (h g hg)
  have key := sheafOfModules_locallyRelated_of_covering (Mc c) (Nc c)
    (IsDmConormalRelated c) y n hS k
  exact (isDmConormalGraph_iff c T y n).mpr key

/-- The graph is closed under sums. -/
theorem isDmConormalGraph_add (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y₁ y₂ : (Mc c).val.obj (op T)) (n₁ n₂ : (Nc c).val.obj (op T))
    (h₁ : IsDmConormalGraph c T y₁ n₁) (h₂ : IsDmConormalGraph c T y₂ n₂) :
    IsDmConormalGraph c T (y₁ + y₂) (n₁ + n₂) := by
  obtain ⟨S₁, hS₁, hp₁⟩ := (isDmConormalGraph_iff c T y₁ n₁).mp h₁
  obtain ⟨S₂, hS₂, hp₂⟩ := (isDmConormalGraph_iff c T y₂ n₂).mp h₂
  refine isDmConormalGraph_of_covering c T _ _ (S := S₁ ⊓ S₂)
    ((schemeObjectSite _).intersection_covering hS₁ hS₂) (fun T' g hg => ?_)
  have hy : (Mc c).val.map g.op (y₁ + y₂) =
      (Mc c).val.map g.op y₁ + (Mc c).val.map g.op y₂ := map_add _ _ _
  have hn : (Nc c).val.map g.op (n₁ + n₂) =
      (Nc c).val.map g.op n₁ + (Nc c).val.map g.op n₂ := map_add _ _ _
  rw [hy, hn]
  exact (isDmConormalGraph_iff c T' _ _).mpr
    (exists_isDmConormalLocalPair_add_sections c T' _ _ _ _
      ((isDmConormalRelated_iff c T' _ _).mp (hp₁ g hg.1))
      ((isDmConormalRelated_iff c T' _ _).mp (hp₂ g hg.2)))

/-- A related pair times a function of the chart is related, locally. -/
theorem exists_isDmConormalLocalPair_smul_sections (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site)
    (r : (chartRealizationStructureRingPresheaf
      (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj (op T))
    (y : (Mc c).val.obj (op T)) (n : (Nc c).val.obj (op T))
    (h : IsDmConormalLocalPair c T y n.down) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        IsDmConormalRelated c T' ((Mc c).val.map g.op (r • y))
          ((Nc c).val.map g.op (r • n)) := by
  let b : Γ(T.U, ⊤) := representedGlobalSectionsEvaluation T.U
    (globalFunctionsMap T.chart.inv.hom r)
  have hn : ((r • n).down : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj
        c.schemeMap.conormal.obj, ⊤)) =
      b • (show Γ((Scheme.Modules.pullback (dmChartMap c T)).obj
        c.schemeMap.conormal.obj, ⊤) from n.down) :=
    etaleModuleRealization_smul_down c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) T r n
  have hid : T.chart.hom.hom ≫ T.chart.inv.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom) T.chart.hom_inv_id
  have hr : globalFunctionsMap T.chart.hom.hom
      ((representedGlobalSectionsEvaluation T.U).symm b) = r := by
    rw [show (representedGlobalSectionsEvaluation T.U).symm b =
      globalFunctionsMap T.chart.inv.hom r from RingEquiv.symm_apply_apply _ _]
    exact (HodgeAtoms.Stack.globalFunctionsMap_comp_apply _ _ _).trans
      ((congrArg (fun φ => globalFunctionsMap φ r) hid).trans
        (HodgeAtoms.Stack.globalFunctionsMap_id_apply r))
  have hb : dmChartFunction (Z := F) ⟨c.inStack T, T.U, T.chart⟩ b =
      (toSheafify (etaleTopology F.toSchPseudofunctor)
        (structurePresheaf F.toSchPseudofunctor)).app (op (c.inStack T)) r := by
    rw [dmChartFunction_def]
    exact congrArg _ hr
  have hy : r • y = (show (Mc c).val.obj (op T) from
      (show (structureSheafCommRing F.toSchPseudofunctor).obj.obj (op (c.inStack T)) from
          dmChartFunction (Z := F) ⟨c.inStack T, T.U, T.chart⟩ b) •
        (show (dmConormalModule i hX hF).val.obj (op (c.inStack T)) from y)) := by
    refine (relativeChartRestriction_smul c.source.object (dmConormalModule i hX hF) T r
      y).trans ?_
    rw [hb]
    rfl
  obtain ⟨S, hS, hp⟩ := exists_isDmConormalLocalPair_smul c hi T b y n.down h
  refine ⟨S, hS, fun T' g hg => (isDmConormalRelated_iff c T' _ _).mpr ?_⟩
  have h2 := etaleModuleRealization_map_down_eq c.source.object.V c.source.U c.source.chart.hom
    c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) g (r • n)
  rw [h2, hn, hy]
  exact hp g hg

/-- The graph is closed under multiplication by functions. -/
theorem isDmConormalGraph_smul (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site)
    (r : (chartRealizationStructureRingPresheaf
      (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj (op T))
    (y : (Mc c).val.obj (op T)) (n : (Nc c).val.obj (op T))
    (h : IsDmConormalGraph c T y n) :
    IsDmConormalGraph c T (r • y) (r • n) := by
  obtain ⟨S, hS, hp⟩ := (isDmConormalGraph_iff c T y n).mp h
  refine isDmConormalGraph_of_covering c T _ _ (S := S) hS (fun T' g hg => ?_)
  have hy : (Mc c).val.map g.op (r • y) =
      ((chartRealizationStructureRingPresheaf
        (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).map g.op r) • (Mc c).val.map g.op y :=
    (Mc c).val.map_smul g.op r y
  have hn : (Nc c).val.map g.op (r • n) =
      ((chartRealizationStructureRingPresheaf
        (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).map g.op r) • (Nc c).val.map g.op n :=
    (Nc c).val.map_smul g.op r n
  rw [hy, hn]
  exact (isDmConormalGraph_iff c T' _ _).mpr
    (exists_isDmConormalLocalPair_smul_sections c hi T' _ _ _
      ((isDmConormalRelated_iff c T' _ _).mp (hp g hg)))

end HodgeAtoms
