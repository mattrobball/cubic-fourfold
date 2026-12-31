module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_closure
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_sieve
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_ops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# Every section of the conormal realization is locally matched by a conormal class

A section of the conormal sheaf over an étale scheme of the source chart is locally a combination of
conormal sections of functions of the ideal on charts of the target, and each such generator is
matched by the class of the pulled-back function.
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

/-- Restriction on the big site along a morphism that is a composite is the composite of the two
restrictions. -/
theorem bigSectionsRestrict_of_comp_eq {S : Scheme.{u}} (M : S.Modules) {A B C : Over S}
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (e : f ≫ g = h)
    (s : Γ((Scheme.Modules.pullback C.hom).obj M, ⊤)) :
    Scheme.Modules.bigSectionsRestrict M h s =
      Scheme.Modules.bigSectionsRestrict M f (Scheme.Modules.bigSectionsRestrict M g s) := by
  subst e
  exact Scheme.Modules.bigSectionsRestrict_comp M f g s

/-- Restriction in the étale realization, along a morphism of the site whose map of chart schemes
factors in two steps, is restriction on the big site in the same two steps. -/
theorem etaleModuleRealization_map_down_eq_comp (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {T T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (f : T' ⟶ T) (m : (etaleModuleRealization X Z g N hN).val.obj (op T))
    {Y : Scheme.{u}} (j : Y ⟶ T.U) (k : T'.U ⟶ Y)
    (hk : k ≫ j = dmEtaleChartMap (Z := ofAlgSpace X) (W := T) (W' := T') f.hom)
    (hq : k ≫ j ≫ schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom g.hom)) :
    ((etaleModuleRealization X Z g N hN).val.map f.op m).down =
      (Scheme.Modules.bigSectionsRestrict N
        (Over.homMk
          (U := Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk (j ≫ schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))) k hq)
        (Scheme.Modules.bigSectionsRestrict N
          (Over.homMk
            (U := Over.mk (j ≫ schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (V := Over.mk (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))) j rfl)
          (show Γ((Scheme.Modules.pullback
            (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)
            from m.down)) :) := by
  exact (etaleModuleRealization_map_down_eq X Z g N hN f m).trans
    (bigSectionsRestrict_of_comp_eq N _ _ _ (Over.OverMorphism.ext hk) _)

/-- The conormal section of a section of the pulled-back ideal sheaf, along a lift of the source
chart into a chart of the target, is matched by a conormal class. -/
theorem exists_isDmConormalLocalPair_of_section (c : Chart) [IsClosedImmersion c.schemeMap]
    (T : c.site) (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T)
    (w : dmChartPairMap c T W a ≫ dmEtaleChartMap π = dmChartMap c T ≫ c.schemeMap)
    (s : Γ((Scheme.Modules.pullback (dmEtaleChartMap π)).obj c.schemeMap.ker.sheaf, ⊤)) :
    ∃ y : (dmConormalModule i hX hF).val.obj (op (c.inStack T)),
      IsDmConormalLocalPair c T y
        (cs(dmChartPairMap c T W a, dmEtaleChartMap π, dmChartMap c T, c.schemeMap, w) s) := by
  have hb : (dmChartPairMap c T W a).appTop (fb(W.U, dmEtaleChartMap π, c.schemeMap) s) = 0 := by
    refine appTop_eq_zero_of_mem_comap_ker c.schemeMap (dmEtaleChartMap π)
      (dmChartPairMap c T W a) (dmChartMap c T) w _ ?_
    have h := conormalFunction_eq_sheafι c.schemeMap (dmEtaleChartMap π) s
    exact h ▸ (c.schemeMap.ker.comap (dmEtaleChartMap π)).sheafι_app_mem ⊤ _
  obtain ⟨j, hj, hk⟩ := dmConormalKernelInclusion_spec i hX hF
  have h0 : (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op (c.inStack T))
      (dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
        (dmChartFunction W (fb(W.U, dmEtaleChartMap π, c.schemeMap) s))) = 0 := by
    rw [dmConormalPulledBackFunction_def]
    refine (dmStructureMap_chartFunction i hX hF ⟨c.inStack T, T.U, T.chart⟩ W a _).trans ?_
    rw [← dmChartPairMap_def c T W a, hb]
    obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv (Z := F) ⟨c.inStack T, T.U, T.chart⟩
    rw [hρ, map_zero]
  obtain ⟨x, hx⟩ := (hk (op (c.inStack T))).2.2 _ h0
  have hx' := (hj _ x).symm.trans hx
  exact ⟨dmConormalClass i hX hF _ x, (isDmConormalLocalPair_iff c T _ _).mpr
    ⟨W, π, a, s, x, ha, hx', rfl, fun _ => rfl⟩⟩

/-- Every function on the chart scheme of an étale scheme over the source chart is a scalar of the
chart-realization structure ring. -/
theorem exists_dmChartScalar (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (b : Γ(T.U, ⊤)) :
    ∃ r : (chartRealizationStructureRingPresheaf
        (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj
          (op T),
      ∀ m : (Nc c).val.obj (op T),
        ((r • m).down : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj
          c.schemeMap.conormal.obj, ⊤)) =
          b • (show Γ((Scheme.Modules.pullback (dmChartMap c T)).obj
            c.schemeMap.conormal.obj, ⊤) from m.down) := by
  have hid : T.chart.inv.hom ≫ T.chart.hom.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom) T.chart.inv_hom_id
  have h : globalFunctionsMap T.chart.inv.hom (globalFunctionsMap T.chart.hom.hom
      ((representedGlobalSectionsEvaluation T.U).symm b)) =
        (representedGlobalSectionsEvaluation T.U).symm b :=
    (HodgeAtoms.Stack.globalFunctionsMap_comp_apply _ _ _).trans
      ((congrArg (fun φ => globalFunctionsMap φ
        ((representedGlobalSectionsEvaluation T.U).symm b)) hid).trans
          (HodgeAtoms.Stack.globalFunctionsMap_id_apply _))
  refine ⟨globalFunctionsMap T.chart.hom.hom
    ((representedGlobalSectionsEvaluation T.U).symm b), fun m => ?_⟩
  refine (etaleModuleRealization_smul_down c.source.object.V c.source.U c.source.chart.hom
    c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) T _ m).trans ?_
  exact congrArg (fun z : Γ(T.U, ⊤) => z • (show Γ((Scheme.Modules.pullback (dmChartMap c T)).obj
    c.schemeMap.conormal.obj, ⊤) from m.down))
    ((congrArg (representedGlobalSectionsEvaluation T.U) h).trans (RingEquiv.apply_symm_apply _ _))

/-- Sections of the conormal sheaf that are matched by conormal classes are closed under linear
combinations over the functions of the étale scheme. -/
theorem exists_isDmConormalGraph_of_mem_span (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site)
    (G : Set Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤))
    (hG : ∀ z ∈ G, ∃ y : (Mc c).val.obj (op T),
      IsDmConormalGraph c T y (show (Nc c).val.obj (op T) from ULift.up z))
    (z : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤))
    (hz : z ∈ Submodule.span Γ(T.U, ⊤) G) :
    ∃ y : (Mc c).val.obj (op T),
      IsDmConormalGraph c T y (show (Nc c).val.obj (op T) from ULift.up z) := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact hG z hz
  | zero =>
    refine ⟨0, ?_⟩
    have h0 : (show (Nc c).val.obj (op T) from ULift.up
        (0 : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤))) = 0 :=
      ULift.down_injective rfl
    rw [h0]
    exact isDmConormalGraph_zero c T
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨y₁, h₁⟩ := h₁
    obtain ⟨y₂, h₂⟩ := h₂
    refine ⟨y₁ + y₂, ?_⟩
    have h0 : (show (Nc c).val.obj (op T) from ULift.up (z₁ + z₂)) =
        (show (Nc c).val.obj (op T) from ULift.up z₁) +
          (show (Nc c).val.obj (op T) from ULift.up z₂) :=
      ULift.down_injective rfl
    rw [h0]
    exact isDmConormalGraph_add c T _ _ _ _ h₁ h₂
  | smul b z _ h =>
    obtain ⟨y, h⟩ := h
    obtain ⟨r, hr⟩ := exists_dmChartScalar c T b
    refine ⟨r • y, ?_⟩
    have h0 : (show (Nc c).val.obj (op T) from ULift.up (b • z)) =
        r • (show (Nc c).val.obj (op T) from ULift.up z) :=
      ULift.down_injective (hr _).symm
    rw [h0]
    exact isDmConormalGraph_smul c hi T r y _ h

/-- Over an étale scheme of the source chart lying in an affine open that a lift sends into an affine
open of a chart of the target, the restriction of a section of the conormal realization is matched by
a conormal class. -/
theorem exists_isDmConormalGraph_conormal_on_open (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T)
    (n : (Nc c).val.obj (op T)) {T' : c.site} (g : T' ⟶ T) (O : W.U.Opens) (V : T.U.Opens)
    (hO : IsAffineOpen O) (hV : IsAffineOpen V) (hVO : V ≤ dmChartPairMap c T W a ⁻¹ᵁ O)
    (k : T'.U ⟶ V.toScheme)
    (hk : k ≫ V.ι =
      dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom) :
    ∃ y : (Mc c).val.obj (op T'), IsDmConormalGraph c T' y ((Nc c).val.map g.op n) := by
  have w := dmChartPairMap_comp_eq c T W π a ha
  obtain ⟨W', π', e, hπ', hlift⟩ := exists_dmChart_over hX W O.ι
  let v : c.inStack T' ⟶ c.inStack T := (relativeChartSiteFunctor c.source.object).map g
  let a₁ := ((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a
  have hv : dmEtaleChartMap (Z := F) (W := ⟨c.inStack T, T.U, T.chart⟩)
      (W' := ⟨c.inStack T', T'.U, T'.chart⟩) v =
        dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom := by
    rw [dmEtaleChartMap_def, dmEtaleChartMap_def]
    rfl
  have ha₁ : relativeChartMap i hF hX ⟨c.inStack T', T'.U, T'.chart⟩ W a₁ =
      (k ≫ V.ι) ≫ dmChartPairMap c T W a := by
    rw [hk, ← hv, dmChartPairMap_def]
    exact relativeChartMap_restrict i hF hX (V := ⟨c.inStack T, T.U, T.chart⟩)
      (V' := ⟨c.inStack T', T'.U, T'.chart⟩) v W a
  let f' : V.toScheme ⟶ O.toScheme := (dmChartPairMap c T W a).resLE O V hVO
  have hf' : f' ≫ O.ι = V.ι ≫ dmChartPairMap c T W a := Scheme.Hom.resLE_comp_ι _ _
  have ht : (k ≫ f') ≫ O.ι =
      relativeChartMap i hF hX ⟨c.inStack T', T'.U, T'.chart⟩ W a₁ := by
    rw [ha₁, Category.assoc, hf', Category.assoc]
  obtain ⟨a', ha'π, ha'map⟩ := hlift i hF ⟨c.inStack T', T'.U, T'.chart⟩ a₁ (k ≫ f') ht
  have ha'' : ((sectionPairFunctor i hX hF).map (π' ≫ π)).hom.app (op (c.inStack T')) a' =
      dmChartRestrictedSquare c T' := by
    rw [CategoryTheory.Functor.map_comp]
    change ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T'))
      (((sectionPairFunctor i hX hF).map π').hom.app (op (c.inStack T')) a') = _
    rw [ha'π]
    refine (NatTrans.naturality_apply
      ((sectionPairFunctor i hX hF).map π).hom v.op a).trans ?_
    rw [ha]
    exact dmChartRestrictedSquare_restrict c g
  have hρ : dmEtaleChartMap (π' ≫ π) = e.hom ≫ O.ι ≫ dmEtaleChartMap π := by
    rw [dmEtaleChartMap_comp, hπ', Category.assoc]
  have : IsAffine V.toScheme := hV
  have : IsAffine O.toScheme := hO
  have : IsAffine W'.U := IsAffine.of_isIso e.hom
  have wV : (f' ≫ e.inv) ≫ dmEtaleChartMap (π' ≫ π) =
      (V.ι ≫ dmChartMap c T) ≫ c.schemeMap := by
    rw [hρ, Category.assoc, e.inv_hom_id_assoc, ← Category.assoc, hf', Category.assoc, w,
      Category.assoc]
  have hq : k ≫ V.ι ≫ dmChartMap c T = dmChartMap c T' := by
    rw [← Category.assoc, hk]
    exact dmEtaleChartMap_comp_schemeChartToBase g
      (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)
  let resV := Scheme.Modules.bigSectionsRestrict c.schemeMap.conormal.obj
    (Over.homMk (U := Over.mk (V.ι ≫ dmChartMap c T)) (V := Over.mk (dmChartMap c T)) V.ι rfl)
  let resk := Scheme.Modules.bigSectionsRestrict c.schemeMap.conormal.obj
    (Over.homMk (U := Over.mk (dmChartMap c T')) (V := Over.mk (V.ι ≫ dmChartMap c T)) k hq)
  let m : Γ((Scheme.Modules.pullback (dmChartMap c T)).obj c.schemeMap.conormal.obj, ⊤) := n.down
  have hres : (((Nc c).val.map g.op n).down :
      Γ((Scheme.Modules.pullback (dmChartMap c T')).obj c.schemeMap.conormal.obj, ⊤)) =
        resk (resV m) :=
    etaleModuleRealization_map_down_eq_comp c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) g n V.ι k hk hq
  let G := Set.range
    (fun s : Γ((Scheme.Modules.pullback (dmEtaleChartMap (π' ≫ π))).obj
        c.schemeMap.ker.sheaf, ⊤) =>
      cs(f' ≫ e.inv, dmEtaleChartMap (π' ≫ π), V.ι ≫ dmChartMap c T, c.schemeMap, wV) s)
  have hmem : resV m ∈ Submodule.span Γ(V.toScheme, ⊤) G := by
    rw [span_conormalSection_eq_top]
    trivial
  have hmem' : resk (resV m) ∈ Submodule.span Γ(T'.U, ⊤) (resk '' G) :=
    (Submodule.span_le (p := (Submodule.span Γ(T'.U, ⊤) (resk '' G)).comap resk)).mpr
      (fun z hz => Submodule.subset_span (Set.mem_image_of_mem resk hz)) hmem
  have hgen : ∀ z ∈ resk '' G, ∃ y : (Mc c).val.obj (op T'),
      IsDmConormalGraph c T' y (show (Nc c).val.obj (op T') from ULift.up z) := by
    rintro z ⟨z₀, ⟨s, rfl⟩, rfl⟩
    have ht' : dmChartPairMap c T' W' a' = k ≫ f' ≫ e.inv := by
      rw [dmChartPairMap_def, ha'map, Category.assoc]
    have w' := dmChartPairMap_comp_eq c T' W' (π' ≫ π) a' ha''
    have hr := bigSectionsRestrict_conormalSection c.schemeMap (dmEtaleChartMap (π' ≫ π))
      (f' ≫ e.inv) (V.ι ≫ dmChartMap c T) wV k (dmChartMap c T') hq
      (dmChartPairMap c T' W' a') ht' w' s
    obtain ⟨y, hy⟩ := exists_isDmConormalLocalPair_of_section c T' W' (π' ≫ π) a' ha'' w' s
    exact ⟨y, isDmConormalGraph_of_pair c T' y _ (hr ▸ hy)⟩
  obtain ⟨y, hy⟩ := exists_isDmConormalGraph_of_mem_span c hi T' (resk '' G) hgen _ hmem'
  refine ⟨y, ?_⟩
  have h0 : (Nc c).val.map g.op n =
      (show (Nc c).val.obj (op T') from ULift.up (resk (resV m))) :=
    ULift.down_injective hres
  rw [h0]
  exact hy

/-- Over an étale scheme of the source chart with a lift into a chart of the target, every section of
the conormal realization is locally matched by a conormal class. -/
theorem exists_isDmConormalGraph_conormal_of_lift (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T)
    (n : (Nc c).val.obj (op T)) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        ∃ y : (Mc c).val.obj (op T'), IsDmConormalGraph c T' y ((Nc c).val.map g.op n) := by
  have hcov : ∀ x : T.U, ∃ (O : W.U.Opens) (V : T.U.Opens), IsAffineOpen O ∧ IsAffineOpen V ∧
      x ∈ V ∧ V ≤ dmChartPairMap c T W a ⁻¹ᵁ O := by
    intro x
    obtain ⟨O, hO, hxO, -⟩ := exists_isAffineOpen_mem_and_subset
      (show dmChartPairMap c T W a x ∈ (⊤ : W.U.Opens) from trivial)
    obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ dmChartPairMap c T W a ⁻¹ᵁ O from hxO)
    exact ⟨O, V, hO, hV, hxV, hVO⟩
  choose O V hO hV hxV hVO using hcov
  have hV' : TopologicalSpace.IsOpenCover V :=
    eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩
  obtain ⟨S, hS, hfac⟩ := exists_dmSite_sieve_of_openCover T (T.U.openCoverOfIsOpenCover V hV')
  refine ⟨S, hS, fun T' g hg => ?_⟩
  obtain ⟨(x : T.U), k, hk⟩ := hfac g hg
  change T'.U ⟶ (V x).toScheme at k
  change k ≫ (V x).ι =
    dmEtaleChartMap (Z := ofAlgSpace c.source.object.V) (W := T) (W' := T') g.hom at hk
  exact exists_isDmConormalGraph_conormal_on_open c hi T W π a ha n g (O x) (V x) (hO x) (hV x)
    (hVO x) k hk

/-- Every section of the conormal realization is locally matched by a conormal class. -/
theorem exists_isDmConormalGraph_conormal (c : Chart) [IsClosedImmersion c.schemeMap]
    (hi : Stack.IsClosedImmersion i) (T : c.site) (n : (Nc c).val.obj (op T)) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
      ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
        ∃ y : (Mc c).val.obj (op T'), IsDmConormalGraph c T' y ((Nc c).val.map g.op n) := by
  obtain ⟨S₀, hS₀, h₀⟩ := exists_dmChartSquare_lift (i := i) (hF := hF) (hX := hX) c T
  refine sheafOfModules_locally_of_covering (Nc c)
    (fun (U : c.site) (z : (Nc c).val.obj (op U)) =>
      ∃ y : (Mc c).val.obj (op U), IsDmConormalGraph c U y z) n hS₀ (fun T₁ g₁ hg₁ => ?_)
  obtain ⟨W, π, a, ha⟩ := h₀ g₁ hg₁
  exact exists_isDmConormalGraph_conormal_of_lift c hi T₁ W π a ha ((Nc c).val.map g₁.op n)

end HodgeAtoms
