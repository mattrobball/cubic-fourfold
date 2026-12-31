module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A section pair of a closed immersion into the target of a Cartesian chart factors, by an étale
map of chart schemes, through the source of the Cartesian chart. -/
theorem exists_dmCartesianChart_lift {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c)
    (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (b : ((sectionPairFunctor i hX hF).obj c.target.object).obj.obj (op V.object)) :
    ∃ t : V.U ⟶ c.source.U, Etale t ∧ t ≫ c.schemeMap = relativeChartMap i hF hX V c.target b := by
  have hcart := hc.isTwoCartesianWithCell
  have hpts := (isTwoCartesianWithCell_iff_points
    (A := ofAlgSpace c.source.object.V) (B := F) (C := ofAlgSpace c.target.object.V) (D := X)).1
    hcart
  have hsurj := hpts.2.2
  -- the universal point of the chart of `F`
  let w : V.object.V.obj.obj (op V.U) := V.chart.inv.hom.app (op V.U) (𝟙 V.U)
  let a : F.toSchPseudofunctor.obj ⟨op V.U⟩ :=
    (V.object.v.app ⟨op V.U⟩).toFunctor.obj (ULift.up (Discrete.mk w))
  let z : (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨op V.U⟩ :=
    ULift.up (Discrete.mk (b.1.hom.app (op V.U) w))
  let θ : (i.app ⟨op V.U⟩).toFunctor.obj a ⟶
      (c.target.object.v.app ⟨op V.U⟩).toFunctor.obj z :=
    (b.2.inv.as.app ⟨op V.U⟩).toNatTrans.app (ULift.up (Discrete.mk w))
  obtain ⟨x, f, g, -⟩ := hsurj ⟨op V.U⟩ a z θ
  have hg : c.square.1.hom.app (op V.U) x.down.as = b.1.hom.app (op V.U) w :=
    Discrete.eq_of_hom g
  let t : V.U ⟶ c.source.U := c.source.chart.hom.hom.app (op V.U) x.down.as
  have e0 : c.source.chart.hom.hom ≫ c.source.chart.inv.hom = 𝟙 _ :=
    congrArg InducedCategory.Hom.hom c.source.chart.hom_inv_id
  have hx : c.source.chart.inv.hom.app (op V.U) t = x.down.as :=
    congr($(e0).app (op V.U) x.down.as)
  refine ⟨t, ?_, ?_⟩
  · -- étaleness: the lift is a morphism over `F`
    let b₁ : (schemeStack c.source.U).toSchPseudofunctor ⟶ F.toSchPseudofunctor :=
      (ofPresheafHom c.source.chart.inv.hom).vcomp c.source.object.v
    let vV : (schemeStack V.U).toSchPseudofunctor ⟶ F.toSchPseudofunctor :=
      (ofPresheafHom V.chart.inv.hom).vcomp V.object.v
    have hb₁ : IsRepresentableWith (HoldsViaSome @Etale) b₁ :=
      compositionRepresentableEtale _ _
        (isRepresentableWithEtale_ofPresheafMap_iso c.source.chart.symm) c.source.object.isEtale
    have hvV : IsRepresentableWith (HoldsViaSome @Etale) vV :=
      compositionRepresentableEtale _ _
        (isRepresentableWithEtale_ofPresheafMap_iso V.chart.symm) V.object.isEtale
    have hf : IsIso f := (F.isGroupoid V.U).all_isIso f
    let l : (schemeStack V.U).toSchPseudofunctor ⟶ (schemeStack c.source.U).toSchPseudofunctor :=
      schemeStackMap t
    have hpt : (((l ≫ b₁)).app ⟨op V.U⟩).toFunctor.obj ⟨⟨𝟙 V.U⟩⟩ =
        (c.source.object.v.app ⟨op V.U⟩).toFunctor.obj x := by
      change (c.source.object.v.app ⟨op V.U⟩).toFunctor.obj (ULift.up (Discrete.mk
        (c.source.chart.inv.hom.app (op V.U) (𝟙 V.U ≫ t)))) = _
      rw [Category.id_comp, hx]
      rfl
    have iso : l ≫ b₁ ≅ vV :=
      strongTrans_iso_of_schemeStack (S := V.U) (Over.mk (𝟙 V.U)) (l ≫ b₁) vV
        (eqToIso hpt ≪≫ (@asIso _ _ _ _ f hf))
    have h := isRepresentableEtale_of_comp
      (A := (schemeStack V.U).toSchPseudofunctor) (B := (schemeStack c.source.U).toSchPseudofunctor)
      (H := F.toSchPseudofunctor) l b₁ hb₁ (isRepresentableWith_of_iso iso.symm hvV)
    exact etale_of_isRepresentableWith_etale_schemeStackMap t h
  · apply yoneda.map_injective
    apply yonedaEquiv.injective
    change (yoneda.map (t ≫ relativeChartMap i hF hX c.source c.target c.square)).app (op V.U)
        (𝟙 V.U) =
      (yoneda.map (relativeChartMap i hF hX V c.target b)).app (op V.U) (𝟙 V.U)
    rw [Functor.map_comp, relativeChartMap_yonedaMap, relativeChartMap_yonedaMap]
    change c.target.chart.hom.hom.app (op V.U) (c.square.1.hom.app (op V.U)
        (c.source.chart.inv.hom.app (op V.U) (𝟙 V.U ≫ t))) =
      c.target.chart.hom.hom.app (op V.U) (b.1.hom.app (op V.U) w)
    rw [Category.id_comp, hx, hg]

/-- A function killed by an étale morphism of schemes vanishes on the image. -/
theorem exists_opens_app_eq_zero_of_etale {Q S : Scheme.{u}} (f : Q ⟶ S) [Etale f]
    (s : Γ(S, ⊤)) (hs : f.appTop s = 0) :
    ∃ U : S.Opens, Set.range f = (U : Set S) ∧ U.ι.appTop s = 0 := by
  let U : S.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
  have hrange : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  let f₀ : Q ⟶ U := IsOpenImmersion.lift U.ι f hrange
  have hf₀ : f₀ ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : Etale (f₀ ≫ U.ι) := by
    rw [hf₀]
    infer_instance
  have : Etale f₀ := Etale.of_comp f₀ U.ι
  have : Surjective f₀ := by
    refine ⟨fun y => ?_⟩
    obtain ⟨q, hq⟩ : U.ι y ∈ Set.range f := by
      have h : U.ι y ∈ Set.range U.ι := ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι] at h
      exact h
    refine ⟨q, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hf₀, hq]
  refine ⟨U, rfl, ?_⟩
  apply Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective f₀
  rw [map_zero]
  change (U.ι.appTop ≫ f₀.appTop) s = 0
  rw [← Scheme.Hom.comp_appTop, hf₀]
  exact hs

end HodgeAtoms
