module
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restrict_chart_conormal_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_pullback_restrict_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_affine
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_terminal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_point_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_pullback_chart_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_chart_eval
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_restriction_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_local
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_pullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.IsDmConormalBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackComparison_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_pullback.basic_aux
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api

/-!
# The pullback of a conormal surjection presents the pullback of the map
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false


attribute [local irreducible] dualPullbackIsoOfIso conormalCartesianMap stackFiniteLocallyFree_trans
  Scheme.Modules.Hom.app Scheme.Modules.pullback
attribute [local instance] CategoryTheory.uliftCategory

/-- A presentation can be checked on affine refinements admitting a target comparison. -/
theorem conormalPresents_of_affine {F X P Z : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom P Z}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (g : StackInGroupoids.Hom Z X) (hi : Stack.IsClosedImmersion i) (hj : Stack.IsClosedImmersion j)
    {N : StackFiniteLocallyFreeModule P} {Q : StackConormalSurjection j N}
    {q : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶ dmConormalModule j hZ hP}
    (test : ∀
    (a : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (ha : IsDmCartesianChart a)
    (d : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ)) (hd : IsDmCartesianChart d)
    [IsAffine a.target.U] [IsAffine d.target.U] [hcl : AlgebraicGeometry.IsClosedImmersion d.schemeMap]
    (m : ((sectionPairFunctor g hX hZ).obj a.target.object).obj.obj (op d.target.object)),
    let φ : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace d.target.object.V) :=
      ofPresheafHom d.square.1.hom
    let y := schemePointObject (X := ofAlgSpace d.source.object.V) (T := d.source.U)
      (ofPresheafHom d.source.chart.inv.hom)
    let z := schemePointObject (X := ofAlgSpace d.target.object.V) (T := d.target.U)
      (ofPresheafHom d.target.chart.inv.hom)
    let x := (CoGrothendieck.map d.source.object.v).obj y
    let k := Functor.elementsMk d.source.object.V.obj (op d.source.U)
      (d.source.chart.inv.hom.app (op d.source.U) (𝟙 d.source.U))
    ∀ (e : (CoGrothendieck.map φ).obj y ⟶ z) (_ : e.base = d.schemeMap)
      (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (r : x ⟶ B.u) (t : (CoGrothendieck.map d.target.object.v).obj z ⟶ schemePointObject B.t)
      (_ : (CoGrothendieck.map j).map r ≫ B.arrow =
        (squareCellComponent d.source.object.v j φ d.target.object.v d.square.2.symm y ≫
          (CoGrothendieck.map d.target.object.v).map e) ≫ t)
      (sq : IsPullback d.schemeMap r.base t.base B.immersion),
      let N' := N
      let D := stackFiniteLocallyFree_dual N'
      let qb := (dualPullbackIsoOfIso r.base (N'.pullback B.u) (N'.pullback x)
        (stackFiniteLocallyFree_trans N' r)).inv ≫ (Scheme.Modules.pullback r.base).map (Q.map B hB) ≫
        @conormalCartesianMap B.u.base d.source.U B.T d.target.U B.immersion d.schemeMap
          r.base t.base B.closed hcl sq
      ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier d.source.object))
        (τ : Γ(d.schemeMap.ker.sheaf, ⊤))
        (w : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op d.source.object)),
        qb.app ⊤ (s.1 k) = Scheme.Modules.Hom.app d.schemeMap.conormalObjIsoPullbackKer.inv ⊤
          (d.schemeMap.pullbackSections d.schemeMap.ker.sheaf ⊤ τ) →
        dmConormalKernelInclusion j hZ hP d.source.object w =
          dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP d.square)
            (dmChartFunction d.target (d.schemeMap.ker.sheafι.app ⊤ τ)) →
        q.val.app (op d.source.object)
          (stackFiniteLocallyFree_toEtaleSection D (op d.source.object) s) =
            dmConormalClass j hZ hP d.source.object w) :
    ConormalSurjectionPresents Q q := by
  apply (conormalSurjectionPresents_iff_pullback Q q).mpr
  intro c hc hcl φ y k z x e he B hB a b hab sq D E qc I s l σ w hs hqc hw
  refine conormalPresents_local (hF := hF) (hX := hX) g hi hj c hc (dmConormalModule j hZ hP) _ _ ?_
  intro A hA ia d hd id' m r v hv hpair
  have hdc : AlgebraicGeometry.IsClosedImmersion d.schemeMap :=
    (isClosedImmersion_dmCartesianChart hj).2 d hd
  have : AlgebraicGeometry.IsClosedImmersion B.immersion := B.closed
  refine (chartRestriction_point d.source c.source v).elim fun eu hue => ?_
  refine (chartRestriction_point d.target c.target r).elim fun et hte => ?_
  refine (etalePullbackSection_point j hP hZ d.source d.target d.square).elim fun ed hde => ?_
  have heu := hue.1
  have het := hte.1
  have hed := hde.1
  let ψ : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace d.target.object.V) :=
    ofPresheafHom d.square.1.hom
  let dy := schemePointObject (X := ofAlgSpace d.source.object.V) (T := d.source.U)
    (ofPresheafHom d.source.chart.inv.hom)
  let dr := squareCellComponent d.source.object.v j ψ d.target.object.v d.square.2.symm dy ≫
    (CoGrothendieck.map d.target.object.v).map ed
  let cr := squareCellComponent c.source.object.v j φ c.target.object.v c.square.2.symm y ≫
    (CoGrothendieck.map c.target.object.v).map e
  have hdr : dr.base = d.schemeMap := by
    change (squareCellComponent d.source.object.v j ψ d.target.object.v d.square.2.symm dy).base ≫ ed.base = _
    rw [squareCellComponent_base, Category.id_comp]
    exact hed
  have hcr : cr.base = c.schemeMap := by
    change (squareCellComponent c.source.object.v j φ c.target.object.v c.square.2.symm y).base ≫ e.base = _
    rw [squareCellComponent_base, Category.id_comp]
    exact he
  let u := (CoGrothendieck.ι P.toSchPseudofunctor d.source.U).map
    (v.α (op d.source.U) (d.source.chart.inv.hom.app (op d.source.U) (𝟙 d.source.U))).hom ≫
    (CoGrothendieck.map c.source.object.v).map eu
  let t := (CoGrothendieck.ι Z.toSchPseudofunctor d.target.U).map
    (r.α (op d.target.U) (d.target.chart.inv.hom.app (op d.target.U) (𝟙 d.target.U))).hom ≫
    (CoGrothendieck.map c.target.object.v).map et
  have hu : u.base = dmEtaleChartMap v := (Category.id_comp _).trans heu
  have ht : t.base = dmEtaleChartMap r := (Category.id_comp _).trans het
  have hcomm : (CoGrothendieck.map j).map u ≫ cr = dr ≫ t :=
    chartRestriction_point_square c d r v hpair dy eu et e ed (by
      erw [heu, he, hed, het]; exact hv)
  have sv : IsPullback d.schemeMap (dmEtaleChartMap v) (dmEtaleChartMap r) c.schemeMap := by
    have s₀ : IsPullback dr.base u.base t.base cr.base :=
      (isPullback_of_terminal_arrows cr (terminal_of_dmCartesianChart hj c hc cr hcr).2
        dr (terminal_of_dmCartesianChart hj d hd dr hdr).2 t u hcomm.symm).flip
    erw [hdr, hu, ht, hcr] at s₀
    exact s₀
  have sd : IsPullback d.schemeMap (u ≫ a).base (dmEtaleChartMap r ≫ b.base) B.immersion :=
    isPullback_congr_sides (sv.paste_vert sq) (congrArg (· ≫ a.base) hu.symm) rfl
  have htb : dmEtaleChartMap r ≫ b.base = (t ≫ b).base := congrArg (· ≫ b.base) ht.symm
  have sd' := isPullback_congr_sides sd rfl htb
  have hmap : conormalCartesianMap sd = conormalCartesianMap sd' := by
    congr 1
  have hcomp : (CoGrothendieck.map j).map (u ≫ a) ≫ B.arrow = dr ≫ t ≫ b := by
    have hab' : (CoGrothendieck.map j).map a ≫ B.arrow = cr ≫ b :=
      hab.trans (Category.assoc _ _ _).symm
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hab', ← Category.assoc, hcomm, Category.assoc]
  refine (restrict_chart_conormal_class c d r v hpair sv σ w hw).elim fun τ hvτ => ?_
  refine hvτ.elim fun w' hw' => ?_
  have hval := conormal_pullback_restrict_chart N Q c d r v u hu sv B hB a b sq sd s l σ
    (hue.2 D s) hs hqc
  rw [hmap] at hval
  refine Eq.trans (PresheafOfModules.naturality_apply q.val v.op _).symm ?_
  refine Eq.trans (congrArg (q.val.app _) (stackFiniteLocallyFree_toEtaleSection_naturality D v.op s).symm) ?_
  exact (test A hA d hd m ed hed B hB (u ≫ a) (t ≫ b) hcomp sd'
    ((stackFiniteLocallyFree_etalePresheaf D.carrier).map v.op s) τ w'
    (hval.trans hw'.1) hw'.2.1).trans hw'.2.2.symm

end HodgeAtoms
