module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_chart_over
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cartesian_chart_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import StacksFrontier.CategoryTheory.Sites.Modules.IdealSubsheafLocal

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Lift a target pair to a map of source charts retaining the full section pair. -/
theorem IsDmCartesianChart.exists_chart_pair_lift {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)} (hc : IsDmCartesianChart c)
    (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (s : ((sectionPairFunctor i hX hF).obj c.target.object).obj.obj (op V.object)) :
    ∃ t : V.object ⟶ c.source.object,
      ((sectionPairFunctor i hX hF).obj c.target.object).obj.map t.op c.square = s := by
  obtain ⟨v, α, β, hβ⟩ := exists_lift_of_withCell hc.isTwoCartesianWithCell
    (X := (ofAlgSpace V.object.V).toSchPseudofunctor) V.object.v (ofPresheafHom s.1.hom) s.2.symm
  obtain ⟨φ, rfl⟩ := Pseudofunctor.exists_eq_ofPresheafMap v
  let t : V.object ⟶ c.source.object := ⟨⟨φ⟩, α.symm⟩
  refine ⟨t, sectionPair_ext_of_points i hX hF c.target.object V.object _ _ ?_⟩
  rintro ⟨T₀⟩ ⟨⟨x₀⟩⟩
  let T : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨T₀⟩
  let x : (ofAlgSpace V.object.V).toSchPseudofunctor.obj T := ULift.up (Discrete.mk x₀)
  refine ⟨cellAt β.hom T x, ?_⟩
  have eq := hβ T x
  have h₁ := congrArg (fun m => cellAt m T x) s.2.inv_hom_id
  have h₂ := congrArg (fun m => cellAt m T ((Pseudofunctor.ofPresheafMap φ).app T |>.toFunctor.obj x))
    c.square.2.hom_inv_id
  have h₃ := eq_of_heq (sectionPairPresheaf_map_snd_hom_app i hX hF c.target.object t c.square T x)
  refine h₃.trans ?_
  have h₄ : (i.app T).toFunctor.map (cellAt α.hom T x) =
      cellAt c.square.2.inv T ((Pseudofunctor.ofPresheafMap φ).app T |>.toFunctor.obj x) ≫
        (c.target.object.v.app T).toFunctor.map (cellAt β.hom T x) ≫ cellAt s.2.hom T x := by
    erw [← Category.assoc, ← eq, Category.assoc]
    change _ = _ ≫ (cellAt s.2.inv T x ≫ cellAt s.2.hom T x)
    rw [show cellAt s.2.inv T x ≫ cellAt s.2.hom T x = 𝟙 _ from h₁, Category.comp_id]
  have hα : (t.α T.as x.down.as).inv = cellAt α.hom T x := by
    simp only [EtaleSiteHom.α, show t.iso = α.symm from rfl, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  erw [hα, h₄, ← Category.assoc]
  have hcan : cellAt c.square.2.hom T ((Pseudofunctor.ofPresheafMap φ).app T |>.toFunctor.obj x) ≫
      cellAt c.square.2.inv T ((Pseudofunctor.ofPresheafMap φ).app T |>.toFunctor.obj x) = 𝟙 _ := h₂
  erw [hcan, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- To compare sections on a Cartesian chart, it suffices to compare them
on affine refinements whose targets admit a map to an affine chart upstairs. -/
theorem conormalPresents_local {F X P Z : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom P Z}
    (g : StackInGroupoids.Hom Z X)
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (hi : Stack.IsClosedImmersion i) (hj : Stack.IsClosedImmersion j)
    (c : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ)) (hc : IsDmCartesianChart c)
    {R : Sheaf (etaleTopology P.toSchPseudofunctor) RingCat.{u+1}}
    (M : SheafOfModules.{u+1} R) (s t : M.val.obj (op c.source.object))
    (local_eq : ∀ (a : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)),
      IsDmCartesianChart a → IsAffine a.target.U →
      ∀ (d : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ)),
      IsDmCartesianChart d → IsAffine d.target.U →
      ((sectionPairFunctor g hX hZ).obj a.target.object).obj.obj (op d.target.object) →
      ∀ (r : d.target.object ⟶ c.target.object) (v : d.source.object ⟶ c.source.object),
      dmEtaleChartMap v ≫ c.schemeMap = d.schemeMap ≫ dmEtaleChartMap r →
      ((sectionPairFunctor j hZ hP).map r).hom.app (op d.source.object) d.square =
        ((sectionPairFunctor j hZ hP).obj c.target.object).obj.map v.op c.square →
      M.val.map v.op s = M.val.map v.op t) : s = t := by
  let S : Sieve c.source.object :=
    { arrows := fun _ v => M.val.map v.op s = M.val.map v.op t
      downward_closed := by
        intro A B v hv w
        simp only [op_comp, PresheafOfModules.map_comp_apply, hv] }
  have cover : S ∈ etaleTopology P.toSchPseudofunctor c.source.object := by
    apply etaleTopology_sieve_mem_of_pointSurj (fun _ v _ => etaleSiteHom_isEtale P hP v)
    intro z
    obtain ⟨x, hx⟩ := exists_schemePoint_eq c.source.U (Points.map c.source.chart.hom.hom z)
    obtain ⟨a, ha, ia, d, hd, id', m, r, v, y, h, hy⟩ :=
      exists_dmCartesianChart_over (hF := hF) (hX := hX) g hi hj c hc x
    obtain ⟨w, hw⟩ := hc.exists_chart_pair_lift d.source
      (((sectionPairFunctor j hZ hP).map r).hom.app (op d.source.object) d.square)
    have := (isClosedImmersion_dmCartesianChart (hF := hP) (hX := hZ) hj).2 c hc
    have hwv : dmEtaleChartMap w = dmEtaleChartMap v := by
      apply (cancel_mono c.schemeMap).mp
      exact (relativeChartMap_restrict j hP hZ w c.target c.square).symm.trans
        ((congrArg (relativeChartMap j hP hZ d.source c.target) hw).trans
          ((relativeChartMap_map j hP hZ d.source r d.square).trans h.symm))
    refine ⟨d.source.object, w, local_eq a ha ia d hd id' m r w
      ((congrArg (· ≫ c.schemeMap) hwv).trans h) hw.symm,
      Points.map d.source.chart.inv.hom (schemePoint d.source.U y), ?_⟩
    have e := schemePoint_map (dmEtaleChartMap w) y
    rw [yoneda_map_dmEtaleChartMap w, pointsMap_comp, pointsMap_comp, hwv, hy, hx] at e
    have inv : c.source.chart.hom.hom ≫ c.source.chart.inv.hom = 𝟙 _ :=
      congrArg (fun f => f.hom) c.source.chart.hom_inv_id
    apply_fun Points.map c.source.chart.inv.hom at e
    simpa only [← pointsMap_comp, Category.assoc, inv, Category.comp_id, pointsMap_id] using e
  exact ((Stacks.SheafOfModules.isSheaf_forget M) S cover).isSeparatedFor.ext
    (fun {_ _} h => h)

end HodgeAtoms
