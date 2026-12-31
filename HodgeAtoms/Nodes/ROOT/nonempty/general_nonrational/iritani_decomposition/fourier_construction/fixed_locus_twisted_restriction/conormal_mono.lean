module
import StacksFrontier.AlgebraicGeometry.Crystalline.SheafComparison

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.affine_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.site_object
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.chart_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.base_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.chart_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_core
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_conormal_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_smooth
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The conormal differential is monic if the closed immersion is between
smooth complex schemes in Cartesian étale charts. -/
theorem bigJFixed_conormal_mono {F X : StackInGroupoids.{0}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S)) (hX : IsDeligneMumford X)
    (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X) (hi : Stack.IsClosedImmersion i)
    (hs : ∀ c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX),
      IsDmCartesianChart c → IsAffine c.target.U →
        Smooth (schemeChartToBase c.target toBaseX) ∧
        Smooth (c.schemeMap ≫ schemeChartToBase c.target toBaseX)) :
    Mono (dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX) := by
  constructor
  intro M a b eq
  apply affineEtale_moduleHom_ext hF
  intro U x
  let J := Σ α : AffineBaseChart toBaseX,
    { c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX) //
      c.target = α.W ∧ IsDmCartesianChart c }
  have hcov : (etaleTopology F.toSchPseudofunctor).CoversTop
      (fun a : J => a.2.val.source.object) := by
    obtain ⟨W, hw, hs⟩ := etaleChartCoverCore i hX hF
      (fun α : AffineBaseChart toBaseX => α.W.object) (affineBaseCharts_coversTop toBaseX)
    intro Z
    refine (etaleTopology F.toSchPseudofunctor).superset_covering ?_ (hw Z)
    rintro Y g ⟨α, ⟨b⟩⟩
    obtain ⟨c, ht, hc⟩ := (isClosedImmersion_dmCartesianChart (hF := hF) (hX := hX) hi).1 α.W
    have hs' : Nonempty ((sectionPairPresheaf i c.target.object hX hF).obj (op (W α))) := by
      rw [ht]
      exact hs α
    obtain ⟨s⟩ := hs'
    obtain ⟨sq, h1, h2, h3, _⟩ := hc.isTwoCartesianWithCell.exists_square
    obtain ⟨k⟩ := nonempty_etaleHom_of_isTwoCartesian (i := i) c.source.object (W α)
      c.target.object ⟨sq, h1, h2, h3⟩ (ofPresheafHom s.1.hom) s.2.symm
    exact ⟨⟨α, c, ht, hc⟩, ⟨b ≫ k⟩⟩
  let Ytop : Over U.object := Over.mk (𝟙 U.object)
  have hUaff : IsAffineEtaleObject U.object :=
    ⟨Spec U.A, inferInstance, ⟨U.chart ≪≫ AlgSpace.ofScheme.mapIso U.specIso⟩⟩
  let Sv : Sieve U.object := Sieve.ofObjects (fun α : J => α.2.val.source.object) U.object
  have hSv : Sv ∈ etaleTopology F.toSchPseudofunctor U.object := hcov U.object
  let Sv' : Sieve Ytop := (Sieve.overEquiv Ytop).symm Sv
  have hSv' : Sv' ∈ ((etaleTopology F.toSchPseudofunctor).over U.object) Ytop :=
    GrothendieckTopology.overEquiv_symm_mem_over
      (J := etaleTopology F.toSchPseudofunctor) Ytop Sv hSv
  obtain ⟨n, W', j', hcov', hW'aff, hj'S⟩ :=
    affineSlice_finiteAffineSubcover F hF U.object hUaff Sv' hSv'
  let W : ULift.{0} (Fin n) → AlgebraicSpaceEtaleObject F.toSchPseudofunctor :=
    fun k => (W' k.down).left
  let g : ∀ k : ULift.{0} (Fin n), W k ⟶ U.object := fun k => (j' k.down).left
  have hCovMem : Presieve.ofArrows W g ∈ etalePrecoverage F.toSchPseudofunctor U.object := by
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro W₀ f hf
      rcases hf with ⟨k⟩
      exact etaleSiteHom_isEtale F hF (g k)
    · have hSieve : Sieve.generate (Presieve.ofArrows (fun k : Fin n => (W' k).left)
          (fun k : Fin n => (j' k).left)) ∈ etaleTopology F.toSchPseudofunctor U.object := by
        have h1 := (GrothendieckTopology.mem_over_iff _ _).1 hcov'
        rwa [Sieve.overEquiv_ofArrows] at h1
      intro x
      obtain ⟨Z, f, hf, y, hy⟩ := etaleTopology_pointSurj_of_mem F hF hSieve x
      rcases hf with ⟨Wk, a, b, hb, rfl⟩
      rcases hb with ⟨k⟩
      refine ⟨W (ULift.up k), g (ULift.up k), Presieve.ofArrows.mk (ULift.up k),
        Points.map (EtaleSiteHom.φ a).hom y, ?_⟩
      have hcomp : (EtaleSiteHom.φ (a ≫ g (ULift.up k))).hom =
          (EtaleSiteHom.φ a).hom ≫ (EtaleSiteHom.φ (g (ULift.up k))).hom := rfl
      rw [← hy, hcomp]
      exact (pointsMap_comp (EtaleSiteHom.φ a).hom (EtaleSiteHom.φ (g (ULift.up k))).hom y).symm
  apply section_eq_of_etaleCover _ W g hCovMem
  intro k
  have hgS : Sv (g k) := (Sieve.overEquiv_symm_iff Sv (j' k.down)).mp (hj'S k.down)
  obtain ⟨⟨α,c,ht,hc⟩,⟨hk⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp hgS
  obtain ⟨U₁,_,⟨eW⟩⟩ := hW'aff k.down
  obtain ⟨T,_,⟨e⟩⟩ := exists_iso_relativeChartSiteFunctor_obj hF c.source.object (W k) U₁ eW hk
  have : IsClosedImmersion c.schemeMap :=
    (isClosedImmersion_dmCartesianChart (hF := hF) (hX := hX) hi).2 c hc
  have ha : IsAffine c.target.U := by
    rw [ht]
    cases α
    assumption
  obtain ⟨h₁,h₂⟩ := hs c hc ha
  let l := e.inv ≫ g k
  have happ := congrArg (fun f => f.val.app (op (c.inStack T)) (M.val.map l.op x)) eq
  have hab : a.val.app (op (c.inStack T)) (M.val.map l.op x) =
      b.val.app (op (c.inStack T)) (M.val.map l.op x) :=
    bigJFixed_etale_conormal_injective toBaseX hX hF i hi c hc T happ
  let C := dmConormalModule i hX hF
  apply (Stacks.PresheafOfModules.bijective_map_of_isIso C.val e.inv.op).1
  have h₁ := ConcreteCategory.congr_hom (a.val.naturality l.op) x
  have h₂ := ConcreteCategory.congr_hom (b.val.naturality l.op) x
  have h := h₁.symm.trans (hab.trans h₂)
  change C.val.map l.op (a.val.app (op U.object) x) = C.val.map l.op (b.val.app (op U.object) x) at h
  simpa only [l, op_comp, PresheafOfModules.map_comp_apply] using h

end HodgeAtoms
