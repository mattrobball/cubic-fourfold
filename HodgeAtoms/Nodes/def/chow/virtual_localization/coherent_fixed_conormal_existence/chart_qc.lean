module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.base_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.chart_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.relative_chart_qc
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_core

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Quasi-coherence of sheaves of modules passes along isomorphisms. -/
private theorem isQuasicoherent_congr {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}} [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u + 1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {M N : SheafOfModules.{u + 1} R} (e : M ≅ N) (h : M.IsQuasicoherent) : N.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent R).prop_of_iso e h

/-- Any chart equal to the underlying chart of an affine base chart is affine and has the same
factorization of its map to the base. -/
private theorem exists_over_of_eq {S : Scheme.{u}} {X : StackInGroupoids.{u}}
    {toBaseX : StackInGroupoids.Hom X (schemeStack S)} (α : AffineBaseChart toBaseX)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (h : W = α.W) :
    ∃ (_ : W.U.Over (Spec α.R)), IsAffine W.U ∧
      (W.U ↘ Spec α.R) ≫ α.jS = schemeChartToBase W toBaseX := by
  subst h
  exact ⟨α.ov, α.hAff, α.hS⟩

/-- Given a 2-Cartesian chart `c` of `i : F ⟶ X` and a section pair from an étale object `W`
of `F` to the target of `c`, there is a map from `W` to the source of `c` over `F`. -/
private theorem nonempty_hom_source_of_sectionPair
    {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c)
    (W : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (s : (sectionPairPresheaf i c.target.object hX hF).obj (op W)) :
    Nonempty (W ⟶ c.source.object) := by
  obtain ⟨sq, h1, h2, h3, _⟩ := hc.isTwoCartesianWithCell.exists_square
  exact nonempty_etaleHom_of_isTwoCartesian c.source.object W c.target.object
    ⟨sq, h1, h2, h3⟩ (ofPresheafHom s.1.hom) s.2.symm

/-- Both the conormal module `C_{F/X}` and the pulled-back differentials `i^* Ω_{X/S}` of a
closed immersion `i : F ⟶ X` of Deligne–Mumford stacks over `S` are quasi-coherent on `F_et`. -/
theorem dmConormal_and_pullbackDifferentials_isQuasicoherent
    {S : Scheme.{u}} {F X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    (i : StackInGroupoids.Hom F X) (hi : Stack.IsClosedImmersion i)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) :
    (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
      (dmConormalModule i hX hF) ∧
    (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
      ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)) := by
  let C := dmConormalModule i hX hF
  let Ω := dmBaseDifferentials hX toBaseX
  let I := AffineBaseChart toBaseX
  have hXcov : (etaleTopology X.toSchPseudofunctor).CoversTop (fun α : I => α.W.object) :=
    affineBaseCharts_coversTop toBaseX
  let c : I → RelativeDifferentialChart (f := i) (hX := hF) (hY := hX) := fun α =>
    ((isClosedImmersion_dmCartesianChart hi).1 α.W).choose
  have hc_tgt : ∀ α : I, (c α).target = α.W := fun α =>
    ((isClosedImmersion_dmCartesianChart hi).1 α.W).choose_spec.1
  have hc_cart : ∀ α : I, IsDmCartesianChart (c α) := fun α =>
    ((isClosedImmersion_dmCartesianChart hi).1 α.W).choose_spec.2
  have hc_ci : ∀ α : I, AlgebraicGeometry.IsClosedImmersion (c α).schemeMap := fun α =>
    (isClosedImmersion_dmCartesianChart hi).2 (c α) (hc_cart α)
  -- The sources `(c α).source.object` cover `F_et` via `etaleChartCoverCore`.
  have hFcov : (etaleTopology F.toSchPseudofunctor).CoversTop
      (fun α : I => (c α).source.object) := by
    obtain ⟨WF, hWFcov, hs⟩ := etaleChartCoverCore i hX hF (fun α : I => α.W.object) hXcov
    intro Z
    refine (etaleTopology F.toSchPseudofunctor).superset_covering ?_ (hWFcov Z)
    intro W' g hg
    rcases hg with ⟨α, ⟨h⟩⟩
    have s' : ((sectionPairFunctor i hX hF).obj (c α).target.object).obj.obj (op (WF α)) :=
      hc_tgt α ▸ (hs α).some
    obtain ⟨k⟩ := nonempty_hom_source_of_sectionPair (c α) (hc_cart α) (WF α) s'
    exact ⟨α, ⟨h ≫ k⟩⟩
  have hC_over : ∀ α : I, (C.over (c α).source.object).IsQuasicoherent := fun α => by
    have := hc_ci α
    obtain ⟨e, _, _⟩ := existsUnique_isDmConormalChartComparison hi (c α) (hc_cart α)
    have hR := etaleModuleRealization_isQuasicoherent (c α).source.object.V (c α).source.U
      (c α).source.chart.hom (c α).schemeMap.conormal.obj
      (conormalSheaf_isQuasicoherent (c α).schemeMap)
    exact isQuasicoherent_over_of_relativeChartRestriction hF (c α).source.object C
      (isQuasicoherent_congr e.symm hR)
  have hΩ_over : ∀ α : I,
      (((dmModulePullback i hX hF).obj Ω).over (c α).source.object).IsQuasicoherent := fun α => by
    have := hc_ci α
    obtain ⟨e, he, _⟩ := existsUnique_isDmConormalChartComparison hi (c α) (hc_cart α)
    have : IsOpenImmersion α.jS := α.hjS
    obtain ⟨ov, hAff, hS⟩ := exists_over_of_eq α (c α).target (hc_tgt α)
    letI := ov
    have := hAff
    obtain ⟨h, _, _⟩ := dmConormalDifferential_chart toBaseX hi (c α) (hc_cart α) α.jS hS e he
    have hR := etaleModuleRealization_isQuasicoherent (c α).source.object.V (c α).source.U
      (c α).source.chart.hom
      ((Scheme.Modules.pullback (c α).schemeMap).obj ((c α).target.U.relativeDifferentials α.R))
      (chartDifferentials_isQuasicoherent α.R (c α).schemeMap)
    exact isQuasicoherent_over_of_relativeChartRestriction hF (c α).source.object
      ((dmModulePullback i hX hF).obj Ω) (isQuasicoherent_congr h.symm hR)
  haveI := hC_over
  haveI := hΩ_over
  exact ⟨SheafOfModules.IsQuasicoherent.of_coversTop C (fun α : I => (c α).source.object) hFcov,
    SheafOfModules.IsQuasicoherent.of_coversTop ((dmModulePullback i hX hF).obj Ω)
      (fun α : I => (c α).source.object) hFcov⟩

end HodgeAtoms
