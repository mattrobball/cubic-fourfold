module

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

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- For a closed immersion `F ⟶ X` of Deligne–Mumford stacks over `S`, every affine étale chart
of `F` has an étale cover by affine objects, each mapping to the source of a Cartesian chart over
an affine open of `S`. -/
private theorem exists_affine_cover_over_charts {S : Scheme.{u}} {F X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S)) (hX : IsDeligneMumford X)
    (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X) (hi : Stack.IsClosedImmersion i)
    (U : AffineEtaleChart F) :
    ∃ (n : ℕ) (W : ULift.{u} (Fin n) → AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (g : ∀ k, W k ⟶ U.object),
      Presieve.ofArrows W g ∈ etalePrecoverage F.toSchPseudofunctor U.object ∧
      ∀ k, IsAffineEtaleObject (W k) ∧
        ∃ (α : AffineBaseChart toBaseX) (c : RelativeDifferentialChart (f := i) (hX := hF)
          (hY := hX)), c.target = α.W ∧ IsDmCartesianChart c ∧
            Nonempty (W k ⟶ c.source.object) := by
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
  let W : ULift.{u} (Fin n) → AlgebraicSpaceEtaleObject F.toSchPseudofunctor :=
    fun k => (W' k.down).left
  let g : ∀ k : ULift.{u} (Fin n), W k ⟶ U.object := fun k => (j' k.down).left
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
  refine ⟨n, W, g, hCovMem, fun k => ⟨hW'aff k.down, ?_⟩⟩
  have hgS : Sv (g k) := (Sieve.overEquiv_symm_iff Sv (j' k.down)).mp (hj'S k.down)
  obtain ⟨⟨α, c, ht, hc⟩, hk⟩ := (Sieve.mem_ofObjects_iff _ _).mp hgS
  exact ⟨α, c, ht, hc, hk⟩

/-- Let `i : F ⟶ X` be a closed immersion of Deligne–Mumford stacks over a scheme `S`, compatible
with the maps to `S` up to a 2-cell, and let `d'` be the relative differential
`i^* Ω_{X/S} ⟶ Ω_{F/S}`. Then the conormal sequence `C_{F/X} ⟶ i^* Ω_{X/S} ⟶ Ω_{F/S} ⟶ 0`
is exact. -/
theorem dmConormal_differential_exact_right {S : Scheme.{u}} (X F : StackOver S)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X)
    (i : StackInGroupoids.Hom F.X X.X) (hi : Stack.IsClosedImmersion i)
    (cell : (i ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (hS : IsDeligneMumford (schemeStack S))
    (d' : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase) ⟶
      dmBaseDifferentials hF F.toBase)
    (hd' : DmRelativeDifferentialOnSections hS hX hS hF X.toBase F.toBase i d') :
    Epi d' ∧ ∃ w : dmConormalDifferential hF hX hS i X.toBase ≫ d' = 0,
      (ShortComplex.mk _ _ w).Exact := by
  refine rightExact_of_affine_etaleCover hF _ d' fun U => ?_
  obtain ⟨n, W, g, hcov, hW⟩ := exists_affine_cover_over_charts X.toBase hX hF i hi U
  refine ⟨_, W, g, hcov, fun k => ?_⟩
  obtain ⟨⟨U₁, hU₁, ⟨eW⟩⟩, ⟨R, jS, hjS, Wα, hWα, ov, hSα⟩, c, ht, hc, ⟨h⟩⟩ := hW k
  change c.target = Wα at ht
  subst ht
  have : IsClosedImmersion c.schemeMap :=
    (isClosedImmersion_dmCartesianChart (hF := hF) (hX := hX) hi).2 c hc
  obtain ⟨T, hT, ⟨e₁⟩⟩ := exists_iso_relativeChartSiteFunctor_obj hF c.source.object (W k) U₁ eW h
  have : IsAffine T.U := hT ▸ hU₁
  exact sections_exact_of_iso _ _ e₁ (dmConormalDifferential_exact_chart X F hX hF i hi
    (cell ≪≫ Bicategory.rightUnitor (B := SchPseudofunctor.{u}) F.toBase) d' hd' c hc jS hSα T)

end HodgeAtoms
