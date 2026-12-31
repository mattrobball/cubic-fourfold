module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_sigma
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_value_infinity
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.zero_set_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.holomorphic_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_chern_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.contact_stage_chern
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.Topology.VectorBundle.RestrictScalars

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.invariant_divisor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_ideal_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.dual_linearization_exists
import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Set Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

/-- **Codimension-one finite Borel Gysin image of `1` as equivariant first Chern class.**
Let `f : D → W` be a `ℂˣ`-equivariant continuous map between complex manifolds of dimensions
`d` and `d + 1` with Borel stage complex manifold structures `hD` and `hW`, such that the
stage-two map is a holomorphic embedding. If `L` is an equivariant complex line bundle on `W`
with an invariant section `σ` vanishing precisely on the image of `f` and having holomorphic
coordinates with nonzero derivative at every zero, then the finite Borel complex Gysin
pushforward of `1` along `f` is the degree-two equivariant first Chern class of `L`. -/
theorem finiteBorelComplexGysin_one_eq_equivariantFirstChernClass
    {D W : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin (d + 1) → ℂ) W]
    (f : C(D, W)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hW : BorelStageComplexManifolds W (d + 1))
    (L : W → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : W), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : W) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : W) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (σ : ∀ y, L y) (hinv : ∀ (t : ℂˣ) (y : W), ρ t y (σ y) = σ (t • y))
    (hzero : ∀ y, σ y = 0 ↔ y ∈ range f)
    (hhol : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω
      (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet)
    (hreg : ∀ y₀, ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
      mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ)
        (fun z ↦ (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
    (hemb :
      letI := (hD 2).choose
      letI := (hD 2).choose_spec.choose
      letI := (hD 2).choose_spec.choose_spec.choose
      letI := (hW 2).choose
      letI := (hW 2).choose_spec.choose
      letI := (hW 2).choose_spec.choose_spec.choose
      IsSmoothEmbedding 𝓘(ℂ, Fin (d + 2) → ℂ) 𝓘(ℂ, Fin (d + 1 + 2) → ℂ) ω
        (borelApproximationMap f hf 2)) :
    finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hD hW 1 =
      DirectSum.lof ℂ ℕ (borelRingFamily W) 2 (equivariantFirstChernClass W L ρ h₁ hₘ hc) := by
  let := (hD 2).choose
  let := (hD 2).choose_spec.choose
  let := (hD 2).choose_spec.choose_spec.choose
  have := (hD 2).choose_spec.choose_spec.choose_spec.1
  let := (hW 2).choose
  let := (hW 2).choose_spec.choose
  let := (hW 2).choose_spec.choose_spec.choose
  have := (hW 2).choose_spec.choose_spec.choose_spec.1
  have : SecondCountableTopology (borelApproximation W 2) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (d + 1 + 2) → ℂ) (borelApproximation W 2)
  let Z := borelAssociatedLineBundle W L ρ h₁ hₘ hc 2
  obtain ⟨κ, hκ, hκc, hκr, hκ0⟩ := exists_stage_coordinates L ρ h₁ hₘ hc 2 σ hinv hhol hreg
    ((hW 2).choose_spec.choose_spec.choose_spec.2)
  have hZ : Z.IsContMDiff 𝓘(ℂ, Fin (d + 1 + 2) → ℂ) ω :=
    isContMDiff_of_section_coordinates Z κ hκ hκc hκr
  obtain ⟨τ, hτ, hτ0, hτr⟩ := exists_section_of_coordinates Z κ hκ hκc hκr
  have hrange (q : borelApproximation W 2) :
      τ q = 0 ↔ q ∈ range (borelApproximationMap f hf 2) := by
    induction q using TauCeti.BalancedProduct.ind with
    | _ e y =>
      refine (hτ0 _ _ (Z.mem_baseSet_at _)).trans ((hκ0 _ e y (Z.mem_baseSet_at _)).trans
        ((hzero y).trans ⟨?_, ?_⟩))
      · rintro ⟨x, rfl⟩
        exact ⟨(TauCeti.BalancedProduct.mk ℂˣ e x : borelApproximation D 2),
          borelApproximationMap_mk f hf 2 e x⟩
      · rintro ⟨q', hq'⟩
        induction q' using TauCeti.BalancedProduct.ind with
        | _ e' x =>
          have h := (borelApproximationMap_mk f hf 2 e' x).symm.trans hq'
          obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
          have h2 : t • y = f x := congrArg Prod.snd ht
          refine ⟨t⁻¹ • x, ?_⟩
          rw [hf, ← h2, inv_smul_smul]
  have : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  have hgysin := gysin_one_eq_firstChernClass_of_section (d + 2) (borelApproximation D 2)
    (borelApproximation W 2) Z.Fiber (borelApproximationMap f hf 2).hom hemb τ hτ hrange hτr
  have hchern := singularCohomologyMap_stage_firstChernClass L ρ h₁ hₘ hc 2 le_rfl
    (d := d + 1 + 2)
  rw [finiteModelInclusion_self, TopCat.singularCohomologyMap_id] at hchern
  have hcomp0 : DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
        (1 : BorelCohomologyRing D ℂ) =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (borelApproximation D 0)) := rfl
  have hunit : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 2 (by omega)).symm
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
          (1 : BorelCohomologyRing D ℂ)) =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (borelApproximation D 2)) := by
    apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 2 (by omega)).injective
    exact (LinearEquiv.apply_symm_apply _ _).trans
      (hcomp0.trans
        ((TauCeti.singularCohomologyMap_singularCohomologyZeroOne _).symm.trans
          (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) D 0 2 (by omega) _).symm))
  rw [finiteBorelComplexGysin_one_apply_of_stage d f hf hD hW 2 (by omega), hunit,
    DirectSum.lof_eq_of]
  exact congrArg (DirectSum.of (borelRingFamily W) 2) (hgysin.trans hchern)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- A linearization of the divisor bundle dual to the invariant ideal inclusion. -/
abbrev ContactCartierLinearization {B Y : Scheme} {G : Over B} [GrpObj G]
    (f : Y ⟶ B) (act : ModObj G (Over.mk f))
    (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier)
    (linD : @CoherentLinearizationGeneral B G inferInstance Y f act hI.toInvertibleSheaf.dual.obj) : Prop :=
  letI := act
  let a := (ModObj.smul (M := G) (X := Over.mk f)).left
  let q := (snd G (Over.mk f)).left
  let L := hI.toInvertibleSheaf
  let i : L.obj ⟶ 𝟙_ Y.Modules := eqToHom hI.toInvertibleSheaf_obj ≫ I.sheafι
  let dualAt (b : (G ⊗ Over.mk f).left ⟶ Y) :=
    (Scheme.Modules.pullback b).map (eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L)) ≫
      ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ Y.Modules) ≫
      (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
        (Scheme.Modules.pullbackObjUnitIso b).hom
  I.comap a = I.comap q ∧
    ∃ linI : CoherentLinearizationGeneral (G := G) f L.obj,
      linI.pullbackIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom =
        (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom ∧
      dualAt a ≫ (MonoidalClosed.pre linI.pullbackIso.inv).app (𝟙_ (G ⊗ Over.mk f).left.Modules) =
        linD.pullbackIso.hom ≫ dualAt q

/-- The Gysin representative retains the ideal inclusion and duality equations. -/
theorem masterInfinity_contact_gysin
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let W := masterEquivariantTarget X I
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let Dinf : W.over.left.IdealSheafData := g.infinityComponent.left.ker
    let H := masterBorelSupportCharts X.over I r hr hcodim g
    let d := H.choose
    let smooth := H.choose_spec.choose_spec.choose_spec.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI : SmoothOfRelativeDimension (d + r + 1) W.over.hom :=
      smooth.choose_spec.choose_spec.choose_spec.choose
    let hW : BorelStageComplexManifolds (ComplexPoint W.over) (d + r + 1) :=
      smooth.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    ∃ (hI : Dinf.IsEffectiveCartier)
      (linD : @CoherentLinearizationGeneral S (Grp.X T) inferInstance W.over.left W.over.hom
        g.action hI.toInvertibleSheaf.dual.obj)
      (A : AnalyticLineLinearization W.over.hom g.action hI.toInvertibleSheaf.dual linD)
      (σ : ∀ y, (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber y),
      ContactCartierLinearization W.over.hom g.action Dinf hI linD ∧
      (∀ (t : ℂˣ) (y : ComplexPoint W.over), A.lift t y (σ y) = σ (t • y)) ∧
      (∀ y, σ y = 0 ↔ y ∈ range (Point.map g.infinityComponent)) ∧
      (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1 1 =
        DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint W.over)) 2
          (equivariantFirstChernClass (ComplexPoint W.over)
            (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous) ∧
      ∀ (s : ℕ), 2 ≤ s →
        letI := (hW s).choose
        letI := (hW s).choose_spec.choose
        letI := (hW s).choose_spec.choose_spec.choose
        letI := (hW s).choose_spec.choose_spec.choose_spec.1
        haveI : SecondCountableTopology (borelApproximation (ComplexPoint W.over) s) :=
          ChartedSpace.secondCountable_of_sigmaCompact
            (Fin (d + r + 1 + s) → ℂ) (borelApproximation (ComplexPoint W.over) s)
        ∃ hhol : (borelAssociatedLineBundle (ComplexPoint W.over)
            (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous s).IsContMDiff
            𝓘(ℂ, Fin (d + r + 1 + s) → ℂ) ω,
          letI := hhol
          borelStageRestriction (ComplexPoint W.over) s
              ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1 1) =
            DirectSum.lof ℂ ℕ (borelStageFamily (ComplexPoint W.over) s) 2
              (complexIntegralClass (borelApproximation (ComplexPoint W.over) s) 2
                (integralFirstChernClass (d + r + 1 + s)
                  (borelApproximation (ComplexPoint W.over) s)
                  (borelAssociatedLineBundle (ComplexPoint W.over)
                    (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
                      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                        hI.toInvertibleSheaf.dual.obj)).Fiber
                    A.lift A.lift_one A.lift_mul A.lift_continuous s).Fiber)) := by
  have : IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let W := masterBlowup X.over I
  let : ModObj (Grp.X T) W := g.action
  let : ModObj (Grp.X T) (Over.mk W.hom) := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  have : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let Dinf : W.left.IdealSheafData := g.infinityComponent.left.ker
  let H := masterBorelSupportCharts X.over I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  have := smooth.choose
  have := smooth.choose_spec.choose
  have := smooth.choose_spec.choose_spec.choose
  have := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hX := hCharts.1
  have hW : BorelStageComplexManifolds (ComplexPoint W) (d + r + 1) := hCharts.2.2.2
  have hsmoothW : SmoothOfRelativeDimension (d + r + 1) W.hom :=
    smooth.choose_spec.choose_spec.choose_spec.choose
  have : SmoothOfRelativeDimension (d + r + 1) (Over.mk W.hom).hom := hsmoothW
  have : IsClosedImmersion g.infinityComponent.left := by
    obtain ⟨⟨hcl, -⟩, -, -⟩ := seidelMasterFixedNormalData X.over I r hr hcodim g
    exact hcl
  have hI : Dinf.IsEffectiveCartier := by
    let α : W ≅ Wbl[X.over, I] := masterBlowupIso X.over I
    have hwbl : SmoothOfRelativeDimension (d + r + 1) Wbl[X.over, I].hom := by
      have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r + 1)) :=
        @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
      have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r + 1)) :=
        hloc.toRespects
      have h1 : α.inv.left ≫ W.hom = Wbl[X.over, I].hom := Over.w α.inv
      rw [← h1]
      exact (MorphismProperty.cancel_left_of_respectsIso
        (@SmoothOfRelativeDimension (d + r + 1)) α.inv.left W.hom).2 hsmoothW
    have hker : Dinf = (((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
        (C[X.over, I].blowUpπ ≫ (snd X.over Pline).left)).comap
        (eqToHom (masterBlowup_left X.over I)) := by
      dsimp only [Dinf]
      rw [← blowupInfinityDivisor_eq_comap_snd X.over I
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g,
        Scheme.Hom.comap_ker_comp_of_isClosedImmersion g.infinityComponent.left
          (eqToHom (masterBlowup_left X.over I))]
    rw [hker]
    exact (infinityDivisor_isEffectiveCartier X.over I r hr hcodim g (d + r)).comap
      (eqToHom (masterBlowup_left X.over I))
  have hker_eq : Dinf.subschemeι.ker = g.infinityComponent.left.ker :=
    Scheme.IdealSheafData.ker_subschemeι Dinf
  have : IsIso (IsClosedImmersion.lift Dinf.subschemeι g.infinityComponent.left hker_eq.le) :=
    IsClosedImmersion.isIso_lift _ _ hker_eq
  let e : Dinf.subscheme ≅ X.over.left :=
    (asIso (IsClosedImmersion.lift Dinf.subschemeι g.infinityComponent.left hker_eq.le)).symm
  have he_fac : e.hom ≫ g.infinityComponent.left = Dinf.subschemeι := by
    have hfac : e.inv ≫ Dinf.subschemeι = g.infinityComponent.left :=
      IsClosedImmersion.lift_fac Dinf.subschemeι g.infinityComponent.left hker_eq.le
    rw [← hfac, ← Category.assoc, e.hom_inv_id, Category.id_comp]
  have hsub : SmoothOfRelativeDimension (d + r) (Dinf.subschemeι ≫ (Over.mk W.hom).hom) := by
    have hres : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r)) := hres.toRespects
    have hcomp : Dinf.subschemeι ≫ (Over.mk W.hom).hom = e.hom ≫ X.over.hom :=
      (congrArg (· ≫ W.hom) he_fac.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (Over.w g.infinityComponent)))
    rw [hcomp]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (d + r)) e.hom X.over.hom).2 inferInstance
  have hinv : Dinf.comap (ModObj.smul (M := Grp.X T) (X := Over.mk W.hom)).left =
      Dinf.comap (snd (Grp.X T) (Over.mk W.hom)).left := by
    let : ModObj (Grp.X T) X.over := ModObj.trivialAction (Grp.X T) X.over
    obtain ⟨⟨-, hmodinf, -⟩, -, -⟩ := seidelMasterFixedNormalData X.over I r hr hcodim g
    have := hmodinf
    obtain ⟨hq, ha, -⟩ := equivariantActionSquares (G := Grp.X T) g.infinityComponent
    exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback g.infinityComponent.left ha).symm.trans
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback g.infinityComponent.left hq)
  have : Smooth W.hom := SmoothOfRelativeDimension.smooth (d + r + 1) W.hom
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian W.hom
  obtain ⟨linI, hincl⟩ := @invariantCartierIdealLinearization_compat S W.left (Grp.X T)
    inferInstance inferInstance inferInstance W.hom g.action Dinf hI hinv
  obtain ⟨linD, hdual⟩ := @dualLinearization_exists S (Grp.X T) inferInstance W.left W.hom
    g.action inferInstance hI.toInvertibleSheaf linI
  obtain ⟨A⟩ := analyticLineLinearization_nonempty W.hom g.action hI.toInvertibleSheaf.dual linD
  obtain ⟨σ, hinvσ, hzeroσ, hcoordσ⟩ := exists_invariant_divisorSection W.hom (d + r + 1)
    (d + r) g.action Dinf hI linI hincl linD hdual A
  have hzero' : ∀ y : ComplexPoint W,
      σ y = 0 ↔ y ∈ range (Point.map g.infinityComponent) := fun y =>
    (hzeroσ y).trans (infinity_zero_set_iff Dinf g.infinityComponent e he_fac y)
  have hiota : ∀ (t : ℂˣ) (y : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • y) =
        t • Point.continuousMap g.infinityComponent y :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + r) → ℂ) 𝓘(ℂ, Fin (d + r + 1) → ℂ) ω
      (Point.continuousMap g.infinityComponent) :=
    closedImmersion_complexPoint_isSmoothEmbedding g.infinityComponent (d + r + 1) (d + r)
  have hemb2 := borelApproximationMap_isSmoothEmbedding_stage
    (Point.continuousMap g.infinityComponent) hiota hfemb hX hW 2
  have hGysinEq : (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1 1 =
      DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint W)) 2
        (equivariantFirstChernClass (ComplexPoint W)
          (topologicalLineBundleOnPoints W hI.toInvertibleSheaf.dual.obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
              hI.toInvertibleSheaf.dual.obj)).Fiber
          A.lift A.lift_one A.lift_mul A.lift_continuous) := by
    rw [masterBorelSupportGysin_snd_fst_apply X.over I r hr hcodim g 1]
    exact finiteBorelComplexGysin_one_eq_equivariantFirstChernClass (d + r)
      (Point.continuousMap g.infinityComponent) hiota hX hW
      _ A.lift A.lift_one A.lift_mul A.lift_continuous σ hinvσ hzero'
      (fun y₀ => (hcoordσ y₀).1) (fun y₀ => (hcoordσ y₀).2) hemb2
  refine ⟨hI, linD, A, σ, ⟨hinv, linI, hincl, hdual⟩, hinvσ, hzero', hGysinEq, ?_⟩
  intro s hs
  let := (hW s).choose
  let := (hW s).choose_spec.choose
  let := (hW s).choose_spec.choose_spec.choose
  have := (hW s).choose_spec.choose_spec.choose_spec.1
  have : SecondCountableTopology (borelApproximation (ComplexPoint W) s) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (Fin (d + r + 1 + s) → ℂ) (borelApproximation (ComplexPoint W) s)
  obtain ⟨κ, hκ, hκc, hκr, -⟩ := exists_stage_coordinates
    (topologicalLineBundleOnPoints W hI.toInvertibleSheaf.dual.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        hI.toInvertibleSheaf.dual.obj)).Fiber
    A.lift A.lift_one A.lift_mul A.lift_continuous s σ hinvσ
    (fun y₀ => (hcoordσ y₀).1) (fun y₀ => (hcoordσ y₀).2)
    ((hW s).choose_spec.choose_spec.choose_spec.2)
  have hhol : (borelAssociatedLineBundle (ComplexPoint W)
      (topologicalLineBundleOnPoints W hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber
      A.lift A.lift_one A.lift_mul A.lift_continuous s).IsContMDiff
      𝓘(ℂ, Fin (d + r + 1 + s) → ℂ) ω :=
    isContMDiff_of_section_coordinates _ κ hκ hκc hκr
  refine ⟨hhol, ?_⟩
  rw [hGysinEq]
  exact borelStageRestriction_equivariantFirstChernClass
    (topologicalLineBundleOnPoints W hI.toInvertibleSheaf.dual.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        hI.toInvertibleSheaf.dual.obj)).Fiber
    A.lift A.lift_one A.lift_mul A.lift_continuous s hs (d := d + r + 1 + s)

/-- **Infinity Gysin class identification on the master target and all positive Borel stages.**
The infinity divisor `g.infinityComponent.left.ker` on the master equivariant target `W` is an
effective Cartier divisor whose dual line bundle `O_W(X_∞)` carries a torus linearization and an
invariant holomorphic regular section vanishing precisely on `X_∞`. Its equivariant first Chern
class equals the infinity support Gysin image `(masterBorelSupportGysin ...).2.1 1`, and at every
stage `s ≥ 2` the stage restriction `borelStageRestriction _ s E` equals the degree-two complex
first Chern class of the associated line bundle on the stage `E_s ×_T W(ℂ)`. -/
theorem masterInfinity_gysin_one_eq_equivariantFirstChernClass
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let W := masterEquivariantTarget X I
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let Dinf : W.over.left.IdealSheafData := g.infinityComponent.left.ker
    let H := masterBorelSupportCharts X.over I r hr hcodim g
    let d := H.choose
    let smooth := H.choose_spec.choose_spec.choose_spec.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI : SmoothOfRelativeDimension (d + r + 1) W.over.hom :=
      smooth.choose_spec.choose_spec.choose_spec.choose
    let hW : BorelStageComplexManifolds (ComplexPoint W.over) (d + r + 1) :=
      smooth.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    ∃ (hI : Dinf.IsEffectiveCartier)
      (linD : @CoherentLinearizationGeneral S (Grp.X T) inferInstance W.over.left W.over.hom
        g.action hI.toInvertibleSheaf.dual.obj)
      (A : AnalyticLineLinearization W.over.hom g.action hI.toInvertibleSheaf.dual linD)
      (σ : ∀ y, (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber y),
      (∀ (t : ℂˣ) (y : ComplexPoint W.over), A.lift t y (σ y) = σ (t • y)) ∧
      (∀ y, σ y = 0 ↔ y ∈ range (Point.map g.infinityComponent)) ∧
      (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1 1 =
        DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint W.over)) 2
          (equivariantFirstChernClass (ComplexPoint W.over)
            (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous) ∧
      ∀ (s : ℕ), 2 ≤ s →
        letI := (hW s).choose
        letI := (hW s).choose_spec.choose
        letI := (hW s).choose_spec.choose_spec.choose
        letI := (hW s).choose_spec.choose_spec.choose_spec.1
        haveI : SecondCountableTopology (borelApproximation (ComplexPoint W.over) s) :=
          ChartedSpace.secondCountable_of_sigmaCompact
            (Fin (d + r + 1 + s) → ℂ) (borelApproximation (ComplexPoint W.over) s)
        ∃ hhol : (borelAssociatedLineBundle (ComplexPoint W.over)
            (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous s).IsContMDiff
            𝓘(ℂ, Fin (d + r + 1 + s) → ℂ) ω,
          letI := hhol
          borelStageRestriction (ComplexPoint W.over) s
              ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1 1) =
            DirectSum.lof ℂ ℕ (borelStageFamily (ComplexPoint W.over) s) 2
              (complexIntegralClass (borelApproximation (ComplexPoint W.over) s) 2
                (integralFirstChernClass (d + r + 1 + s)
                  (borelApproximation (ComplexPoint W.over) s)
                  (borelAssociatedLineBundle (ComplexPoint W.over)
                    (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
                      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                        hI.toInvertibleSheaf.dual.obj)).Fiber
                    A.lift A.lift_one A.lift_mul A.lift_continuous s).Fiber)) := by
  obtain ⟨hI, linD, A, σ, _, h⟩ := masterInfinity_contact_gysin X I r hr hcodim g
  exact ⟨hI, linD, A, σ, h⟩

end HodgeAtoms
