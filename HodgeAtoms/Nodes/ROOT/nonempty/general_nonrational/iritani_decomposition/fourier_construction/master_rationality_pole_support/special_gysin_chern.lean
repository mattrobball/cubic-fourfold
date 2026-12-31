module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_gysin_chern
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_divisor
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_sigma
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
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

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The Gysin representative retains the ideal inclusion and duality equations. -/
theorem masterSpecial_contact_gysin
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
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let Dsp : W.over.left.IdealSheafData := g.special.left.ker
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
    ∃ (hI : Dsp.IsEffectiveCartier)
      (linD : @CoherentLinearizationGeneral S (Grp.X T) inferInstance W.over.left W.over.hom
        g.action hI.toInvertibleSheaf.dual.obj)
      (A : AnalyticLineLinearization W.over.hom g.action hI.toInvertibleSheaf.dual linD)
      (σ : ∀ y, (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber y),
      ContactCartierLinearization W.over.hom g.action Dsp hI linD ∧
      (∀ (t : ℂˣ) (y : ComplexPoint W.over), A.lift t y (σ y) = σ (t • y)) ∧
      (∀ y, σ y = 0 ↔ y ∈ range (Point.map g.special)) ∧
      (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).1 1 =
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
              ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).1 1) =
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
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  have : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let Dsp : W.left.IdealSheafData := g.special.left.ker
  let H := masterBorelSupportCharts X.over I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  have := smooth.choose
  have := smooth.choose_spec.choose
  have := smooth.choose_spec.choose_spec.choose
  have := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hX := hCharts.2.1
  have hW : BorelStageComplexManifolds (ComplexPoint W) (d + r + 1) := hCharts.2.2.2
  have hsmoothW : SmoothOfRelativeDimension (d + r + 1) W.hom :=
    smooth.choose_spec.choose_spec.choose_spec.choose
  have : SmoothOfRelativeDimension (d + r + 1) (Over.mk W.hom).hom := hsmoothW
  have : IsClosedImmersion g.special.left := by
    obtain ⟨-, -, hcl, -⟩ := seidelMasterFixedNormalData X.over I r hr hcodim g
    exact hcl
  have hd : SmoothOfRelativeDimension (d + r) (g.special.left ≫ W.hom) := by
    rw [show g.special.left ≫ W.hom = Bl[X.over,I].hom from Over.w g.special]
    exact smooth.choose_spec.choose
  have hI : Dsp.IsEffectiveCartier :=
    (isSmoothDivisor_ker_of_smoothOfRelativeDimension W.hom (d + r) g.special.left).2
  have hker_eq : Dsp.subschemeι.ker = g.special.left.ker :=
    Scheme.IdealSheafData.ker_subschemeι Dsp
  have : IsIso (IsClosedImmersion.lift Dsp.subschemeι g.special.left hker_eq.le) :=
    IsClosedImmersion.isIso_lift _ _ hker_eq
  let e : Dsp.subscheme ≅ I.blowUp :=
    (asIso (IsClosedImmersion.lift Dsp.subschemeι g.special.left hker_eq.le)).symm
  have he_fac : e.hom ≫ g.special.left = Dsp.subschemeι := by
    have hfac : e.inv ≫ Dsp.subschemeι = g.special.left :=
      IsClosedImmersion.lift_fac Dsp.subschemeι g.special.left hker_eq.le
    rw [← hfac, ← Category.assoc, e.hom_inv_id, Category.id_comp]
  have hsub : SmoothOfRelativeDimension (d + r) (Dsp.subschemeι ≫ (Over.mk W.hom).hom) := by
    have hres : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r)) := hres.toRespects
    have hcomp : Dsp.subschemeι ≫ (Over.mk W.hom).hom = e.hom ≫ Bl[X.over,I].hom :=
      (congrArg (· ≫ W.hom) he_fac.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (Over.w g.special)))
    rw [hcomp]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (d + r)) e.hom Bl[X.over,I].hom).2 inferInstance
  have hinv : Dsp.comap (ModObj.smul (M := Grp.X T) (X := Over.mk W.hom)).left =
      Dsp.comap (snd (Grp.X T) (Over.mk W.hom)).left := by
    let : ModObj (Grp.X T) Bl[X.over,I] := ModObj.trivialAction (Grp.X T) Bl[X.over,I]
    obtain ⟨-, -, -, hmodsp, -⟩ := seidelMasterFixedNormalData X.over I r hr hcodim g
    have := hmodsp
    obtain ⟨hq, ha, -⟩ := equivariantActionSquares (G := Grp.X T) g.special
    exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback g.special.left ha).symm.trans
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback g.special.left hq)
  have : Smooth W.hom := SmoothOfRelativeDimension.smooth (d + r + 1) W.hom
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian W.hom
  obtain ⟨linI, hincl⟩ := @invariantCartierIdealLinearization_compat S W.left (Grp.X T)
    inferInstance inferInstance inferInstance W.hom g.action Dsp hI hinv
  obtain ⟨linD, hdual⟩ := @dualLinearization_exists S (Grp.X T) inferInstance W.left W.hom
    g.action inferInstance hI.toInvertibleSheaf linI
  obtain ⟨A⟩ := analyticLineLinearization_nonempty W.hom g.action hI.toInvertibleSheaf.dual linD
  obtain ⟨σ, hinvσ, hzeroσ, hcoordσ⟩ := exists_invariant_divisorSection W.hom (d + r + 1)
    (d + r) g.action Dsp hI linI hincl linD hdual A
  have hzero' : ∀ y : ComplexPoint W,
      σ y = 0 ↔ y ∈ range (Point.map g.special) := fun y =>
    (hzeroσ y).trans (infinity_zero_set_iff Dsp g.special e he_fac y)
  have hiota : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X.over,I]),
      Point.continuousMap g.special (t • y) =
        t • Point.continuousMap g.special y :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  have hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + r) → ℂ) 𝓘(ℂ, Fin (d + r + 1) → ℂ) ω
      (Point.continuousMap g.special) :=
    closedImmersion_complexPoint_isSmoothEmbedding g.special (d + r + 1) (d + r)
  have hemb2 := borelApproximationMap_isSmoothEmbedding_stage
    (Point.continuousMap g.special) hiota hfemb hX hW 2
  have hGysinEq : (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).1 1 =
      DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint W)) 2
        (equivariantFirstChernClass (ComplexPoint W)
          (topologicalLineBundleOnPoints W hI.toInvertibleSheaf.dual.obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
              hI.toInvertibleSheaf.dual.obj)).Fiber
          A.lift A.lift_one A.lift_mul A.lift_continuous) := by
    rw [masterBorelSupportGysin_fst_apply X.over I r hr hcodim g 1]
    exact finiteBorelComplexGysin_one_eq_equivariantFirstChernClass (d + r)
      (Point.continuousMap g.special) hiota hX hW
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

/-- **Special Gysin class identification on the master target and all positive Borel stages.**
The special divisor `g.special.left.ker` on the master equivariant target `W` is an
effective Cartier divisor whose dual line bundle `O_W(X̃)` carries a torus linearization and an
invariant holomorphic regular section vanishing precisely on `X̃`. Its equivariant first Chern
class equals the special support Gysin image `(masterBorelSupportGysin ...).1 1`, and at every
stage `s ≥ 2` the stage restriction `borelStageRestriction _ s E` equals the degree-two complex
first Chern class of the associated line bundle on the stage `E_s ×_T W(ℂ)`. -/
theorem masterSpecial_gysin_one_eq_equivariantFirstChernClass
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
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let Dsp : W.over.left.IdealSheafData := g.special.left.ker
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
    ∃ (hI : Dsp.IsEffectiveCartier)
      (linD : @CoherentLinearizationGeneral S (Grp.X T) inferInstance W.over.left W.over.hom
        g.action hI.toInvertibleSheaf.dual.obj)
      (A : AnalyticLineLinearization W.over.hom g.action hI.toInvertibleSheaf.dual linD)
      (σ : ∀ y, (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber y),
      (∀ (t : ℂˣ) (y : ComplexPoint W.over), A.lift t y (σ y) = σ (t • y)) ∧
      (∀ y, σ y = 0 ↔ y ∈ range (Point.map g.special)) ∧
      (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).1 1 =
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
              ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).1 1) =
            DirectSum.lof ℂ ℕ (borelStageFamily (ComplexPoint W.over) s) 2
              (complexIntegralClass (borelApproximation (ComplexPoint W.over) s) 2
                (integralFirstChernClass (d + r + 1 + s)
                  (borelApproximation (ComplexPoint W.over) s)
                  (borelAssociatedLineBundle (ComplexPoint W.over)
                    (topologicalLineBundleOnPoints W.over hI.toInvertibleSheaf.dual.obj
                      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                        hI.toInvertibleSheaf.dual.obj)).Fiber
                    A.lift A.lift_one A.lift_mul A.lift_continuous s).Fiber)) := by
  obtain ⟨hI, linD, A, σ, _, h⟩ := masterSpecial_contact_gysin X I r hr hcodim g
  exact ⟨hI, linD, A, σ, h⟩

end HodgeAtoms
