module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading

import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.sourceDivisorTransform_solution
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.blowupDivisorTransform_solution
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.fourierChartFactors_string
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.chamber_rank
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.chart_face
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.unit_images
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.dressed_tangent
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.master_normalization
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.lattice
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.grading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import Mathlib.Tactic

import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- For every actual `X, Z, r, W` of the master data with `r ≥ 2`, in a
homogeneous equivariant frame `b` with `b one = 1`, there exist chart
factors `src, blw : FourierChartFactors _ _ J _ wt (bulk degree)` whose
primary and regular factors `t = src.primary`, `v_X = src.regular`,
`T = blw.primary` and `v_X̃ = blw.regular` are the actual
parameters: `t, T` are `z`-independent homogeneous of degree two and
`v_X, v_X̃` are homogeneous of degree zero (the `primary_degree` and
`regular_degree` fields of `FourierChartFactors`, with powers of `z` only
in the regular factors); the dressed series `f` is `M_W(θ)1`, i.e. the
equivariant fundamental solution of `W` applied to the unit input `p`
(`MasterFourierDressedSeries`, whose coefficients come from
`actualGeometricDescendantFundamentalCoefficients`); `bx, bt` are its
fixed-divisor discrete Fourier transforms `F_X, F_X̃`
(`FixedDivisorFourierImage` on each divisor); and
`OrdinaryFourierSolutionValue` says `bx = M_X(t) v_X` and
`bt = M_X̃(T) v_X̃` coefficientwise, with the ordinary Novikov exponents
`ex` of `masterFourierNovikovExponents` (the dual Kirwan extension) and
the ordinary fundamental solutions from the two-point descendant formula.
Multiplying the two transform identities by `z` gives
`F_X(zJ_W(θ)) = zM_X(t(θ))v_X(θ)` and
`F_X̃(zJ_W(θ)) = zM_X̃(T(θ))v_X̃(θ)`. At `θ = 0` (bulk monomial `0`), on
the exponents surviving reduction modulo the closed ideal generated by
the nonzero master Novikov monomials `Q_W^δ` and `𝔮⁻¹` resp. `𝔮`,
`t ≡ xS⁻¹` and `v_X ≡ 1`, resp. `T ≡ S` and `v_X̃ ≡ 1`: the lead
exponents `(0, ![1,0,-1]) = xS⁻¹` and `(0, ![0,0,1]) = S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.fixed_divisor_factorizations.actual_fourier_parameters"]
theorem actualFourierParameters (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∃ (src : FourierChartFactors (ComplexPoint X.over) _ J CX wt (bulk degree))
        (blw : FourierChartFactors (ComplexPoint Xt.over) _ J Ct wt (bulk degree)),
        (∃ (f : effectiveNumericalCurveClasses (W[X.over,I]).hom → (J →₀ ℕ) →
            LocalizedBorelLoopCohomology F ℂ)
          (bx : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
          (bt : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
          MasterFourierDressedSeries X I g N b degree
            (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f ∧
          let restriction := masterBorelRestrictionHom X.over I g
          FixedDivisorFourierImage FX
              (fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
              (0, ![-1, 0, 1]) true 0
            (masterNormalFactorX X.over) (fun d m => (restriction (f d m)).1) bx ∧
          (∃ exceptional : Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing Ft ℂ)),
            exceptional.val =
              LaurentPolynomial.C (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) ∧
            FixedDivisorFourierImage Ft
                (fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
                (0, ![0, 0, 1]) false exceptional
              (masterNormalFactorXt X.over I g) (fun d m => (restriction (f d m)).2.2) bt) ∧
          OrdinaryFourierSolutionValue X (bulk degree) ex.1 (fun _ => 1)
            src.primary src.regular bx ∧
          OrdinaryFourierSolutionValue Xt (bulk degree) ex.2.1 (fun _ => 1)
            blw.primary blw.regular bt) ∧
        (∀ l : Λ, (l ∈ CX ∧ l - (0, ![0, -1, 1]) ∉ CX ∧
            ∀ d ∈ QW, d ≠ 0 → l - d ∉ CX) →
          src.primary l 0 = (if l = (0, ![1, 0, -1]) then 1 else 0) ∧
          src.regular l 0 = (if l = 0 then 1 else 0)) ∧
        (∀ l : Λ, (l ∈ Ct ∧ l - (0, ![0, 1, -1]) ∉ Ct ∧
            ∀ d ∈ QW, d ≠ 0 → l - d ∉ Ct) →
          blw.primary l 0 = (if l = (0, ![0, 0, 1]) then 1 else 0) ∧
          blw.regular l 0 = (if l = 0 then 1 else 0)) := by
  classical
  refine fun b one degree hb hd => ?_
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let frame : MasterEquivariantFrame X I g N := ⟨b, degree, hd⟩
  obtain ⟨f, bx, bt, cz, hf, hJ, hi⟩ :=
    exists_masterEquivariantJFunction_with_images X I r hr codimension g frame one hb
  have htang := masterFourierDressedSeries_masterBorelTangentCoefficient X I g N
    b degree one hb hd _ f hf
  obtain ⟨⟨px, ax, vx, hpx, hmx, hzx, hsx, hcx⟩, ⟨pt, at', vt, hpt, hmt, hzt, hst, hct⟩⟩ :=
    masterFourierImages_divisorTransform X I r hr codimension g frame f hJ htang bx bt cz hi
  obtain ⟨qx, hx0, hxv, hx1, hx⟩ := sourceDivisorTransform_solution X I r hr codimension g
    frame f hJ htang px ax vx hpx hmx hzx hsx
  obtain ⟨qt, ht0, htv, ht1, ht⟩ := blowupDivisorTransform_solution X I r hr codimension g
    frame f hJ htang pt at' vt hpt hmt hzt hst
  rw [masterFourierImages_def] at hi
  obtain ⟨exc, hexc, hfx, hft, _⟩ := hi
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let bulk (a : Fin N ×ₗ ℕ) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let sx : N₁[X.over] × (Fin 3 → ℤ) := (0, ![1, 0, -1])
  let st : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, 0, 1])
  obtain ⟨w,hw,hw',t,htp,ht'⟩ := BlowupCoefficientRings.blowupInteriorDualWeights_exists
    ℂ X.over I r hr codimension _ g
  obtain ⟨cx,ct⟩ := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  have mx : sx ∈ lat.2.1.2.1 := by
    rw [show lat.2.1.2.1 = _ from cx]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl))
  have mt : st ∈ lat.2.1.2.2 := by
    rw [show lat.2.1.2.2 = _ from ct]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)
  let := smoothOfRelativeDimension_dim X
  have wx : lat.1.2.2.2 sx = 2 := by
    have e := equivariantCurveLattice_degree_apply X.over I r hr codimension _ g
      (TopologicalSpace.dim X.over.left) 0 ![1, 0, -1]
    rw [map_zero] at e
    exact e.trans (by norm_num)
  have wt : lat.1.2.2.2 st = 2 := by
    have e := equivariantCurveLattice_degree_apply X.over I r hr codimension _ g
      (TopologicalSpace.dim X.over.left) 0 ![0, 0, 1]
    rw [map_zero] at e
    exact e.trans (by norm_num)
  obtain ⟨⟨jX,hinX,hjX⟩,⟨jt,hint,hjt⟩⟩ :=
    masterFourierNovikovExponents_embeddings X I r hr codimension g
  obtain ⟨hmX,hmt,_⟩ := masterFourierNovikovExponents_mem_cones X I r hr codimension g
  have hamp : ∃ H : InvertibleSheaf X.over.left, IsAmple X.over.left H := by
    let : X.over.left.Over S := ⟨X.over.hom⟩
    let : IsGrothendieckProjective (X.over.left ↘ S) := projectiveToGrothendieckProjective X.over.hom
    exact projectiveHasAmpleInvertibleSheaf ℂ X.over.left
  obtain ⟨H,hH⟩ := hamp
  have hev := equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g
  obtain ⟨⟨rx,hrx⟩,⟨rt,hrt⟩⟩ := exists_divisorChamberRanks X I r hr codimension g
  obtain ⟨src, a0, av, a1, ha⟩ := fourierChartFactors_string X lat.2.1.2.1 lat.1.2.2.2
    bulk (one, 0) hev ex.1 hmX (fun a b h => Subtype.ext (hinX ((hjX a).symm.trans (h.trans (hjX b)))))
    ((hjX 0).trans (map_zero jX)) w hw (finite_curve_chamber_sublevel X.over H hH _ w hw')
    rx hrx sx mx wx qx hx0 hxv hx1 (fun l m z => (vx l m).coeff z) bx hx hcx
  obtain ⟨blw, b0, bv, b1, hb'⟩ := fourierChartFactors_string
    (smoothCenterBlowupVariety X I r hr codimension) lat.2.1.2.2 lat.1.2.2.2
    bulk (one, 0) hev ex.2.1 hmt (fun a b h => Subtype.ext (hint ((hjt a).symm.trans (h.trans (hjt b)))))
    ((hjt 0).trans (map_zero jt)) t htp (finite_curve_chamber_sublevel X.over H hH _ t ht')
    rt hrt st mt wt qt ht0 htv ht1 (fun l m z => (vt l m).coeff z) bt ht hct
  refine ⟨src, blw, ⟨f, bx, bt, hf, hfx, ⟨exc, hexc, hft⟩, ha, hb'⟩, ?_, ?_⟩
  · intro l hl
    obtain ⟨hp, hv⟩ := FourierChartFactors.normalized_on_face _ _ _ _ cx _ wx bulk src a0 av a1 l hl
    exact ⟨hp.trans (by split_ifs <;> rfl), hv.trans (by split_ifs <;> rfl)⟩
  · intro l hl
    obtain ⟨hp, hv⟩ := FourierChartFactors.normalized_on_face _ _ _ _ (ct.trans (sup_right_comm _ _ _))
      _ wt bulk blw b0 bv b1 l hl
    exact ⟨hp.trans (by split_ifs <;> rfl), hv.trans (by split_ifs <;> rfl)⟩

end HodgeAtoms
