module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.algebraic_bundle_chern_laurent_central
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.affine
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.affine
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.parameters

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Replace the terms of a finite sum over the solutions of a condition by equal ones. -/
private theorem finsum_ite_congr {D O : Type} [AddCommMonoid O] {p : D → Prop}
    {i₁ i₂ : DecidablePred p} {a b : D → O} {v : O} (h : ∀ d, a d = b d)
    (h₁ : (Function.support fun d => @ite O (p d) (i₁ d) (a d) 0).Finite ∧
      v = ∑ᶠ d, @ite O (p d) (i₁ d) (a d) 0) :
    (Function.support fun d => @ite O (p d) (i₂ d) (b d) 0).Finite ∧
      v = ∑ᶠ d, @ite O (p d) (i₂ d) (b d) 0 := by
  obtain rfl := funext h
  obtain rfl := Subsingleton.elim i₁ i₂
  exact h₁

/-- The Fourier images of a family multiplied by `θ z + P`, where the degree-two class `P` restricts
to `x + c λ` on each fixed component: on `X` and `X̃` the images are changed by the operator
`θ' z + x` (with `λ` replaced by its value `0`, respectively `[D]`), and on the center by the operator
`θ' z + x + c ((l + r/2) z + c₁(N)) / (r - 1)` together with `c λ_j` times the shift of the ramified
exponent. -/
@[blueprint "master_fourier_images_affine"]
theorem masterFourierImages_affine
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M M' : Type) :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let F := ComplexPoint W[X.over,I]
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    let restriction := masterBorelRestrictionHom X.over I g
    let dexcFt : OrdinaryCohomologyRing Ft ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
    let dexc : OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ := dexcFt
    let data := masterCenterNormalData X I r hr codimension
    let c₁ : OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ :=
      algebraicBundleChernClass data.1.over r data.2.2.2.2.2.2.1 ℂ
        ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
    ∀ (f : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      ∀ (σ : M' → M) (P : M' → LocalizedBorelLoopCohomology F ℂ) (θ : D → M' → ℂ)
        (θX θT θZ : Λ → M' → ℂ) (cX cZ cT : M' → ℂ)
        (xX : M' → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (xZ : M' → OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ)
        (xT : M' → OrdinaryCohomologyRing
          (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ),
        (∀ m, restriction (P m) =
          (embedOrdinaryToLocalized FX (xX m) + cX m • localizedLambda FX,
            embedOrdinaryToLocalized FZ (xZ m) + cZ m • localizedLambda FZ,
            embedOrdinaryToLocalized Ft (xT m) + cT m • localizedLambda Ft)) →
        (∀ m, LaurentPolynomial.C (xZ m) ∈ Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ))) →
        (∀ d (k : ℤ) m, θX (coord d + k • ((0, ![-1, 0, 1]) : Λ)) m = θ d m + cX m * (k : ℂ)) →
        (∀ d (k : ℤ) m, θT (coord d + k • ((0, ![0, 0, 1]) : Λ)) m = θ d m + cT m * (k : ℂ)) →
        (∀ d m, θZ (coord d) m = θ d m) →
        MasterFourierImages X I r hr codimension g M'
          (fun d m => (θ d m • localizedZ F + P m) * f d (σ m))
          (fun l m z => θX l m • bx l (σ m) (z - 1) + xX m * bx l (σ m) z)
          (fun l m z => θT l m • bt l (σ m) (z - 1) + (xT m + cT m • dexc) * bt l (σ m) z)
          (fun j l m z =>
            (θZ l.1 m + cZ m * (((l.2 : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1))) • cz j l (σ m) (z - 1) +
              (xZ m + (cZ m / ((r : ℂ) - 1)) • c₁) * cz j l (σ m) z +
              (cZ m * lambdaPhase r j) • cz j (l.1, l.2 + 1) (σ m) z) := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let FX := ComplexPoint X.over
  let Ft := ComplexPoint Bl[X.over,I]
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  refine fun f bx bt cz him σ P θ θX θT θZ cX cZ cT xX xZ xT hP hxZ hθX hθT hθZ => ?_
  rw [masterFourierImages_def] at him ⊢
  obtain ⟨exc, hexc, hX, hT, series, hs, hcz⟩ := him
  have hmul := (masterBorelRestrictionHom_affine_mul X I g).2
  have hres : ∀ d m, masterBorelRestrictionHom X.over I g
      ((θ d m • localizedZ (ComplexPoint W[X.over,I]) + P m) * f d (σ m)) =
      ((θ d m • localizedZ FX + embedOrdinaryToLocalized FX (xX m) + cX m • localizedLambda FX) *
          (masterBorelRestrictionHom X.over I g (f d (σ m))).1,
        (θ d m • localizedZ FZ + embedOrdinaryToLocalized FZ (xZ m) + cZ m • localizedLambda FZ) *
          (masterBorelRestrictionHom X.over I g (f d (σ m))).2.1,
        (θ d m • localizedZ Ft + embedOrdinaryToLocalized Ft (xT m) + cT m • localizedLambda Ft) *
          (masterBorelRestrictionHom X.over I g (f d (σ m))).2.2) := by
    intro d m
    refine (hmul (θ d m) (P m) (f d (σ m))).trans ?_
    rw [hP m, add_assoc, add_assoc, add_assoc]
  have h0 : ((0 : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing FX ℂ))).val) =
      LaurentPolynomial.C 0 := (map_zero LaurentPolynomial.C).symm
  have kX := fixedDivisorFourierImage_affine FX _ _ _ _ _ _ _ _ h0 hX σ xX cX θ θX hθX
  have kT := fixedDivisorFourierImage_affine Ft _ _ _ _ _ _ _ _ hexc hT σ xT cT θ θT hθT
  have kZ := cohomologicalCenterChernGaussian_affine FZ r hr
    (fun i => ⟨LaurentPolynomial.C (algebraicBundleChernClass
        (masterCenterNormalData X I r hr codimension).1.over r
        (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
        (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
      algebraicBundleChernLaurentCentral _ r _ i⟩) _ _ cz series hs
    (fun j l m z => finsum_ite_congr (fun d => congrArg (fun q => (q.coeff l.2).coeff z)
        (masterCenterChernGaussian_def X I r hr codimension j (series d m))) (hcz j l m z)) σ xZ cZ θ θZ _ hxZ rfl hθZ
  obtain ⟨series', hs', hcz'⟩ := kZ
  refine ⟨exc, hexc, ?_, ?_, series', fun d m => ?_, ?_⟩
  · have e1 : (fun d m => (masterBorelRestrictionHom X.over I g
        ((θ d m • localizedZ (ComplexPoint W[X.over,I]) + P m) * f d (σ m))).1) = _ :=
      funext fun d => funext fun m => congrArg Prod.fst (hres d m)
    have e2 : (fun l m z => θX l m • bx l (σ m) (z - 1) + xX m * bx l (σ m) z) =
        fun l m z => θX l m • bx l (σ m) (z - 1) + (xX m + cX m • 0) * bx l (σ m) z := by
      simp only [smul_zero, add_zero]
    rw [e1, e2]
    exact kX
  · have e1 : (fun d m => (masterBorelRestrictionHom X.over I g
        ((θ d m • localizedZ (ComplexPoint W[X.over,I]) + P m) * f d (σ m))).2.2) = _ :=
      funext fun d => funext fun m => congrArg (fun q => q.2.2) (hres d m)
    rw [e1]
    exact kT
  · rw [hres d m]
    exact hs' d m
  · exact fun j l m z => finsum_ite_congr (fun d => congrArg (fun q => (q.coeff l.2).coeff z)
        (masterCenterChernGaussian_def X I r hr codimension j (series' d m)).symm) (hcz' j l m z)

end HodgeAtoms
