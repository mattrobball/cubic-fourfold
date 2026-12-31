module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.matching_image
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.coord_injective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.geometric_application

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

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
/-- A family of tangent coefficients admits all three master Fourier images. -/
theorem exists_masterFourierImages_of_tangent
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M : Type) [Zero M] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    ∀ f : D → M → LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ,
      (∀ d m, MasterBorelTangentCoefficient X I g d (f d m)) →
      ∃ bx bt cz, MasterFourierImages X I r hr codimension g M f bx bt cz := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  intro D f hf
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  let restriction := masterBorelRestrictionHom X.over I g
  have hseries_exists : ∀ d m, ∃ e : LaurentSeries
      (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
      CenterInverseLambdaExpansion FZ (restriction (f d m)).2.1 e := fun d m =>
    exists_centerInverseLambdaExpansion FZ (restriction (f d m)).2.1
  let series : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)) :=
    fun d m => Classical.choose (hseries_exists d m)
  have hseries : ∀ d m, CenterInverseLambdaExpansion FZ (restriction (f d m)).2.1 (series d m) :=
    fun d m => Classical.choose_spec (hseries_exists d m)
  let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  have hinj : Function.Injective coord := by
    intro a b h
    apply masterFourierBlowupEquiv_coord_injective X I r hr codimension g
    exact Subtype.ext h
  have hzero (d : D) : (coord d).2 2 = 0 := by
    dsimp only [coord, lat]
    rw [(equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).1,
      coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply ℂ X.over I r hr codimension _ g
        (masterBlowupCurveEquiv X.over I d.val)] <;> rfl
  have hinj_step (step : Λ) (hs : step.2 2 = 1) :
      Function.Injective (fun u : D × ℤ => coord u.1 + u.2 • step) := by
    rintro ⟨a, k⟩ ⟨b, j⟩ h
    change coord a + k • step = coord b + j • step at h
    have hk := congrArg (fun l : Λ => l.2 2) h
    change (coord a).2 2 + k • step.2 2 = (coord b).2 2 + j • step.2 2 at hk
    simp only [hzero, hs, zsmul_eq_mul, Int.cast_id, mul_one, zero_add] at hk
    subst j
    exact Prod.ext (hinj (add_right_cancel h)) rfl
  obtain ⟨E, he, hm⟩ := masterGeometricFixedDivisorFormalMatching X I r hr codimension g
  obtain ⟨bx, hx⟩ := exists_fixedDivisorFourierImage_of_matching (M := M) (ComplexPoint X.over)
    coord (0, ![-1, 0, 1]) (hinj_step _ rfl) none (masterNormalFactorX X.over)
    (fun d m => (restriction (f d m)).1) (fun d m => (hm d _ (hf d m)).1)
  obtain ⟨bt, ht⟩ := exists_fixedDivisorFourierImage_of_matching (M := M) (ComplexPoint Bl[X.over,I])
    coord (0, ![0, 0, 1]) (hinj_step _ rfl) (some E) (masterNormalFactorXt X.over I g)
    (fun d m => (restriction (f d m)).2.2) (fun d m => (hm d _ (hf d m)).2)
  let cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ →
      OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ :=
    fun j l m z =>
      ∑ᶠ d : D, if coord d = l.1 then
        ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z
      else 0
  refine ⟨bx, bt, cz, ?_⟩
  rw [masterFourierImages_def]
  refine ⟨E.val, he, hx, ht, series, hseries, fun j l m z => ⟨?_, rfl⟩⟩
  apply Set.Subsingleton.finite
  intro a ha b hb
  simp only [Function.mem_support] at ha hb
  exact hinj ((show coord a = l.1 from by
    by_contra hne
    exact ha (if_neg hne)).trans (show coord b = l.1 from by
    by_contra hne
    exact hb (if_neg hne)).symm)

end HodgeAtoms
