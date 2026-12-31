module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.image_normalization
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.image_support
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.coord_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.geometric_application

import Mathlib.Tactic.FinCases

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
/-- Both chamber images of the master J-function are finite string exponentials of
supported transforms of the corresponding signed partial fractions. -/
theorem masterFourierImages_divisorTransform
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let sx : Λ := (0, ![1, 0, -1])
    let st : Λ := (0, ![0, 0, 1])
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    let restriction := masterBorelRestrictionHom X.over I g
    let E : OrdinaryModeRing Ft := LaurentPolynomial.C
      (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g))
    ∀ f : D → M → LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ,
      MasterEquivariantJFunction X I g frame f →
      (∀ d m, MasterBorelTangentCoefficient X I g d (f d m)) →
      ∀ bx bt cz, MasterFourierImages X I r hr codimension g M f bx bt cz →
      (∃ (p : D → M → Polynomial (OrdinaryModeRing FX))
          (a : D → M → ℕ+ →₀ OrdinaryModeRing FX) (vx : Λ → M → OrdinaryModeRing FX),
        (∀ d m, FixedDivisorBorelPartialFractionPresentation FX
          (fun j => -masterNormalFactorX X.over j.val) (restriction (f d m)).1 (p d m) (a d m)) ∧
        (∀ d m (n : ℤ), vx (coord d + n • sx) m = (divisorTransform 0
          (divisorTransformPartialFractionExpansion 0 ((p d m).comp (-Polynomial.X))
            (-a d m))).coeff (-n)) ∧
        (∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • sx = l) → ∀ m, vx l m = 0) ∧
        (∀ l, l ∉ lat.2.1.2.1 → ∀ m, vx l m = 0) ∧
        ∀ l m z, let term := fun i : ℕ => ((i.factorial : ℂ)⁻¹) •
          (vx (l - i • sx) m).coeff (z + i)
        (Function.support term).Finite ∧ bx l m z = ∑ᶠ i, term i) ∧
      (∃ (p : D → M → Polynomial (OrdinaryModeRing Ft))
          (a : D → M → ℕ+ →₀ OrdinaryModeRing Ft) (vt : Λ → M → OrdinaryModeRing Ft),
        (∀ d m, FixedDivisorBorelPartialFractionPresentation Ft
          (fun j => masterNormalFactorXt X.over I g j.val) (restriction (f d m)).2.2 (p d m) (a d m)) ∧
        (∀ d m (n : ℤ), vt (coord d + n • st) m = (divisorTransform E
          (divisorTransformPartialFractionExpansion E (p d m) (a d m))).coeff (-n)) ∧
        (∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • st = l) → ∀ m, vt l m = 0) ∧
        (∀ l, l ∉ lat.2.1.2.2 → ∀ m, vt l m = 0) ∧
        ∀ l m z, let term := fun i : ℕ => ((i.factorial : ℂ)⁻¹) •
          (vt (l - i • st) m).coeff (z + i)
        (Function.support term).Finite ∧ bt l m z = ∑ᶠ i, term i) := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  intro D M Λ lat coord sx st FX Ft
  let : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  let : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  let : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  let : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  intro restriction E f hJ hf bx bt cz hi
  obtain ⟨hxC, htC⟩ := masterFourierImages_chamber_support X I r hr codimension g
    frame f hJ bx bt cz hi
  rw [masterFourierImages_def] at hi
  obtain ⟨exc, hexc, hx, ht, _⟩ := hi
  have hinj : Function.Injective coord := by
    intro a b h
    apply masterFourierBlowupEquiv_coord_injective X I r hr codimension g
    exact Subtype.ext h
  have hzero (d : D) : (coord d).2 2 = 0 := by
    dsimp only [coord, lat]
    rw [(equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).1,
      coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply ℂ X.over I r hr codimension _ g
        (masterBlowupCurveEquiv X.over I d.val)]
    rfl
  have hinj_step (step : Λ) (hs : step.2 2 = 1) :
      Function.Injective (fun u : D × ℤ => coord u.1 + u.2 • step) := by
    rintro ⟨a, k⟩ ⟨b, j⟩ h
    change coord a + k • step = coord b + j • step at h
    have hk := congrArg (fun l : Λ => l.2 2) h
    change (coord a).2 2 + k • step.2 2 = (coord b).2 2 + j • step.2 2 at hk
    simp only [hzero, hs, zsmul_eq_mul, Int.cast_id, mul_one, zero_add] at hk
    subst j
    exact Prod.ext (hinj (add_right_cancel h)) rfl
  obtain ⟨e, he, hm⟩ := masterGeometricFixedDivisorFormalMatching X I r hr codimension g
  have heq : exc = e.val := Subtype.ext (hexc.trans he.symm)
  subst exc
  have hc := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  have hsx : sx ∈ lat.2.1.2.1 := by
    rw [hc.1]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right
      (AddSubmonoid.subset_closure (Set.mem_singleton _)))
  have hst : st ∈ lat.2.1.2.2 := by
    rw [hc.2]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure (Set.mem_singleton _))
  constructor
  · have hneg : -((0, ![-1, 0, 1]) : Λ) = sx := by
      apply Prod.ext
      · exact neg_zero
      · funext i
        change -(![-1, 0, 1] i : ℤ) = ![1, 0, -1] i
        fin_cases i <;> norm_num
    obtain ⟨p,a,v,hp,hv,hoff,hvC,hout⟩ := fixedDivisorFourierImage_normalized FX
      coord (0, ![-1, 0, 1]) (hinj_step _ rfl) none (masterNormalFactorX X.over)
      (fun d m => (restriction (f d m)).1) bx hx (fun d m => (hm d _ (hf d m)).1)
      lat.2.1.2.1 (show -((0, ![-1, 0, 1]) : Λ) ∈ lat.2.1.2.1 from hneg.symm ▸ hsx) hxC
    rw [← hneg]
    refine ⟨p,a,v,hp,?_,hoff,hvC,hout⟩
    intro d m n
    rw [divisorTransform_partialFraction, HahnSeries.coeff_ofFinsupp]
    exact hv d m n
  · obtain ⟨p,a,v,hp,hv,hoff,hvC,hout⟩ := fixedDivisorFourierImage_normalized Ft
      coord st (hinj_step _ rfl) (some e) (masterNormalFactorXt X.over I g)
      (fun d m => (restriction (f d m)).2.2) bt ht (fun d m => (hm d _ (hf d m)).2)
      lat.2.1.2.2 hst htC
    refine ⟨p,a,v,hp,?_,hoff,hvC,hout⟩
    intro d m n
    have he' : e.val.val = E := he
    rw [divisorTransform_partialFraction, HahnSeries.coeff_ofFinsupp, ← he']
    exact hv d m n

end HodgeAtoms
