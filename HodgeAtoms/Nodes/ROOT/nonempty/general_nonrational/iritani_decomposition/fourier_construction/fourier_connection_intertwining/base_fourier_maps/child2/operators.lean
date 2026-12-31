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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.affine
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_components
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct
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

/-- An additive map to the complex numbers along a line. -/
private theorem complexAddHom_add_zsmul {A : Type} [AddCommGroup A] (f : A →+ ℂ) (u : A) (c : ℂ)
    (hu : f u = c) (l : A) (k : ℤ) : f (l + k • u) = f l + c * (k : ℂ) := by
  rw [map_add, map_zsmul, hu, zsmul_eq_mul, mul_comm]

/-- Two sign rearrangements: a coefficient `a - (-c) b / d` is `a + c (b / d)`, and subtracting
`((-c) p) w` adds `(c p) w`. -/
private theorem sub_neg_mul_div_smul_add_sub {V : Type} [AddCommGroup V] [Module ℂ V]
    (a b c d p : ℂ) (x y w : V) :
    (a - (-c) * b / d) • x + y - ((-c) * p) • w = (a + c * (b / d)) • x + y + (c * p) • w := by
  rw [neg_mul, neg_mul, neg_div, neg_smul, sub_neg_eq_add, sub_neg_eq_add, mul_div_assoc]

/-- The inclusion of degree-two classes in the cohomology ring takes `x + c y` to the sum of the
images. -/
private theorem of_two_add_smul (F : Type) [TopologicalSpace F] (x y : (TopCat.of F).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ) :
    (DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n : Type)) 2 (x + c • y) : OrdinaryCohomologyRing F ℂ) =
      DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n : Type)) 2 x +
      c • DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n : Type)) 2 y :=
  (map_add _ _ _).trans (congrArg _ ((DirectSum.lof ℂ ℕ (fun n : ℕ =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2).map_smul
      c y))

/-- Multiplication by `z χ + ξ` on the three Fourier images, for an equivariant degree-two class `ξ`
with its character `χ` on the curve lattice: on `X` and `X̃` it is `z χ` plus the Kirwan image of `ξ`,
and on the center it is the same with the shift of the ramified exponent. -/
@[blueprint "master_fourier_images_degree_two_mul"]
theorem masterFourierImages_degree_two_mul
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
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
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zv := (masterCenterNormalData X I r hr codimension).1
    let rho := (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
    let kir := equivariantRestrictionMaps g h rho r hr
    let curves := borelGeneratedCurveSubgroup W[X.over,I]
    let K := equivariantDivisorPairingKernel F curves
    let qgen : Λ := (0, ![0, 1, -1])
    ∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2, ∃ χ : Λ →+ ℂ,
      (∀ β : curves, χ (MasterCurveCoordinate.finAddEquiv _ (masterCurveCoordinates X.over I r hr
          codimension g (QuotientAddGroup.mk' K β))) =
        (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximation F 2) ℂ 2 ξ).hom
          (integralToComplexHomology (borelApproximation F 2) 2 β.val)) ∧
      ∀ (M : Type) (f : D → M → LocalizedBorelLoopCohomology F ℂ)
        (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Zv.over) ℂ),
        MasterFourierImages X I r hr codimension g M f bx bt cz →
        MasterFourierImages X I r hr codimension g M
          (fun d m => (χ (coord d) • localizedZ F + (1 : HomogeneousParameterLocalization ℂ)
            ⊗ₜ[MvPolynomial Bool ℂ]
              (Polynomial.C (DirectSum.of _ 2 ξ) : BorelLoopCohomologyRing F ℂ)) * f d m)
          (fun l m z => χ l • bx l m (z - 1) +
            (DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ξ) :
              OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) * bx l m z)
          (fun l m z => χ l • bt l m (z - 1) +
            (DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ξ) :
              OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) * bt l m z)
          (fun j l m z =>
            (χ l.1 - χ qgen * ((l.2 : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) • cz j l m (z - 1) +
            (DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ξ) :
              OrdinaryCohomologyRing (ComplexPoint Zv.over) ℂ) * cz j l m z -
            (χ qgen * lambdaPhase r j.val) • cz j (l.1, l.2 + 1) m z) := by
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
  letI : PathConnectedSpace FX := smoothConnectedProjectiveComplexPointsPathConnected X.over
  letI : PathConnectedSpace Ft := smoothConnectedProjectiveComplexPointsPathConnected
    (smoothCenterBlowupVariety X I r hr codimension).over
  letI : PathConnectedSpace FZ := smoothConnectedProjectiveComplexPointsPathConnected
    (masterCenterNormalData X I r hr codimension).1.over
  refine fun ξ => ?_
  let rho := (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
  have hX := fun (t : ℂˣ) (x : FX) => masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
    (iF := g.infinityComponent) (by simp) t x
  have hZ := fun (t : ℂˣ) (z : FZ) => masterFixedInclusion_equivariant g coprod.inr
    (iF := g.centerComponent) (by simp) t z
  have hXt := fun (t : ℂˣ) (x : Ft) => masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
    (iF := g.special) (by simp) t x
  obtain ⟨xX, cX, xZ, cZ, xT, cT, hxX, hxZ, hxT, hres, hkX, hkT, hkZ⟩ :=
    masterBorel_degree_two_components X.over I r hr codimension g h rho hX hZ hXt ξ
  obtain ⟨χ, hχ, hcX, hcZ, hcT⟩ := masterCharacter_fixed_directions X.over I r hr codimension g
    hX hZ hXt ξ xX cX xZ cZ xT cT hxX hxZ hxT
  refine ⟨χ, hχ, fun M f bx bt cz him => ?_⟩
  have hq : χ (0, ![0, 1, -1]) = -cZ := by
    rw [← hcZ, ← map_neg]
    refine congrArg χ (Prod.ext neg_zero.symm (funext fun i => ?_))
    fin_cases i <;> rfl
  have hrho := masterCenterNormalData_rho_eq X I r hr codimension
  have key := masterFourierImages_affine X I r hr codimension g M M f bx bt cz him id
    (fun _ => (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      (Polynomial.C (DirectSum.of _ 2 ξ) :
        BorelLoopCohomologyRing (ComplexPoint W[X.over,I]) ℂ))
    (fun d _ => χ _) (fun l _ => χ l) (fun l _ => χ l) (fun l _ => χ l)
    (fun _ => cX) (fun _ => cZ) (fun _ => cT) (fun _ => DirectSum.of _ 2 xX)
    (fun _ => DirectSum.of _ 2 xZ) (fun _ => DirectSum.of _ 2 xT)
    (fun _ => hres)
    (fun _ => laurentPolynomial_C_mem_center _
      (ordinaryCohomologyRing_commute_of_even FZ even_two xZ))
    (fun d k _ => complexAddHom_add_zsmul χ _ cX hcX _ k)
    (fun d k _ => complexAddHom_add_zsmul χ _ cT hcT _ k) (fun d _ => rfl)
  convert key using 1
  · rfl
  · funext l m z
    exact congrArg (fun q => χ l • bx l m (z - 1) + q * bx l m z) (congrArg _ hkX)
  · funext l m z
    exact congrArg (fun q => χ l • bt l m (z - 1) + q * bt l m z)
      ((congrArg _ hkT).trans (of_two_add_smul Ft xT (masterExceptionalDivisorClass X.over I g) cT))
  · funext j l m z
    have h3 : DirectSum.of (fun n : ℕ => ((TopCat.of FZ).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n : Type)) 2 (xZ + cZ • (((r : ℂ) - 1)⁻¹ • rho)) =
        DirectSum.of _ 2 xZ + (cZ / ((r : ℂ) - 1)) • DirectSum.of _ 2 rho := by
      rw [smul_smul, ← div_eq_mul_inv]
      exact of_two_add_smul FZ xZ rho _
    have h4 := (congrArg _ hkZ).trans (h3.trans (congrArg (fun q => DirectSum.of _ 2 xZ +
      (cZ / ((r : ℂ) - 1)) • q) hrho.symm))
    rw [hq]
    exact (sub_neg_mul_div_smul_add_sub _ _ _ _ _ _ _ _).trans (congrArg (fun q =>
      (χ l.1 + cZ * (((l.2 : ℂ) + (r : ℂ) / 2) /
      ((r : ℂ) - 1))) • cz j l m (z - 1) + q * cz j l m z +
        (cZ * lambdaPhase r j) • cz j (l.1, l.2 + 1) m z) h4)

/-- `ι(0) + 0 · λ = 0` in the localized Borel cohomology of a space with the trivial action. -/
private theorem embed_zero_add_zero_smul_lambda (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    embedOrdinaryToLocalized F 0 + (0 : ℂ) • localizedLambda F = 0 :=
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  (congrArg₂ (· + ·) (map_zero (embedOrdinaryToLocalized F)) (zero_smul ℂ _)).trans (zero_add _)

/-- An integer multiple written with a complex coefficient and a vanishing correction term. -/
private theorem zsmul_eq_cast_smul_add_zero_mul {A : Type} [Ring A] [Algebra ℂ A] (n : ℤ)
    (x y D : A) : n • x = (n : ℂ) • x + (0 + (0 : ℂ) • D) * y := by
  rw [zero_smul, add_zero, zero_mul, add_zero, Int.cast_smul_eq_zsmul]

/-- Differentiation in a bulk coordinate on the three Fourier images: the coefficients move by one
in this coordinate and pick up `z`. -/
@[blueprint "master_fourier_images_bulk_shift"]
theorem masterFourierImages_bulk_shift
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
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zv := (masterCenterNormalData X I r hr codimension).1
    ∀ (f : D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Zv.over) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      ∀ (σ : M' → M) (a : M' → ℤ),
        MasterFourierImages X I r hr codimension g M'
          (fun d m => a m • (localizedZ F * f d (σ m)))
          (fun l m z => a m • bx l (σ m) (z - 1))
          (fun l m z => a m • bt l (σ m) (z - 1))
          (fun j l m z => a m • cz j l (σ m) (z - 1)) := by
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
  refine fun f bx bt cz him σ a => ?_
  have key := masterFourierImages_affine X I r hr codimension g M M' f bx bt cz him σ
    (fun _ => 0) (fun _ m => (a m : ℂ)) (fun _ m => (a m : ℂ)) (fun _ m => (a m : ℂ))
    (fun _ m => (a m : ℂ)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => (map_zero _).trans (Prod.ext (embed_zero_add_zero_smul_lambda FX).symm
      (Prod.ext (embed_zero_add_zero_smul_lambda FZ).symm (embed_zero_add_zero_smul_lambda Ft).symm)))
    (fun _ => by rw [map_zero]; exact Subalgebra.zero_mem _)
    (fun _ _ _ => by rw [zero_mul, add_zero]) (fun _ _ _ => by rw [zero_mul, add_zero])
    (fun _ _ => rfl)
  convert key using 1
  · funext d m
    rw [add_zero, smul_mul_assoc]
    exact (Int.cast_smul_eq_zsmul ℂ (a m) _).symm
  · funext l m z
    rw [zero_mul, add_zero, Int.cast_smul_eq_zsmul]
  · funext l m z
    exact zsmul_eq_cast_smul_add_zero_mul _ _ _ _
  · funext j l m z
    rw [zero_div, zero_smul, add_zero, zero_mul, zero_mul, zero_mul, zero_smul, add_zero, add_zero,
      add_zero, Int.cast_smul_eq_zsmul]

end HodgeAtoms
