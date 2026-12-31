module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_blowup_presentation_from_pointwise_codimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.data_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.forward_euler_condition_from_factored_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.comparison_with_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.ambient_basis_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.numerical_classes_torsion_free
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.NovikovSeries.LeadingTerm

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped DirectSum TensorProduct BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)
local notation "Completed[" X "," A "," s "," m "]" =>
  TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    Effective[X] (energyOnEffectiveNumericalClasses (X).structureMap A)
local notation "Betti[" X "]" =>
  (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (X).over)) j)
attribute [local irreducible] energyOnEffectiveNumericalClasses
attribute [local irreducible] hodgeClassSpaces transportedHodgeSpaces baseChangeCharpoly
attribute [local irreducible] scalarFirstEulerOperator smoothCenterBlowupVariety
attribute [local irreducible] complexPointULiftToBetti quantumPoincareBasis
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] StarCondition Polynomial.Monic

local notation "Varieties[" Y "," Z "," I "," r "," hr "," hc "]" =>
  (fun w : Fin 3 => if w = 0 then smoothCenterBlowupVariety Y I r hr hc else if w = 1 then Y else Z)
local notation "EulerRings[" X "," A "," hA "," s "," m "," hms "," hh "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d A hA ℂ m s hms
     (fun i => (hh i.1 i.2).choose) (fun i => (hh i.1 i.2).choose_spec.1))

local notation "BettiQ[" X "]" =>
  (⨁ j : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X).over)) j)

set_option cleanup.letToHave false in
/-- Extend the three prescribed Hodge bases to adapted rational Betti bases, keeping their indices. -/
private theorem exists_hodgeAdaptedRationalBases_extending_three
    (W : Fin 3 → SmoothProjectiveComplexVariety)
    (hConnected : ∀ w, ConnectedSpace (W w).scheme)
    (s : Fin 3 → ℕ)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (W w)).1.1)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hφ : ∀ w j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (W w) p)),
      deg w j = 2 * p ∧
        (φ w j).val = DirectSum.of _ (2 * p) ((complexCoefficients (W w).analyticPoint (2 * p)).1.1 u))
    (hu : ∀ w, (φ w 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (W w).analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (W w).analyticPoint)))) :
    ∃ (L : Fin 3 → ℕ)
      (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[W w])
      (eQ : ∀ w, Fin (L w + 1) → ℕ)
      (_ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a)
      (_ : ∀ w, φQ w 0 = DirectSum.of _ 0
        (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (W w).over))))
      (H : ∀ w, Finset (Fin (L w + 1)))
      (_ : ∀ w, IsHodgeAdaptedBasis (W w) (φQ w) (H w))
      (idx : ∀ w, Fin (s w + 1) ≃ H w)
      (_ : ∀ w, (idx w 0).1 = 0)
      (_ : ∀ w i, eQ w (idx w i).1 = deg w i),
        ∀ w i, (quantumPoincareBasis (W w) (φQ w)).1 (idx w i).1 =
          complexPointULiftToBetti (W w).over (φ w i).val := by
  have hAdapted (w : Fin 3) :=
    @exists_hodgeAdaptedRationalBasis_extending (W w) (hConnected w)
      (s w) (φ w) (deg w) (hφ w) (hu w)
  obtain ⟨LB, hsB, φQB, eQB, hQB, huQB, hHB, hdegB, hvecB⟩ := hAdapted 0
  obtain ⟨LY, hsY, φQY, eQY, hQY, huQY, hHY, hdegY, hvecY⟩ := hAdapted 1
  obtain ⟨LC, hsC, φQC, eQC, hQC, huQC, hHC, hdegC, hvecC⟩ := hAdapted 2
  let L : Fin 3 → ℕ := ![LB, LY, LC]
  have hs : ∀ w, s w ≤ L w :=
    Fin.cases hsB (Fin.cases hsY (Fin.cases hsC (fun i => i.elim0)))
  let φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[W w] :=
    Fin.cases φQB (Fin.cases φQY (Fin.cases φQC (fun i => i.elim0)))
  let eQ : ∀ w, Fin (L w + 1) → ℕ :=
    Fin.cases eQB (Fin.cases eQY (Fin.cases eQC (fun i => i.elim0)))
  have hQ : ∀ w i, ∃ a, φQ w i = DirectSum.of _ (eQ w i) a :=
    Fin.cases hQB (Fin.cases hQY (Fin.cases hQC (fun i => i.elim0)))
  have huQ : ∀ w, φQ w 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint (W w).over))) :=
    Fin.cases huQB (Fin.cases huQY (Fin.cases huQC (fun i => i.elim0)))
  let emb (w : Fin 3) : Fin (s w + 1) ↪ Fin (L w + 1) :=
    Fin.castLEEmb (Nat.add_le_add_right (hs w) 1)
  let H (w : Fin 3) := Finset.univ.map (emb w)
  let idx (w : Fin 3) : Fin (s w + 1) ≃ H w :=
    (Equiv.subtypeUnivEquiv (fun i : Fin (s w + 1) => Finset.mem_univ i)).symm.trans
      (Finset.equivMap (emb w) Finset.univ)
  have hH : ∀ w, IsHodgeAdaptedBasis (W w) (φQ w) (H w) :=
    Fin.cases hHB (Fin.cases hHY (Fin.cases hHC (fun i => i.elim0)))
  have hdeg : ∀ w i, eQ w (idx w i).1 = deg w i :=
    Fin.cases hdegB (Fin.cases hdegY (Fin.cases hdegC (fun i => i.elim0)))
  have hvec : ∀ w i, (quantumPoincareBasis (W w) (φQ w)).1 (idx w i).1 =
      complexPointULiftToBetti (W w).over (φ w i).val :=
    Fin.cases hvecB (Fin.cases hvecY (Fin.cases hvecC (fun i => i.elim0)))
  exact ⟨L, φQ, eQ, hQ, huQ, H, hH, idx, (fun _ => rfl), hdeg, hvec⟩

/-- Transfer the triple-root condition along equalities of the two polynomials. -/
private theorem starCondition_of_polynomial_eq {R : Type*} [CommRing R]
    {p q f g : R[X]} (hf : p = f) (hg : q = g) {hmf : f.Monic} {hmg : g.Monic}
    (h : ∃ (hp : p.Monic) (hq : q.Monic), StarCondition p q hp hq) :
    StarCondition f g hmf hmg := by
  subst f
  subst g
  obtain ⟨_, _, h⟩ := h
  exact h

local notation "EulerStar[" X "," A "," hA "," s "," m "," hms "," φ "," deg "," hφ "," hu "," hd "," hh "," L "," e "]" =>
  (let C := Completed[X,A,s,m]
   letI : FiniteDimensional ℂ Betti[X] := Module.Finite.of_basis e
   let κ := scalarFirstEulerOperator X A hA s m hms φ deg hφ hu hd hh L e
   let hκ := scalarFirstEulerOperator_invariant X A hA s m hms φ deg hφ hu hd hh L e
   StarCondition
     (baseChangeCharpoly (R := C) (transportedHodgeSpaces X).1 κ hκ.1)
     (baseChangeCharpoly (R := C) (transportedHodgeSpaces X).2 κ hκ.2)
     (baseChangeCharpoly_monic (R := C) (transportedHodgeSpaces X).1 κ hκ.1)
     (baseChangeCharpoly_monic (R := C) (transportedHodgeSpaces X).2 κ hκ.2))

set_option cleanup.letToHave false in
/-- Transport the triple-root condition between two full complex Betti bases. -/
private theorem eulerStar_of_ambient_basis
    (Y : SmoothProjectiveComplexVariety)
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 u))
    (hu : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hd : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hh : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L L' : ℕ) (e : Module.Basis (Fin (L + 1)) ℂ Betti[Y])
    (e' : Module.Basis (Fin (L' + 1)) ℂ Betti[Y]) :
    EulerStar[Y,A,hA,s,m,hms,φ,deg,hφ,hu,hd,hh,L,e] →
      EulerStar[Y,A,hA,s,m,hms,φ,deg,hφ,hu,hd,hh,L',e'] := by
  intro hStar
  let C := Completed[Y,A,s,m]
  let _ : FiniteDimensional ℂ Betti[Y] := Module.Finite.of_basis e'
  let κ (N : ℕ) (b : Module.Basis (Fin (N + 1)) ℂ Betti[Y]) :=
    scalarFirstEulerOperator Y A hA s m hms φ deg hφ hu hd hh N b
  let inv (N : ℕ) (b : Module.Basis (Fin (N + 1)) ℂ Betti[Y]) :=
    scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hu hd hh N b
  have hOp : κ L e = κ L' e' :=
    scalarFirstEulerOperator_basis_independent Y A hA s m hms φ deg hφ hu hd hh L L' e e'
  have congrCharpoly (U : Submodule ℂ Betti[Y])
      {T T' : (C ⊗[ℂ] Betti[Y]) →ₗ[C] (C ⊗[ℂ] Betti[Y])}
      (hT : ∀ x ∈ U.baseChange C, T x ∈ U.baseChange C)
      (hT' : ∀ x ∈ U.baseChange C, T' x ∈ U.baseChange C) (h : T = T') :
      baseChangeCharpoly (R := C) U T hT = baseChangeCharpoly (R := C) U T' hT' := by
    subst T'
    exact congrArg (baseChangeCharpoly (R := C) U T) (Subsingleton.elim hT hT')
  have hf := congrCharpoly (transportedHodgeSpaces Y).1 (T := κ L e) (T' := κ L' e')
    (inv L e).1 (inv L' e').1 hOp
  have hg := congrCharpoly (transportedHodgeSpaces Y).2 (T := κ L e) (T' := κ L' e')
    (inv L e).2 (inv L' e').2 hOp
  exact starCondition_of_polynomial_eq hf hg ⟨_, _, hStar⟩

set_option cleanup.letToHave false in
/-- Apply forward propagation to the monic Euler polynomial lifts over three coefficient rings. -/
private theorem forwardEulerCondition_of_lifts
    (W : Fin 3 → SmoothProjectiveComplexVariety)
    (A : ∀ w, InvertibleSheaf (W w).scheme)
    (hA : ∀ w, IsAmple (W w).scheme (A w))
    (L : Fin 3 → ℕ) (e : ∀ w, Module.Basis (Fin (L w + 1)) ℂ Betti[W w])
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (W w)).1.1)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hφ : ∀ w j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (W w) p)),
      deg w j = 2 * p ∧
        (φ w j).val =
          DirectSum.of _ (2 * p) ((complexCoefficients (W w).analyticPoint (2 * p)).1.1 u))
    (hu : ∀ w, (φ w 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (W w).analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (W w).analyticPoint))))
    (hd : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hh : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    (hY : TripleRootProperty (W 1)) (hZ : TripleRootProperty (W 2))
    (r : ℕ) (S : Type) [instS : CommRing S] [instDomS : IsDomain S] [instRatS : Algebra ℚ S]
    (R : Fin 3 → Type) [instR : ∀ w, CommRing (R w)]
    (ι : ∀ w, R w →+* Completed[W w,A w,s w,m w]) (hι : ∀ w, Function.Injective (ι w))
    (ψt : R 0 →+* S) (hψt : Function.Injective ψt)
    (ψy : R 1 →+* S) (ψz : Fin (r - 1) → R 2 →+* S)
    (F G : ∀ w, (R w)[X])
    (hFProd : (F 0).map ψt = (F 1).map ψy * ∏ j, (F 2).map (ψz j))
    (hGProd : (G 0).map ψt = (G 1).map ψy * ∏ j, (G 2).map (ψz j)) :
    let κ (w : Fin 3) := scalarFirstEulerOperator (W w) (A w) (hA w) (s w) (m w) (hms w)
      (φ w) (deg w) (hφ w) (hu w) (hd w) (hh w) (L w) (e w)
    let hκ (w : Fin 3) := scalarFirstEulerOperator_invariant (W w) (A w) (hA w) (s w) (m w) (hms w)
      (φ w) (deg w) (hφ w) (hu w) (hd w) (hh w) (L w) (e w)
    let f (w : Fin 3) :=
      letI : FiniteDimensional ℂ Betti[W w] := Module.Finite.of_basis (e w)
      baseChangeCharpoly (R := Completed[W w,A w,s w,m w]) (transportedHodgeSpaces (W w)).1 (κ w) (hκ w).1
    let g (w : Fin 3) :=
      letI : FiniteDimensional ℂ Betti[W w] := Module.Finite.of_basis (e w)
      baseChangeCharpoly (R := Completed[W w,A w,s w,m w]) (transportedHodgeSpaces (W w)).2 (κ w) (hκ w).2
    (∀ w, (F w).map (ι w) = f w) → (∀ w, (G w).map (ι w) = g w) →
      EulerStar[W 0,A 0,hA 0,s 0,m 0,hms 0,φ 0,deg 0,hφ 0,hu 0,hd 0,hh 0,L 0,e 0] := by
  intro κ hκ f g hF hG
  have fromFactors := @forwardEulerCondition_of_factoredImages (W 1) (W 2) hY hZ
    (A 1) (hA 1) (s 1) (m 1) (hms 1) (φ 1) (deg 1) (hφ 1) (hu 1) (hd 1) (hh 1) (L 1) (e 1)
    (A 2) (hA 2) (s 2) (m 2) (hms 2) (φ 2) (deg 2) (hφ 2) (hu 2) (hd 2) (hh 2) (L 2) (e 2)
    r S instS instDomS instRatS
  have fromLifts := @fromFactors (R 1) (R 2)
    (instR 1) (instR 2) (ι 1) (ι 2) (hι 1) (hι 2) (F 1) (G 1) (F 2) (G 2)
    (hF 1) (hG 1) (hF 2) (hG 2)
  let C := Completed[W 0,A 0,s 0,m 0]
  have hMapped := @fromLifts ψy ψz (R 0) C
    (instR 0) TauCeti.NovikovSeries.instCommRing ψt (ι 0) hψt (F 0) (G 0) hFProd hGProd
  exact starCondition_of_polynomial_eq (hF 0) (hG 0) hMapped

set_option cleanup.letToHave false in
/-- The comparison of the three Euler blocks implies the forward condition on the blowup. -/
private theorem forwardEulerCondition_of_comparison
    (Y Zv : SmoothProjectiveComplexVariety)
    (Z : Y.scheme.IdealSheafData)
    [IsIntegral Z.subscheme] [Smooth (Z.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hc : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z))
    (A : ∀ w, InvertibleSheaf (Varieties[Y,Zv,Z,r,hr,hc] w).scheme)
    (hA : ∀ w, IsAmple (Varieties[Y,Zv,Z,r,hr,hc] w).scheme (A w))
    (L : Fin 3 → ℕ)
    (φQ : ∀ w, Module.Basis (Fin (L w + 1)) ℚ BettiQ[Varieties[Y,Zv,Z,r,hr,hc] w])
    (s m : Fin 3 → ℕ) (hms : ∀ w, m w ≤ s w)
    (φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (Varieties[Y,Zv,Z,r,hr,hc] w)).1.1)
    (deg : ∀ w, Fin (s w + 1) → ℕ)
    (hφ : ∀ w j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (Varieties[Y,Zv,Z,r,hr,hc] w) p)),
      deg w j = 2 * p ∧
        (φ w j).val =
          DirectSum.of _ (2 * p) ((complexCoefficients (Varieties[Y,Zv,Z,r,hr,hc] w).analyticPoint (2 * p)).1.1 u))
    (hu : ∀ w, (φ w 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (Varieties[Y,Zv,Z,r,hr,hc] w).analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (Varieties[Y,Zv,Z,r,hr,hc] w).analyticPoint))))
    (hd : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2)
    (hh : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k)
    (hY : TripleRootProperty Y) (hZ : TripleRootProperty Zv) :
    BlowupEulerComparisonConsumer Y Zv Z r hr hc A hA L φQ s m hms φ deg hφ hu hd hh
      (let W := Varieties[Y,Zv,Z,r,hr,hc]
       let e := (quantumPoincareBasis (W 0) (φQ 0)).1
       EulerStar[W 0,A 0,hA 0,s 0,m 0,hms 0,φ 0,deg 0,hφ 0,hu 0,hd 0,hh 0,L 0,e]) := by
  classical
  let W := Varieties[Y,Zv,Z,r,hr,hc]
  let rings (w : Fin 3) := EulerRings[W w,A w,hA w,s w,m w,hms w,hh w]
  let ι (w : Fin 3) : (rings w).finiteHomogeneous →+* Completed[W w,A w,s w,m w] :=
    (rings w).finiteHomogeneous.subtype
  have hι (w : Fin 3) : Function.Injective (ι w) := Subtype.val_injective
  let Q := TauCeti.NovikovSeries (LaurentSeries ℂ) Effective[Y]
    (energyOnEffectiveNumericalClasses Y.structureMap (A 1))
  let _ : CommRing Q := TauCeti.NovikovSeries.instCommRing
  let S := MvPowerSeries (Fin (s 0 + 1)) Q
  let instS : CommRing S := MvPowerSeries.instCommRing
  let _ : IsAddTorsionFree (oneCycleGroup Y.scheme ⧸
      (⨅ D : InvertibleSheaf Y.scheme, (oneCyclePairing Y.structureMap D).ker)) :=
    numericalCurveClasses_torsionFree Y
  let _ : IsDomain (AddMonoidAlgebra (LaurentSeries ℂ) Effective[Y]) :=
    torsionFreeAddMonoidAlgebraIsDomain (effectiveNumericalCurveClasses Y.structureMap) _
  let _ : IsDomain Q := TauCeti.NovikovSeries.instIsDomain
  have instDomS : IsDomain S := NoZeroDivisors.to_isDomain S
  let instRatS : Algebra ℚ S := ((algebraMap ℂ S).comp (algebraMap ℚ ℂ)).toAlgebra
  let e (w : Fin 3) := (quantumPoincareBasis (W w) (φQ w)).1

  let R (w : Fin 3) := ↥(rings w).finiteHomogeneous
  let instR (w : Fin 3) : CommRing (R w) := inferInstance
  have applyLifts := @forwardEulerCondition_of_lifts W A hA L e s m hms φ deg hφ hu hd hh
    hY hZ r S instS instDomS instRatS R instR ι hι
  intro ψt ψy ψz hψt _hψy F G hF hG _hFMonic _hGMonic hFProd hGProd
    _gInit _fInit _hgInit _hfInit _hResultant
  have applyProducts := applyLifts ψt hψt ψy ψz F G
  refine applyProducts ?_ ?_ ?_ ?_
  · with_reducible exact hFProd
  · with_reducible exact hGProd
  · intro w
    exact hF w
  · intro w
    exact hG w

set_option cleanup.letToHave false in
/-- Let `Y` be a smooth connected projective complex variety and `Z ⊂ Y` a smooth connected
closed subscheme of codimension `r ≥ 2` at every point (codimension measured, as in
`connected_center_reduction`, by coheights in `Z` and in `Y`). Let `Zv` and `Yt` be the
bundled smooth projective varieties carried by `Z` and by the blowup `Bl_Z Y` (isomorphisms
over `Spec ℂ` with the subscheme and with the library blowup). If `Y` and `Z` both have the Euler triple-root property `P`, then so does `Bl_Z Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward"]
theorem blowupForward
    (Y Zv Yt : SmoothProjectiveComplexVariety)
    [ConnectedSpace Y.scheme] [ConnectedSpace Zv.scheme]
    (Z : Y.scheme.IdealSheafData)
    (hcodim : ∀ z : Z.subscheme, ∃ m r : ℕ, 2 ≤ r ∧
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z))
    (eZ : Zv.scheme ≅ Z.subscheme)
    (heZ : eZ.hom ≫ Z.subschemeι ≫ Y.structureMap = Zv.structureMap)
    (eY : Yt.scheme ≅ Z.blowUp)
    (heY : eY.hom ≫ Z.blowUpπ ≫ Y.structureMap = Yt.structureMap)
    (hY : TripleRootProperty Y) (hZ : TripleRootProperty Zv) :
    TripleRootProperty Yt := by
  classical
  obtain ⟨hI, hS, n, r, hr, hc, hrn, hn, hcenter, hnZ, ⟨overZ⟩, ⟨overYt⟩⟩ :=
    smoothBlowupPresentation_of_pointwiseCodimension Y Zv Yt Z hcodim eZ heZ eY heY
  let _ := hI
  let _ := hS
  let B := smoothCenterBlowupVariety Y Z r hr hc
  refine isomorphismInvariance B Yt ((Over.forget Base).mapIso overYt.symm) (Over.w overYt.inv) ?_
  refine Eq.mpr (TripleRootProperty.eq_def B) ?_
  intro AB hAB sB mB hmB φB dB hφB huB hdB hhB LInput eInput
  obtain ⟨AY, hAY, sY, mY, hmY, φY, dY, hφY, huY, hdY, hhY, _, _, _⟩ :=
    tripleRootProperty_data_exists Y
  obtain ⟨AC, hAC, sC, mC, hmC, φC, dC, hφC, huC, hdC, hhC, _, _, _⟩ :=
    tripleRootProperty_data_exists Zv
  let W := Varieties[Y,Zv,Z,r,hr,hc]
  let A : ∀ w, InvertibleSheaf (W w).scheme := Fin.cases AB (Fin.cases AY (Fin.cases AC (fun i => i.elim0)))
  let hA : ∀ w, IsAmple (W w).scheme (A w) := Fin.cases hAB (Fin.cases hAY (Fin.cases hAC (fun i => i.elim0)))
  let s : Fin 3 → ℕ := ![sB, sY, sC]
  let m : Fin 3 → ℕ := ![mB, mY, mC]
  let hms : ∀ w, m w ≤ s w := Fin.cases hmB (Fin.cases hmY (Fin.cases hmC (fun i => i.elim0)))
  let φ : ∀ w, Module.Basis (Fin (s w + 1)) ℂ (hodgeClassSpaces (W w)).1.1 :=
    Fin.cases φB (Fin.cases φY (Fin.cases φC (fun i => i.elim0)))
  let deg : ∀ w, Fin (s w + 1) → ℕ := Fin.cases dB (Fin.cases dY (Fin.cases dC (fun i => i.elim0)))
  have hφ : ∀ w j, ∃ (p : ℕ)
      (u : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree (W w) p)),
      deg w j = 2 * p ∧
        (φ w j).val = DirectSum.of _ (2 * p) ((complexCoefficients (W w).analyticPoint (2 * p)).1.1 u) :=
    Fin.cases hφB (Fin.cases hφY (Fin.cases hφC (fun i => i.elim0)))
  have hu : ∀ w, (φ w 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (W w).analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (W w).analyticPoint))) :=
    Fin.cases huB (Fin.cases huY (Fin.cases huC (fun i => i.elim0)))
  have hd : ∀ w (i : Fin (s w + 1)), 1 ≤ i.val → i.val ≤ m w → deg w i = 2 :=
    Fin.cases hdB (Fin.cases hdY (Fin.cases hdC (fun i => i.elim0)))
  have hh : ∀ w (i : Fin (s w + 1)), m w < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg w i = 2 * k :=
    Fin.cases hhB (Fin.cases hhY (Fin.cases hhC (fun i => i.elim0)))
  have hConnected : ∀ w, ConnectedSpace (W w).scheme :=
    Fin.cases (inferInstanceAs (ConnectedSpace B.scheme))
      (Fin.cases (inferInstanceAs (ConnectedSpace Y.scheme))
        (Fin.cases (inferInstanceAs (ConnectedSpace Zv.scheme)) (fun i => i.elim0)))
  obtain ⟨L, φQ, eQ, hQ, huQ, H, hH, idx, hidx0, hdeg, hvec⟩ :=
    exists_hodgeAdaptedRationalBases_extending_three W hConnected s φ deg hφ hu
  refine eulerStar_of_ambient_basis B AB hAB sB mB hmB φB dB hφB huB hdB hhB
    (L 0) LInput (quantumPoincareBasis (W 0) (φQ 0)).1 eInput ?_
  refine blowupEulerComparisonWithSource Y Zv Z r hr hc
    A hA L φQ s m hms φ deg hφ hu hd hh
    overZ n hn hcenter hrn eQ hQ huQ H hH idx hidx0 hdeg hvec ?_
  exact forwardEulerCondition_of_comparison Y Zv Z r hr hc
    A hA L φQ s m hms φ deg hφ hu hd hh hY hZ

end HodgeAtoms
