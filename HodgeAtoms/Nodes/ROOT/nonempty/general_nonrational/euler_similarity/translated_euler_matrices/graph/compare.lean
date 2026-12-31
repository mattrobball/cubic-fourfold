module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.ambient_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.invariant_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.scalar_packaging

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "EulerRings[" X "," L "," hL "," s "," m "," hms "," hdeg "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d L hL ℂ m s hms
     (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1))

local notation "Series[" σ "," energy "]" =>
  MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) _ energy)

/-- Apply the scalar extensions of a subring inclusion and a coefficient map
to transport an ambient action to the range of a linear map. -/
theorem translatedEulerSubringAction
    {I J V U D S : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [Fintype I] [DecidableEq I] [Fintype J] [CommRing D] [Algebra ℂ D]
    [CommRing S] [Algebra ℂ S] (C : Subring D) [Algebra ℂ C]
    (ι : C →ₐ[ℂ] D) (hi : ∀ x, ι x = x.val) (hinj : Function.Injective ι)
    (ψ : C →+* S) (ψa : C →ₐ[ℂ] S) (hp : ∀ x, ψa x = ψ x)
    (e : Module.Basis I ℂ V) (basis : Module.Basis J ℂ U) (i : U →ₗ[ℂ] V)
    (v : J → V) (hv : v = fun j => i (basis j))
    (B : Matrix I I C) (K : Matrix J J C)
    (κ : V ⊗[ℂ] D → V ⊗[ℂ] D) (F : (D ⊗[ℂ] V) →ₗ[D] (D ⊗[ℂ] V))
    (hF : ∀ x, F ((1 : D) ⊗ₜ[ℂ] x) = TensorProduct.comm ℂ V D (κ (x ⊗ₜ[ℂ] (1 : D))))
    (hflip : ∀ j, TensorProduct.comm ℂ V D (κ (e j ⊗ₜ[ℂ] (1 : D))) =
      ∑ l, (B l j).val ⊗ₜ[ℂ] e l)
    (hK : IsScalarExtensionMatrix κ v (fun l j => (K l j).val))
    (M : Matrix I I S) (hm : M = B.map ψ) :
    let E := Matrix.toLin (e.baseChange S) (e.baseChange S) M
    let embed := LinearMap.lTensor S i
    (∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l) ∧
    (∀ x ∈ LinearMap.range embed, E x ∈ LinearMap.range embed) ∧
    ∃ R : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
      (∀ x, E (embed x) = embed (R x)) ∧
      (∀ l j, ((basis.baseChange S).repr (R (basis.baseChange S j)) l) = ψ (K l j)) := by
  have hm' : M = B.map ψa := hm.trans (Matrix.ext fun l j => (hp (B l j)).symm)
  clear hm
  subst M
  intro E embed
  have hact := translatedEulerMatrices_action_of_ambient e v B K ι hinj ψa κ F hF
    (by simp only [hi]; exact hflip) (by simp only [hi]; exact hK)
  have hcols : ∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l := by
    intro j
    exact (hact j).trans (Finset.sum_congr rfl fun l _ =>
      congrArg (fun c : S => c ⊗ₜ[ℂ] v l) (hp (K l j)))
  subst v
  exact ⟨hcols, translatedEulerMatricesInvariantRange basis i E (K.map ψ) hcols⟩

/-- A uniquely represented translation of the full Euler matrix induces
the entrywise translation on each of the two Hodge subspaces. -/
theorem translatedEulerCompare_of_represents
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
    {MY σ : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    {push : ↥(effectiveNumericalCurveClasses Y.structureMap) →+ MY}
    {exponent : ↥(effectiveNumericalCurveClasses Y.structureMap) →+ ℤ}
    {pairing : Fin m → ↥(effectiveNumericalCurveClasses Y.structureMap) →+ ℂ}
    {bulk : Option {i : Fin (s + 1) // m < i.val} → Series[σ,energy]}
    {divisor : Fin m → Series[σ,energy]} {constant : Fin m → ℂ}
    (ψ : EulerRings[Y,A,hA,s,m,hms,hdeg].finiteHomogeneous →+* Series[σ,energy])
    (hψ : IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses Y.structureMap A)
      energy EulerRings[Y,A,hA,s,m,hms,hdeg].finiteHomogeneous push exponent pairing
      bulk divisor constant ψ)
    (Rep : Matrix (Fin (L + 1)) (Fin (L + 1)) Series[σ,energy] → Prop)
    (hrep : Rep ((translatedEulerAmbientMatrixChosen Y A hA s m hms φ deg hφ hunit hdeg2 hdeg
      L φQ eQ hQ).map ψ))
    (huniq : ∀ M M', Rep M → Rep M' → M = M') :
    let S := Series[σ,energy]
    letI : CommRing S := MvPowerSeries.instCommRing
    letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
    letI : SMul ℂ S := Algebra.toSMul
    letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
    letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
    let e := (quantumPoincareBasis Y φQ).1
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    (∃ M, Rep M) ∧ ∀ M, Rep M →
      let E := Matrix.toLin (e.baseChange S) (e.baseChange S) M
      ∀ (weightTwo : Bool) (J : Type) [Fintype J],
        let U := if weightTwo then (hodgeClassSpaces Y).1.2 else (hodgeClassSpaces Y).1.1
        ∀ (basis : Module.Basis J ℂ U)
          (K : Matrix J J EulerRings[Y,A,hA,s,m,hms,hdeg].finiteHomogeneous),
          let toV := complexPointULiftToBetti Y.over
          let v := fun j => toV (basis j).val
          let embed := LinearMap.lTensor S (toV.toLinearMap.comp U.subtype)
          IsScalarExtensionMatrix (k := ℂ) κ v (fun l j => (K l j).val) →
            (∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l) ∧
            (∀ x ∈ LinearMap.range embed, E x ∈ LinearMap.range embed) ∧
            ∃ F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
              (∀ x, E (embed x) = embed (F x)) ∧
              (∀ l j, ((basis.baseChange S).repr (F (basis.baseChange S j)) l) = ψ (K l j)) := by
  intro S e κ
  let : CommRing S := MvPowerSeries.instCommRing
  let : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
  let : SMul ℂ S := Algebra.toSMul
  let : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
  let : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
  let B := translatedEulerAmbientMatrixChosen Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ
  refine ⟨⟨B.map ψ, hrep⟩, fun M hM => ?_⟩
  let rings := EulerRings[Y,A,hA,s,m,hms,hdeg]
  obtain ⟨inst, ι, ψa, hi, hp, hinj, _⟩ :=
    translatedEulerFiniteHomogeneousScalarPackaging
      (energyOnEffectiveNumericalClasses Y.structureMap A) energy _ _ rings
      rings.finiteHomogeneous le_rfl push exponent pairing bulk divisor constant ψ hψ
  let : Algebra ℂ ↥rings.finiteHomogeneous := inst
  intro E weightTwo J _ U basis K toV v embed hK
  have hEq := huniq M (B.map ψ) hM hrep
  have hFlip := translatedEulerAmbientMatrixChosen_flip Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ
  have hScalar := scalarFirstEulerOperator_one_tmul Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let i := toV.toLinearMap.comp U.subtype
  have hv : v = fun j => i (basis j) := rfl
  have htransport := translatedEulerSubringAction (S := S) (U := ↥U) (J := J)
    (I := Fin (L + 1)) rings.finiteHomogeneous ι hi hinj ψ ψa hp e basis i v hv B K κ
    (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
  have hcols := htransport hScalar hFlip hK M hEq
  exact hcols

end HodgeAtoms
