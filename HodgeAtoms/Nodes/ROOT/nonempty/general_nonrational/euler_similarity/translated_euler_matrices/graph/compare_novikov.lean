module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.restrict_subring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

attribute [local irreducible] degreewiseBulkCoordinateCompletion IsNovikovImage coneBulkCoefficient
  quantumPoincareBasis

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "EulerRings[" X "," L "," hL "," s "," m "," hms "," hdeg "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d L hL ℂ m s hms
     (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1))

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

local notation "NovikovLaurent[" X "," L "]" =>
  TauCeti.NovikovSeries (LaurentSeries ℂ) Effective[X]
    (energyOnEffectiveNumericalClasses (X).structureMap L)

/-- If the entries of the translated ambient Euler matrix are Novikov images of the entries of a
restricted Euler multiplication over the completed coefficient ring, every matrix of Novikov
images of that multiplication induces the entrywise translation on each of the two Hodge
subspaces. -/
theorem translatedEulerCompare_of_novikovImage
    (W : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (hA : IsAmple W.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces W).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree W p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients W.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of W.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of W.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
    (Y : SmoothProjectiveComplexVariety)
    (AY : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) {n : ℕ}
    {push : Effective[W] →+ Effective[Y]} {exponent : Effective[W] →+ ℤ}
    {pairing : Fin m → Effective[W] →+ ℂ}
    {bulk : Option {i : Fin (s + 1) // m < i.val} →
      MvPowerSeries (Fin (n + 1)) NovikovLaurent[Y,AY]}
    {divisor : Fin m → MvPowerSeries (Fin (n + 1)) NovikovLaurent[Y,AY]} {constant : Fin m → ℂ}
    (ψ : EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous →+*
      MvPowerSeries (Fin (n + 1)) NovikovLaurent[Y,AY])
    (hψ : IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses W.structureMap A)
      (energyOnEffectiveNumericalClasses Y.structureMap AY)
      EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous push exponent pairing
      bulk divisor constant ψ)
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (𝔸 : AlgCat ℂ) (toCompletion : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra data) (σ₀ : 𝔸 →ₐ[ℂ] 𝔸)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ) (emb : Effective[Y] →+ Amb)
    (hb : Fin (n + 1) → {a : ℕ // 0 < a}) (heven : ∀ H, Even (d (hb H)))
    (t : Fin (L + 1) → 𝔸)
    (star : (𝔸 ⊗[ℂ] (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j)) →+
      (𝔸 ⊗[ℂ] (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j)) →+
      (𝔸 ⊗[ℂ] (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j))) :
    let B := NovikovLaurent[Y,AY]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (n + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
    letI : SMul ℂ S := Algebra.toSMul
    letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
    letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
    let HC := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j
    let e : Module.Basis (Fin (L + 1)) ℂ HC := (quantumPoincareBasis W φQ).1
    let energy := energyOnEffectiveNumericalClasses Y.structureMap AY
    let c₁ : HC := DirectSum.of _ 2 (complexifiedTangentChernClass W)
    let Euler := TensorProduct.comm ℂ HC 𝔸 (pullbackEulerField 𝔸 c₁ e eQ t)
    let κ := restrictedQuantumEulerOperator W A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let represents (M : Matrix (Fin (L + 1)) (Fin (L + 1)) S) :=
      ∀ l j, IsNovikovImage data lc m₀ emb energy hb heven
        (toCompletion (σ₀ ((e.baseChange 𝔸).repr
          (star Euler ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l))) (M l j)
    (∀ l j, IsNovikovImage data lc m₀ emb energy hb heven
        (toCompletion (σ₀ ((e.baseChange 𝔸).repr
          (star Euler ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l)))
        (ψ (translatedEulerAmbientMatrixChosen W A hA s m hms φ deg hφ hunit hdeg2 hdeg
          L φQ eQ hQ l j))) →
    (∃ M, represents M) ∧ ∀ M, represents M →
      let E : Module.End S (S ⊗[ℂ] HC) := Matrix.toLin (e.baseChange S) (e.baseChange S) M
      ∀ (weightTwo : Bool) (J : Type) [Fintype J],
        let U := if weightTwo then (hodgeClassSpaces W).1.2 else (hodgeClassSpaces W).1.1
        ∀ (basis : Module.Basis J ℂ U)
          (K : Matrix J J EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous),
          let toV := complexPointULiftToBetti W.over
          let v := fun j => toV (basis j).val
          let embed := LinearMap.lTensor S (toV.toLinearMap.comp U.subtype)
          IsScalarExtensionMatrix (k := ℂ) κ v (fun l j => (K l j).val) →
            (∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l) ∧
            (∀ x ∈ LinearMap.range embed, E x ∈ LinearMap.range embed) ∧
            ∃ F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
              (∀ x, E (embed x) = embed (F x)) ∧
              (∀ l j, ((basis.baseChange S).repr (F (basis.baseChange S j)) l) = ψ (K l j)) := by
  intro B S HC e energy c₁ Euler κ represents hx
  exact translatedEulerCompare_of_represents W A hA s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ
    energy ψ hψ represents hx
    (fun _ _ h h' => Matrix.ext fun l j => isNovikovImage_unique (h l j) (h' l j))

/-- If the entries of the translated ambient Euler matrix are Novikov images of the entries of a
restricted Euler multiplication over the completed coefficient ring, every matrix of Novikov
images of that multiplication induces the entrywise translation on each of the two Hodge
subspaces. Here the coefficient map is the restriction of one defined on the polynomial subring. -/
theorem translatedEulerCompare_of_novikovImage_polynomial
    (W : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf W.scheme)
    (hA : IsAmple W.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces W).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree W p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients W.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of W.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of W.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint W.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a)
    (Y : SmoothProjectiveComplexVariety)
    (AY : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) {n : ℕ}
    {push : Effective[W] →+ Effective[Y]} {exponent : Effective[W] →+ ℤ}
    {pairing : Fin m → Effective[W] →+ ℂ}
    {bulk : Option {i : Fin (s + 1) // m < i.val} →
      MvPowerSeries (Fin (n + 1)) NovikovLaurent[Y,AY]}
    {divisor : Fin m → MvPowerSeries (Fin (n + 1)) NovikovLaurent[Y,AY]} {constant : Fin m → ℂ}
    (ψ : EulerRings[W,A,hA,s,m,hms,hdeg].polynomial →+*
      MvPowerSeries (Fin (n + 1)) NovikovLaurent[Y,AY])
    (hψ : IsTranslatedEulerCoefficientMap (energyOnEffectiveNumericalClasses W.structureMap A)
      (energyOnEffectiveNumericalClasses Y.structureMap AY)
      EulerRings[W,A,hA,s,m,hms,hdeg].polynomial push exponent pairing
      bulk divisor constant ψ)
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (𝔸 : AlgCat ℂ) (toCompletion : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra data) (σ₀ : 𝔸 →ₐ[ℂ] 𝔸)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ) (emb : Effective[Y] →+ Amb)
    (hb : Fin (n + 1) → {a : ℕ // 0 < a}) (heven : ∀ H, Even (d (hb H)))
    (t : Fin (L + 1) → 𝔸)
    (star : (𝔸 ⊗[ℂ] (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j)) →+
      (𝔸 ⊗[ℂ] (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j)) →+
      (𝔸 ⊗[ℂ] (⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j))) :
    let B := NovikovLaurent[Y,AY]
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (n + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    letI : AddCommMonoid S := (inferInstance : Semiring S).toAddCommMonoid
    letI : SMul ℂ S := Algebra.toSMul
    letI : Module ℂ S := Algebra.toModule (R := ℂ) (A := S)
    letI : SMulCommClass ℂ S S := Algebra.to_smulCommClass (R := ℂ) (A := S)
    let HC := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint W.over)) j
    let e : Module.Basis (Fin (L + 1)) ℂ HC := (quantumPoincareBasis W φQ).1
    let energy := energyOnEffectiveNumericalClasses Y.structureMap AY
    let c₁ : HC := DirectSum.of _ 2 (complexifiedTangentChernClass W)
    let Euler := TensorProduct.comm ℂ HC 𝔸 (pullbackEulerField 𝔸 c₁ e eQ t)
    let κ := restrictedQuantumEulerOperator W A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let represents (M : Matrix (Fin (L + 1)) (Fin (L + 1)) S) :=
      ∀ l j, IsNovikovImage data lc m₀ emb energy hb heven
        (toCompletion (σ₀ ((e.baseChange 𝔸).repr
          (star Euler ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l))) (M l j)
    (∀ l j, IsNovikovImage data lc m₀ emb energy hb heven
        (toCompletion (σ₀ ((e.baseChange 𝔸).repr
          (star Euler ((1 : 𝔸) ⊗ₜ[ℂ] e j)) l)))
        ((ψ.comp (Subring.inclusion EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous_le_polynomial))
          (translatedEulerAmbientMatrixChosen W A hA s m hms φ deg hφ hunit hdeg2 hdeg
          L φQ eQ hQ l j))) →
    (∃ M, represents M) ∧ ∀ M, represents M →
      let E : Module.End S (S ⊗[ℂ] HC) := Matrix.toLin (e.baseChange S) (e.baseChange S) M
      ∀ (weightTwo : Bool) (J : Type) [Fintype J],
        let U := if weightTwo then (hodgeClassSpaces W).1.2 else (hodgeClassSpaces W).1.1
        ∀ (basis : Module.Basis J ℂ U)
          (K : Matrix J J EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous),
          let toV := complexPointULiftToBetti W.over
          let v := fun j => toV (basis j).val
          let embed := LinearMap.lTensor S (toV.toLinearMap.comp U.subtype)
          IsScalarExtensionMatrix (k := ℂ) κ v (fun l j => (K l j).val) →
            (∀ j, E ((1 : S) ⊗ₜ[ℂ] v j) = ∑ l, (ψ.comp (Subring.inclusion EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous_le_polynomial)) (K l j) ⊗ₜ[ℂ] v l) ∧
            (∀ x ∈ LinearMap.range embed, E x ∈ LinearMap.range embed) ∧
            ∃ F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
              (∀ x, E (embed x) = embed (F x)) ∧
              (∀ l j, ((basis.baseChange S).repr (F (basis.baseChange S j)) l) = (ψ.comp (Subring.inclusion EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous_le_polynomial)) (K l j)) := by
  exact translatedEulerCompare_of_novikovImage W A hA s m hms φ deg hφ hunit hdeg2 hdeg
    L φQ eQ hQ Y AY _
    (IsTranslatedEulerCoefficientMap.restrictSubring
      EulerRings[W,A,hA,s,m,hms,hdeg].finiteHomogeneous_le_polynomial hψ)
    data 𝔸 toCompletion σ₀ lc m₀ emb hb heven t star

end HodgeAtoms
