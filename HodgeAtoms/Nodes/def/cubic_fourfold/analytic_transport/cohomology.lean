module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Pullback along the natural biholomorphism in singular cohomology

Let `ψ_F : X_b(ℂ) ≃ₜ T_F` be the natural biholomorphism of
`def.cubic_fourfold.analytic_transport.biholomorphism`, from the complex points of the universal
cubic fiber at `b = [F]` to the projective zero set `T_F` of `F`; it is the unique homeomorphism
that is the ambient comparison with `ℙ⁵(ℂ)`.

Only the coefficient fields `K = ℚ` and `K = ℂ` are asserted. Singular cohomology is Tau Ceti's
(`TopCat.singularCohomology`), and pullback along `ψ_F` is `TopCat.singularCohomologyMap`. It is
an isomorphism in every degree since `ψ_F` is an isomorphism of spaces. With coefficients
`ModuleCat.of K K`, the graded cohomology ring is
`HodgeAtoms.singularCohomologyGSemiring` (product = Tau Ceti `TopCat.singularCup`, unit = class
of the constant cocycle `1`); pullback preserves products (`TopCat.singularCup_naturality`) and
the unit. The coefficient maps `j : Hᵏ(-, ℚ) → Hᵏ(-, ℂ)` and `β : Hᵏ(-, ℚ) ⊗[ℚ] ℂ → Hᵏ(-, ℂ)` are
those of `HodgeAtoms.rationalToComplexBettiCoefficients` (with Tau Ceti's lifted coefficients
`ULift ℚ`, `ULift ℂ`); pullback along `ψ_F` commutes with them by
`HodgeAtoms.singularCoefficientChange_naturality`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

/-- Pullback along the natural biholomorphism `ψ_F : X_b(ℂ) ≃ₜ T_F` is a graded-ring isomorphism
of singular cohomology with coefficients in `ℚ` and in `ℂ`. For `K = ℚ` and for `K = ℂ`, and every
degree `k`, the pullback `Hᵏ(T_F, K) → Hᵏ(X_b(ℂ), K)` (Tau Ceti `TopCat.singularCohomologyMap`) is
an isomorphism; it sends the product (`TopCat.singularCup`, the graded ring
`singularCohomologyGSemiring`) of any two classes to the product of their images and the unit
class to the unit class. The pullback isomorphisms commute with the coefficient map
`j : Hᵏ(-, ℚ) → Hᵏ(-, ℂ)` and with its `ℂ`-linear extension `β : Hᵏ(-, ℚ) ⊗[ℚ] ℂ → Hᵏ(-, ℂ)` of
`rationalToComplexBettiCoefficients`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.cohomology"]
theorem universalCubicFiber_cohomology_pullback (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (_hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom)
    (_hψ : IsAmbientComparison b (fun x => (ψ x).1)) :
    let X : TopCat.{0} := TopCat.of (ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)))
    let T : TopCat.{0} := cubicFourfoldComplexPoints F hF hhom
    let f : X ⟶ T := TopCat.ofHom ⟨ψ, ψ.continuous⟩
    let pull : ∀ (K : Type) [Field K] (n : ℕ),
        T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n ⟶
          X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n :=
      fun _ _ n ↦ TopCat.singularCohomologyMap f n
    let IsRingIso : ∀ (K : Type) [Field K], Prop := fun K _ ↦
      (∀ n, IsIso (pull K n)) ∧
      (∀ (p q : ℕ) (a : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
          (c : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q),
        (pull K (p + q)).hom (GradedMonoid.GMul.mul
            (A := fun n ↦ T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) a c) =
          GradedMonoid.GMul.mul
            (A := fun n ↦ X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
            ((pull K p).hom a) ((pull K q).hom c)) ∧
      (pull K 0).hom (GradedMonoid.GOne.one
          (A := fun n ↦ T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)) =
        GradedMonoid.GOne.one
          (A := fun n ↦ X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let BQ := ModuleCat.of ℚ (ULift.{0} ℚ)
    let BC := ModuleCat.of ℂ (ULift.{0} ℂ)
    let pullQ := fun n ↦ TopCat.singularCohomologyMap (R := BQ) (k := ℚ) (M := BQ) f n
    let pullC := fun n ↦ TopCat.singularCohomologyMap (R := BC) (k := ℂ) (M := BC) f n
    let j := fun (W : TopCat.{0}) ↦ (rationalToComplexBettiCoefficients W).1.2.1
    let β := fun (W : TopCat.{0}) ↦ (rationalToComplexBettiCoefficients W).1.2.2
    IsRingIso ℚ ∧ IsRingIso ℂ ∧
      (∀ n, IsIso (pullQ n)) ∧ (∀ n, IsIso (pullC n)) ∧
      (∀ n, pullQ n ≫ j X n = j T n ≫ R.map (pullC n)) ∧
      (∀ n (t : T.singularCohomology BQ ℚ BQ n ⊗[ℚ] ℂ),
        β X n (TensorProduct.map (pullQ n).hom LinearMap.id t) = (pullC n).hom (β T n t)) := by
  intro X T f pull IsRingIso R BQ BC pullQ pullC j β
  have hiso : IsIso f := ⟨⟨TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩,
    TopCat.hom_ext (ContinuousMap.ext fun a ↦ ψ.symm_apply_apply a),
    TopCat.hom_ext (ContinuousMap.ext fun a ↦ ψ.apply_symm_apply a)⟩⟩
  have hring : ∀ (K : Type) [Field K], IsRingIso K := by
    intro K _
    refine ⟨fun n ↦ ?_, fun p q a c ↦ ?_, ?_⟩
    · exact (inferInstance : IsIso ((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
        (ModuleCat.of K K) n).map f.op))
    · exact (TopCat.singularCup_naturality f K (λ_ _).inv (λ_ _).hom p q (p + q) rfl a c).symm
    · let φ := TopCat.singularCochainComplexMap (R := ModuleCat.of K K) (k := K)
        (M := ModuleCat.of K K) f
      have hπ := congrArg (fun h ↦ h.hom (T.constSingularCocycle K (𝟙 (ModuleCat.of K K))))
        (HomologicalComplex.homologyπ_naturality φ 0)
      refine hπ.trans ?_
      change (X.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
          ((HomologicalComplex.cyclesMap φ 0).hom
            (T.constSingularCocycle K (𝟙 (ModuleCat.of K K)))) =
        (X.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
          (X.constSingularCocycle K (𝟙 (ModuleCat.of K K)))
      congr 1
      apply (ModuleCat.mono_iff_injective
        ((X.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles 0)).1
        inferInstance
      have hi := congrArg (fun h ↦ h.hom (T.constSingularCocycle K (𝟙 (ModuleCat.of K K))))
        (HomologicalComplex.cyclesMap_i φ 0)
      refine hi.trans ?_
      change (φ.f 0).hom ((T.singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).iCycles 0 (T.constSingularCocycle K (𝟙 (ModuleCat.of K K)))) = _
      rw [TopCat.iCycles_constSingularCocycle, TopCat.iCycles_constSingularCocycle]
      change (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of K K)).f 0 ≫
        (TopCat.toSSet.obj T).constCochain (𝟙 (ModuleCat.of K K)) = _
      apply SSet.chainComplex_hom_ext
      intro σ
      rw [SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_constCochain,
        SSet.ιChainComplex_constCochain]
  have hN := (singularCoefficientChange_naturality (algebraMap ℚ ℂ) f).2
  have hj : ∀ (W : TopCat.{0}) n,
      j W n = (singularCoefficientChange (algebraMap ℚ ℂ) W).1.2 n :=
    fun W n ↦ (rationalToComplexBettiCoefficients W).2.2.1 n
  have hbeta : ∀ (W : TopCat.{0}) n (x : W.singularCohomology BQ ℚ BQ n) (z : ℂ),
      β W n (x ⊗ₜ[ℚ] z) = z • ((j W n).hom x : W.singularCohomology BC ℂ BC n) :=
    fun W n x z ↦ (rationalToComplexBettiCoefficients W).2.2.2 n x z
  have h1 : ∀ n, pullQ n ≫ j X n = j T n ≫ R.map (pullC n) := by
    intro n
    rw [hj, hj]
    exact hN n
  refine ⟨hring ℚ, hring ℂ, fun n ↦ ?_, fun n ↦ ?_, h1, fun n t ↦ ?_⟩
  · exact (inferInstance : IsIso ((TauCeti.singularCohomologyFunctor BQ ℚ BQ n).map f.op))
  · exact (inferInstance : IsIso ((TauCeti.singularCohomologyFunctor BC ℂ BC n).map f.op))
  induction t using TensorProduct.inductionOn with
  | tmul x z =>
    refine (hbeta X n ((pullQ n).hom x) z).trans ?_
    refine Eq.trans ?_ (congrArg (pullC n).hom (hbeta T n x z)).symm
    refine Eq.trans ?_ (map_smul (pullC n).hom z _).symm
    exact congrArg (z • ·) (congrArg (fun h ↦ h.hom x) (h1 n))
  | add a c ha hc =>
    refine (congrArg (β X n) (map_add _ a c)).trans ?_
    refine (map_add (β X n) _ _).trans ?_
    refine (congrArg₂ (· + ·) ha hc).trans ?_
    refine Eq.trans ?_ (congrArg (pullC n).hom (map_add (β T n) a c)).symm
    exact (map_add (pullC n).hom _ _).symm

end HodgeAtoms
