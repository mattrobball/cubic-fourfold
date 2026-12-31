module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct BigOperators MonObj

namespace HodgeAtoms

open QRR

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Unfolding equation for `stageBasisCoordinates`. -/
@[blueprint "HodgeAtoms.stageBasisCoordinates_def"]
theorem stageBasisCoordinates_def {Γ J ν M : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (n : ℕ) (s : EulerStage ω degx pos n) (h : M) :
    stageBasisCoordinates ω degx pos b n s h =
      ∑ j, (s * laurentToEulerStage ω degx pos n (Polynomial.toLaurent (b.repr h j))) ⊗ₜ[ℂ]
        Finsupp.single j 1 := by
  rfl

/-- Unfolding equivalence for `IsBigJStageFamily`. -/
@[blueprint "HodgeAtoms.isBigJStageFamily_iff"]
theorem isBigJStageFamily_iff {Γ J ν M : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M) (one : M)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (a : Γ → (J →₀ ℕ) → ℤ → M) :
    IsBigJStageFamily degΓ ω degx pos b deg bd one corr a ↔
      ∃ t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n,
        (∀ n, eulerLoopTransition ω degx pos (ν →₀ ℂ) n (t (n + 1)) = t n) ∧
        (∀ n, t n ∈ Submodule.span ℂ
          {u | ∃ (d : Γ) (m : J →₀ ℕ) (l k : ℕ) (v : ν →₀ ℂ),
            (∀ i ∈ v.support, Even (degΓ d + m.sum (fun j r => (r : ℤ) * degx j) + (deg i : ℤ))) ∧
            u = (HahnSeries.single (k : ℤ) (eulerStageMonomial ω degx pos n d m *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l : ℤ))) :
                LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v}) ∧
        t 0 = 0 ∧
        ∀ (n : ℕ) (k : ℤ),
          ∑ᶠ p : Γ × (J →₀ ℕ), stageBasisCoordinates ω degx pos b n
              (eulerStageMonomial ω degx pos n p.1 p.2) (a p.1 p.2 k) =
            (if k = 1 then stageBasisCoordinates ω degx pos b n 1 one else 0) +
              eulerLoopCoeff ω degx pos (ν →₀ ℂ) n k (t n) +
              if k < 0 then ∑ i, stageBasisCoordinates ω degx pos b n
                (equivariantBigJStageCoefficient degΓ ω degx pos deg corr n (t n) (-k - 1).toNat i)
                (bd i) else 0 := by
  rfl

/-- Unfolding equation for `basisCorrelatorExtension`. -/
@[blueprint "HodgeAtoms.basisCorrelatorExtension_def"]
theorem basisCorrelatorExtension_def {Γ ν : Type} [Fintype ν]
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (m : ℕ) (d : Γ) (a : Fin m → ν →₀ ℂ) (k : Fin m → ℕ) :
    basisCorrelatorExtension corr m d a k =
      ∑ i : Fin m → ν, (∏ j, a j (i j)) • Polynomial.toLaurent (corr m d i k) := by
  rfl

/-- Unfolding equation for `equivariantBigJStageCoefficient`. -/
@[blueprint "HodgeAtoms.equivariantBigJStageCoefficient_def"]
theorem equivariantBigJStageCoefficient_def {Γ J ν : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype ν] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (deg : ν → ℕ)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → Polynomial ℂ)
    (n : ℕ) (t : EulerLoopStage ω degx pos (ν →₀ ℂ) n) (k₀ : ℕ) (i : ν) :
    equivariantBigJStageCoefficient degΓ ω degx pos deg corr n t k₀ i =
      eulerStageTwist ω degx pos degΓ (deg i) n
        (∑ᶠ a ∈ {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
            ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)},
          (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
            Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
            eulerStageCorrelator ω degx pos degΓ (basisCorrelatorExtension corr)
              Finsupp.basisSingleOne deg n a.2.1
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
                (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) t)
                (1 ⊗ₜ[ℂ] Finsupp.single i 1))
              (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀)) := by
  rfl

/-- Unfolding equivalence for `IsEquivariantBigJPoint`. -/
@[blueprint "HodgeAtoms.isEquivariantBigJPoint_iff"]
theorem isEquivariantBigJPoint_iff (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (A : InvertibleSheaf Y.over.left) {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ)
    (fam : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :
    IsEquivariantBigJPoint Y A degx pos fam ↔
      let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
      letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∃ (N : ℕ) (b : Module.Basis (Fin N) (Polynomial ℂ) M) (deg : Fin N → ℕ) (bd : Fin N → M)
        (corr : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom → (Fin m → Fin N) →
          (Fin m → ℕ) → Polynomial ℂ)
        (a : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) → ℤ → M),
        (∀ i k, k ≠ deg i → (b i) k = 0) ∧
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) ∧
        (∀ m d, (d ≠ 0 ∨ 3 ≤ m) → ∀ i k,
          IsGeometricBorelDescendantValue Y m d (fun l => b (i l)) k (corr m d i k)) ∧
        (∀ d m, BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ (fam d m) (a d m)) ∧
        IsBigJStageFamily (novikovDegree Y) (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
          b deg bd 1 corr a := by
  rfl

/-- Unfolding equation for `liftedTorusModObj`. -/
@[blueprint "HodgeAtoms.liftedTorusModObj_def"]
theorem liftedTorusModObj_def (Y : Over S) [ModObj (T).X Y] :
    liftedTorusModObj Y =
      let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
      let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
        (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
      Mod.scalarRestriction (character ≫ cocharacter).hom.hom Y := by
  rfl

end HodgeAtoms
