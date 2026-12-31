module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective space over a field is integral and connected

Stacks Project, Lemma 33.34.1 (tag 0B2P) and Definition 33.3.1 (tag 020D):
`Proj k[T_0, ..., T_n]` (total-degree grading) is integral, hence connected.
-/

@[expose] public section

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety

universe u

@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected"]
theorem integral_connected (k : Type u) [Field k] (n : ℕ) :
    IsIntegral (Proj (homogeneousSubmodule (Fin (n + 1)) k)) ∧
      ConnectedSpace (Proj (homogeneousSubmodule (Fin (n + 1)) k)) := by
  have hX : (X 0 : MvPolynomial (Fin (n + 1)) k) ∈ homogeneousSubmodule (Fin (n + 1)) k 1 :=
    isHomogeneous_X k 0
  have hirr : ¬ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) k) ≤ ⊥ := by
    intro hle
    have hmem : (X 0 : MvPolynomial (Fin (n + 1)) k) ∈
        HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ hX (by norm_num)]
    have := hle hmem
    exact (X_ne_zero (R := k) (0 : Fin (n + 1))) (by
      have h2 : (X 0 : MvPolynomial (Fin (n + 1)) k) ∈ (⊥ : Ideal (MvPolynomial (Fin (n + 1)) k)) :=
        this
      simpa only [Ideal.mem_bot] using h2)
  set 𝒜 := homogeneousSubmodule (Fin (n + 1)) k with h𝒜
  let g : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := ⊥
      isPrime := by simpa using (inferInstance : (⊥ : Ideal (MvPolynomial (Fin (n + 1)) k)).IsPrime)
      not_irrelevant_le := hirr }
  have hint : IsIntegral (Proj 𝒜) := by
    have hne : Nonempty (Proj 𝒜) := ⟨g⟩
    have hirr' : IrreducibleSpace (Proj 𝒜) := by
      have hcl : closure ({g} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
        refine Set.eq_univ_of_forall fun y => ?_
        rw [← ProjectiveSpectrum.le_iff_mem_closure]
        show (⊥ : HomogeneousIdeal 𝒜) ≤ y.asHomogeneousIdeal
        exact bot_le
      have := (isIrreducible_singleton (x := g)).closure
      rw [hcl] at this
      exact { isPreirreducible_univ := this.2, toNonempty := hne }
    have hred : IsReduced (Proj 𝒜) := by
      refine @isReduced_of_isReduced_stalk _ ?_
      intro x
      have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
      have hinj : Function.Injective
          (algebraMap (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
            (Localization.AtPrime x.asHomogeneousIdeal.toIdeal)) :=
        HomogeneousLocalization.val_injective _
      have : IsReduced (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
        isReduced_of_injective _ hinj
      exact isReduced_of_injective (Proj.stalkIso' 𝒜 x).toRingHom (Proj.stalkIso' 𝒜 x).injective
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  exact ⟨hint, inferInstance⟩
