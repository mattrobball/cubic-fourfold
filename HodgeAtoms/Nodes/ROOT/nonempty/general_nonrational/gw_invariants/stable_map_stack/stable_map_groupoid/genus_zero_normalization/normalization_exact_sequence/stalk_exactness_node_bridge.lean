module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.FieldTheory.TranscendentalSeparable
import StacksFrontier.AlgebraicGeometry.AffinePushforwardStalk.Basic
import StacksFrontier.AlgebraicGeometry.Curves.Node.Algebra
import StacksFrontier.AlgebraicGeometry.Curves.NodeNormalizationExactSequence

public section

open AlgebraicGeometry IsLocalRing

namespace HodgeAtoms

universe u

/-- Ring-level normalization exact sequence at a node over an algebraically closed field:
if the maximal-ideal completion of a Noetherian local `k`-algebra `A` with residue field `k`
is isomorphic to `k[[u,v]]/(uv)`, and `ε₁ ≠ ε₂ : A' →ₐ[k] k` agree on `A`, then
`0 → A → A' → k → 0` (with second map `t ↦ ε₁ t - ε₂ t`) is exact. -/
public theorem exact_integralClosure_of_completion_node
    (k : Type u) [Field k] [IsAlgClosed k]
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
    (hres : Function.Bijective (algebraMap k (IsLocalRing.ResidueField A)))
    (e : AdicCompletion (IsLocalRing.maximalIdeal A) A ≃ₐ[k]
      (MvPowerSeries (Fin 2) k ⧸ Ideal.span
        ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
          MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
          Set (MvPowerSeries (Fin 2) k))))
    (ε₁ ε₂ : ↥(integralClosure A (FractionRing A)) →ₐ[k] k)
    (hagree : ∀ a : A,
      ε₁ (algebraMap A ↥(integralClosure A (FractionRing A)) a) =
        ε₂ (algebraMap A ↥(integralClosure A (FractionRing A)) a))
    (hne : ε₁ ≠ ε₂) :
    Function.Injective (algebraMap A ↥(integralClosure A (FractionRing A))) ∧
      Function.Surjective
        (fun t : ↥(integralClosure A (FractionRing A)) => ε₁ t - ε₂ t) ∧
      ∀ t : ↥(integralClosure A (FractionRing A)),
        ε₁ t - ε₂ t = 0 ↔
          t ∈ Set.range (algebraMap A ↥(integralClosure A (FractionRing A))) := by
  let eRes : k ≃ₐ[k] IsLocalRing.ResidueField A :=
    AlgEquiv.ofBijective (Algebra.ofId k (IsLocalRing.ResidueField A)) hres
  let E : MvPowerSeries (Fin 2) k ≃ₐ[k] MvPowerSeries (Fin 2) (IsLocalRing.ResidueField A) :=
    AlgEquiv.ofBijective (MvPowerSeries.mapAlgHom (σ := Fin 2) eRes.toAlgHom)
      ⟨fun f g h => by
          ext n
          apply eRes.injective
          simpa [MvPowerSeries.mapAlgHom_apply] using congrArg (MvPowerSeries.coeff n) h,
       fun g => ⟨MvPowerSeries.map (σ := Fin 2) eRes.symm.toRingHom g, by
          ext n
          simp [MvPowerSeries.mapAlgHom_apply]⟩⟩
  have hQ : E (MvPowerSeries.X (σ := Fin 2) (R := k) 0 * MvPowerSeries.X 1) =
      Stacks.Curves.nodalBinaryQuadratic (0 : IsLocalRing.ResidueField A) 1 0 := by
    change MvPowerSeries.map (σ := Fin 2) eRes.toRingHom
      (MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
    simp [Stacks.Curves.nodalBinaryQuadratic]
  have hI : Ideal.span {Stacks.Curves.nodalBinaryQuadratic (0 : IsLocalRing.ResidueField A) 1 0} =
      (Ideal.span ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 * MvPowerSeries.X 1} :
        Set (MvPowerSeries (Fin 2) k))).map E.toRingEquiv.toRingHom := by
    rw [Ideal.map_span]
    simp [hQ]
  have hcomp : Stacks.Curves.HasNodalCompletion k A :=
    ⟨0, 1, 0, by simp, ⟨e.trans (Ideal.quotientEquivAlg _ _ E hI)⟩⟩
  have hsep : Algebra.IsTranscendentalSeparable k (IsLocalRing.ResidueField A) := inferInstance
  have hnodal : Stacks.Curves.IsNodalAlgebra k A :=
    ((Stacks.Curves.isNodalAlgebra_tfae k A).out 3 1).mp (And.intro hsep hcomp)
  exact Stacks.Curves.exact_integralClosure_of_isNodalAlgebra k A hnodal ε₁ ε₂ hagree hne

/-- For an affine morphism `f : Y ⟶ X`, an affine open `U` of `X` and `x ∈ U`, the stalk at `x`
of `f_* 𝒪_Y` is the localization of `Γ(Y, f⁻¹U)` at the image of `p_x ⊆ Γ(X, U)`. -/
public theorem isLocalization_pushforwardStalk_of_isAffineHom
    {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI : Algebra Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    letI : Algebra Γ(Y, f ⁻¹ᵁ U) ((f.base _* Y.presheaf).stalk x) :=
      ((f.base _* Y.presheaf).germ U x hx).hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid Γ(Y, f ⁻¹ᵁ U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) ((f.base _* Y.presheaf).stalk x) :=
  Stacks.AlgebraicGeometry.IsAffineOpen.isLocalization_pushforwardStalk (hU := hU) f hx

end HodgeAtoms
