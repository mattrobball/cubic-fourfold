module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.IntegralModel
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Points of the dense torus of an affine toric scheme
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.Toric

namespace HodgeAtoms

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {σ : PointedCone ℝ V}

/-- The image of the toric scheme of the face of `σ` cut out by the character `m` is the locus where
the monomial of `m` is invertible. -/
private theorem range_faceMap_of_eq (hi : IsIntegralLattice i) (hσ : σ.FG)
    {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) (m : dualSemigroup hi σ)
    (h : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter (m : N →+ ℤ))) = τ) :
    Set.range (faceAffineToricSchemeMap hi hτ) =
      (PrimeSpectrum.basicOpen (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) :
        Set (PrimeSpectrum (affineCoordinateRing hi σ))) := by
  subst h
  exact range_faceAffineToricSchemeMap hi hσ m

/-- On the toric scheme of the zero cone all monomials of `σ` are invertible. -/
private theorem faceMap_bot_mem_basicOpen (hi : IsIntegralLattice i)
    (hτ : (⊥ : PointedCone ℝ V).IsFaceOf σ) (m : dualSemigroup hi σ)
    (t : affineToricScheme hi (⊥ : PointedCone ℝ V)) :
    faceAffineToricSchemeMap hi hτ t ∈
      (PrimeSpectrum.basicOpen (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) :
        Set (PrimeSpectrum (affineCoordinateRing hi σ))) := by
  rw [faceAffineToricSchemeMap_def]
  change faceAffineCoordinateRingMap hi hτ (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ∉
    PrimeSpectrum.asIdeal t
  rw [faceAffineCoordinateRingMap_single]
  have hneg : -(m : N →+ ℤ) ∈ dualSemigroup hi (⊥ : PointedCone ℝ V) := by
    rw [dualSemigroup_bot]
    exact AddSubmonoid.mem_top _
  have hu : IsUnit (MonoidAlgebra.single (Multiplicative.ofAdd
      (⟨m, dualSemigroup_anti hi hτ.le m.property⟩ : dualSemigroup hi (⊥ : PointedCone ℝ V)))
        (1 : ℂ)) := by
    refine IsUnit.of_mul_eq_one (MonoidAlgebra.single (Multiplicative.ofAdd ⟨_, hneg⟩) 1) ?_
    rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, one_mul, MonoidAlgebra.one_def]
    exact congrArg (fun a => MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℂ))
      (Subtype.ext (add_neg_cancel (m : N →+ ℤ)))
  exact fun h => t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

/-- A point of the affine toric scheme of `σ` lies in the dense torus exactly when all monomials
are invertible at it. -/
private theorem affineToricChartι_mem_range_denseTorusι_iff (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) (hne : Nonempty (Fan.ofCone hi hσ).cones)
    (y : affineToricScheme hi σ) :
    (Fan.ofCone hi hσ).affineToricChartι ⟨σ, (Fan.mem_ofCone_cones hi hσ).2 (.refl σ)⟩ y ∈
        Set.range ((Fan.ofCone hi hσ).denseTorusι hne) ↔
      ∀ m : dualSemigroup hi σ, y ∈
        (PrimeSpectrum.basicOpen (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) :
          Set (PrimeSpectrum (affineCoordinateRing hi σ))) := by
  have hbot : (⊥ : PointedCone ℝ V) ∈ (Fan.ofCone hi hσ).cones :=
    (Fan.ofCone hi hσ).bot_mem hne.some.property
  have hτ : (⊥ : PointedCone ℝ V).IsFaceOf σ := hσ.salient.bot_isFaceOf
  have hcomp : faceAffineToricSchemeMap hi hτ ≫ (Fan.ofCone hi hσ).affineToricChartι
      ⟨σ, (Fan.mem_ofCone_cones hi hσ).2 (.refl σ)⟩ =
        (Fan.ofCone hi hσ).affineToricChartι ⟨⊥, hbot⟩ :=
    (Fan.ofCone hi hσ).faceAffineToricSchemeMap_comp_affineToricChartι
      (τ := ⟨⊥, hbot⟩) (σ := ⟨σ, (Fan.mem_ofCone_cones hi hσ).2 (.refl σ)⟩) hτ
  rw [(Fan.ofCone hi hσ).denseTorusι_eq_affineToricChartι hne hbot, ← hcomp]
  constructor
  · rintro ⟨t, ht⟩ m
    rw [Scheme.Hom.comp_apply] at ht
    rw [← ((Fan.ofCone hi hσ).affineToricChartι _).isOpenEmbedding.injective ht]
    exact faceMap_bot_mem_basicOpen hi hτ m t
  · intro h
    obtain ⟨m, hm, hcut⟩ := hσ.rational.exists_mem_dualSemigroup_inf_ker_eq hi hτ
    have h1 := h ⟨m, hm⟩
    rw [← range_faceMap_of_eq hi hσ.fg hτ ⟨m, hm⟩ hcut] at h1
    obtain ⟨t, ht⟩ := h1
    exact ⟨t, by rw [Scheme.Hom.comp_apply, ht]⟩

/-- Let `κ₀` be a morphism from `X` to the spectrum of the algebra of the dual semigroup of a toric
cone `σ`. The image of a point `x` in the toric variety of `σ` lies in the dense torus exactly when
the pullbacks of all monomials are invertible at `x`. -/
theorem mem_range_denseTorusι_ofCone_iff (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (hne : Nonempty (Fan.ofCone hi hσ).cones) {X : Scheme.{0}}
    (κ₀ : X ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ (dualSemigroup hi σ)))) (x : X) :
    (κ₀ ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hi σ).inv.left ≫
        (Fan.ofCone hi hσ).affineToricChartι
          ⟨σ, (Fan.mem_ofCone_cones hi hσ).2 (.refl σ)⟩) x ∈
        Set.range ((Fan.ofCone hi hσ).denseTorusι hne) ↔
      ∀ m : dualSemigroup hi σ,
        x ∈ X.basicOpen (weightedSpecPullback κ₀ (AddMonoidAlgebra.single m 1)) := by
  rw [← Category.assoc, Scheme.Hom.comp_apply]
  refine (affineToricChartι_mem_range_denseTorusι_iff hi hσ hne _).trans (forall_congr' fun m => ?_)
  have h1 : weightedSpecPullback κ₀ (AddMonoidAlgebra.single m 1) = weightedSpecPullback
      (κ₀ ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
        (dualSemigroup hi σ)).symm.toRingHom))
      (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) := by
    rw [weightedSpecPullback_comp]
    exact congrArg (weightedSpecPullback κ₀)
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv_symm_single (R := ℂ) (Multiplicative.ofAdd m)
        (1 : ℂ)).symm
  rw [h1, affineToricSchemeIsoAddMonoidAlgebraSpec_inv_left, weightedSpecPullback_apply,
    ← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  rfl

end HodgeAtoms
