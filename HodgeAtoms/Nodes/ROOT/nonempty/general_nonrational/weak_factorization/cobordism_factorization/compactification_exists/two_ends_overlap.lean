module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_iso

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Over an open where the centre is trivial and `f` is an isomorphism, the two pieces of the
two-ended model meet over every point. -/
theorem exists_common_point_of_two_ends {X₁ X₂ Pl W L0 L1 : Scheme.{0}} (f : X₁ ⟶ X₂) (r : Pl ⟶ X₂)
    (j0 j1 : AffineSpace PUnit X₂ ⟶ Pl) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (hj0 : j0 ≫ r = AffineSpace PUnit X₂ ↘ X₂) (t0 : X₂ ⟶ Pl)
    (ht0 : t0 = AffineSpace.homOfVector (𝟙 X₂) 0 ≫ j0) (hr1 : Set.range j1 = (Set.range t0)ᶜ)
    (J : X₂.IdealSheafData) (V : X₂.Opens) (hJ : J.comap V.ι = ⊤) [IsIso (f ∣_ V)]
    (ρ : W ⟶ Pl) (k0 : L0 ⟶ W) (k1 : L1 ⟶ W) (p0 : L0 ⟶ X₁) (hp0 : p0 ≫ f = (k0 ≫ ρ) ≫ r)
    (i : L1 ⟶ AffineSpace PUnit X₂) [IsIso i] (hpb : IsPullback k1 i ρ j1)
    (hcover : ∀ a : AffineSpace PUnit X₂, (AffineSpace PUnit X₂ ↘ X₂) a ∉ J.support →
      j0 a ∈ Set.range (k0 ≫ ρ))
    (u : X₁) (hu : f u ∈ V) : ∃ (a : L0) (b : L1), k0 a = k1 b ∧ p0 a = u := by
  have hfuJ : f u ∉ J.support := by
    intro h
    have h1 : (J.comap V.ι).support = ⊥ := by
      rw [hJ, Scheme.IdealSheafData.support_top]
    rw [Scheme.IdealSheafData.support_comap] at h1
    have h2 : (⟨f u, hu⟩ : V.toScheme) ∈ (⊥ : TopologicalSpace.Closeds V.toScheme) := by
      rw [← h1]
      exact h
    exact h2
  let one : X₂ ⟶ AffineSpace PUnit X₂ := AffineSpace.homOfVector (𝟙 X₂) (fun _ => 1)
  let zero : X₂ ⟶ AffineSpace PUnit X₂ := AffineSpace.homOfVector (𝟙 X₂) 0
  have hone : ∀ y : X₂, (AffineSpace PUnit X₂ ↘ X₂) (one y) = y := fun y =>
    congrArg (fun q : X₂ ⟶ X₂ => q y) (AffineSpace.homOfVector_over (𝟙 X₂) (fun _ => 1))
  have hzero : ∀ y : X₂, (AffineSpace PUnit X₂ ↘ X₂) (zero y) = y := fun y =>
    congrArg (fun q : X₂ ⟶ X₂ => q y) (AffineSpace.homOfVector_over (𝟙 X₂) 0)
  have hne : ∀ y y' : X₂, zero y' ≠ one y := by
    intro y y' h
    have hy : y' = y := by rw [← hzero y', h, hone]
    subst hy
    have h1 : one y' ∈ (AffineSpace PUnit X₂).basicOpen (AffineSpace.coord X₂ PUnit.unit) := by
      change y' ∈ one ⁻¹ᵁ (AffineSpace PUnit X₂).basicOpen (AffineSpace.coord X₂ PUnit.unit)
      rw [Scheme.preimage_basicOpen_top, AffineSpace.homOfVector_appTop_coord,
        Scheme.basicOpen_of_isUnit _ isUnit_one]
      trivial
    have h0 : y' ∈ zero ⁻¹ᵁ
        (AffineSpace PUnit X₂).basicOpen (AffineSpace.coord X₂ PUnit.unit) := by
      change zero y' ∈ (AffineSpace PUnit X₂).basicOpen (AffineSpace.coord X₂ PUnit.unit)
      rw [h]
      exact h1
    rw [Scheme.preimage_basicOpen_top, AffineSpace.homOfVector_appTop_coord, Pi.zero_apply,
      Scheme.basicOpen_zero] at h0
    exact h0
  obtain ⟨q, hq⟩ := hcover (one (f u)) (by rw [hone]; exact hfuJ)
  have hnot : (k0 ≫ ρ) q ∈ j1.opensRange := by
    change (k0 ≫ ρ) q ∈ Set.range j1
    rw [hr1, hq]
    rintro ⟨y, hy⟩
    rw [ht0] at hy
    exact hne (f u) y (j0.isOpenEmbedding.injective hy)
  have hiso := isIso_morphismRestrict_opensRange_of_isPullback hpb
  obtain ⟨b, hb⟩ : k0 q ∈ Set.range k1 := hiso.2 hnot
  refine ⟨q, b, hb.symm, ?_⟩
  have hfp : f (p0 q) = f u := by
    have h1 : f (p0 q) = r ((k0 ≫ ρ) q) := congrArg (fun g : L0 ⟶ X₂ => g q) hp0
    have h2 : r (j0 (one (f u))) = (AffineSpace PUnit X₂ ↘ X₂) (one (f u)) :=
      congrArg (fun g : AffineSpace PUnit X₂ ⟶ X₂ => g (one (f u))) hj0
    rw [h1, hq, h2, hone]
  have m0 : p0 q ∈ f ⁻¹ᵁ V := by
    change f (p0 q) ∈ V
    rw [hfp]
    exact hu
  have h : (f ∣_ V) ⟨p0 q, m0⟩ = (f ∣_ V) ⟨u, hu⟩ := by
    apply Subtype.ext
    refine Eq.trans (morphismRestrict_base_coe f V ⟨p0 q, m0⟩) ?_
    refine Eq.trans ?_ (morphismRestrict_base_coe f V ⟨u, hu⟩).symm
    exact hfp
  exact congrArg Subtype.val ((f ∣_ V).isOpenEmbedding.injective h)

end HodgeAtoms
