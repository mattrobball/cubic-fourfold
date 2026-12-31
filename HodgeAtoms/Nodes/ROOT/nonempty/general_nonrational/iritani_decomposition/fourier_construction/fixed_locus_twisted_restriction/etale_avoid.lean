module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.integer_avoid
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Polynomial
namespace HodgeAtoms.Stack
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "A₁" => Spec (CommRingCat.of (Polynomial ℂ))

/-- Two complementary integer parameters give covering basic opens for
a polynomial family on the etale charts of a proper stack. -/
theorem bigJFixed_etale_avoid {Q : StackOver S₀}
    (hq : IsSeparatedDMFiniteType Q) (pr : dmFiniteTypeProperStacks.IsProperStack Q)
    {ι : Type} (V : ι → Scheme.{0}) (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) Q.X)
    (_aff : ∀ i, IsAffine (V i)) (et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (cov : ∀ x : StackPoints Q.X, ∃ i, ∃ y : V i, StackPoints.ofScheme (v i) y = x)
    (p : ∀ i, Polynomial Γ(V i,⊤)) (hp : ∀ i, (p i).eval 0 = 1) :
    ∃ l : ℤ, ∀ m : ℤ, m = l ∨ m = 1-l → ∀ x : StackPoints Q.X, ∃ i, ∃ y : V i,
      StackPoints.ofScheme (v i) y = x ∧ y ∈ (V i).basicOpen ((p i).eval (m : Γ(V i,⊤))) := by
  let a : A₁ ⟶ S₀ := Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))
  let z := fun m : ℤ => PrimeSpectrum.comap (Polynomial.evalRingHom (m : ℂ)) (⊥ : PrimeSpectrum ℂ)
  let P := fun (m : ℤ) i => ((V i).basicOpen ((p i).eval (m : Γ(V i,⊤))) : Set (V i))
  have hz : ∀ i y, y ∈ P 0 i := by
    intro i y
    simp only [P,Int.cast_zero,hp,Scheme.basicOpen_one]
    trivial
  suffices h : ∀ i (s : V i ⟶ S₀), ∃ O : Set ↥(pullback a s : Scheme), IsOpen O ∧
      ∀ m (w : (pullback a s : Scheme)), pullback.fst a s w = z m →
        (w ∈ O ↔ pullback.snd a s w ∈ P m i) by
    obtain ⟨Z,cl,h₀,full⟩ := bigJFixed_etale_parameter hq pr V v et cov a z P hz h
    obtain ⟨l,hl⟩ := bigJFixed_integer_avoid Z cl (by simp only [z, Int.cast_zero] at h₀; exact h₀)
    exact ⟨l,fun m hm => full m (hl m hm)⟩
  intro i s
  let W := pullback a s
  let b : W ⟶ A₁ := pullback.fst a s
  let c : W ⟶ V i := pullback.snd a s
  let φ := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv.hom
  let t : Γ(W,⊤) := b.appTop.hom (φ X)
  let q := (p i).map c.appTop.hom
  refine ⟨_,(W.basicOpen (q.eval t)).isOpen,?_⟩
  intro m w hw
  let I := (W.toSpecΓ w).asIdeal
  have mem (r : Γ(W,⊤)) : w ∈ W.basicOpen r ↔ r ∉ I := by
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    exact PrimeSpectrum.mem_basicOpen r (W.toSpecΓ w)
  have ht : t - m ∈ I := by
    by_contra he
    have hu := (mem _).mpr he
    have eq : t - m = b.appTop (φ (X - (m : Polynomial ℂ))) := by
      change t - m = b.appTop.hom (φ (X - (m : Polynomial ℂ)))
      rw [map_sub,map_intCast,map_sub,map_intCast]
    rw [eq,← b.preimage_basicOpen_top] at hu
    have hn := (mem_basicOpen_spec_ΓSpecIso_inv_iff (b w) (X - (m : Polynomial ℂ))).mp hu
    change b w = z m at hw
    rw [hw] at hn
    apply hn
    change Polynomial.evalRingHom (m : ℂ) (X - (m : Polynomial ℂ)) ∈ (⊥ : PrimeSpectrum ℂ).asIdeal
    rw [PrimeSpectrum.asIdeal_bot,Ideal.mem_bot,map_sub,map_intCast]
    simp
  change w ∈ W.basicOpen (q.eval t) ↔ w ∈ c ⁻¹ᵁ (V i).basicOpen ((p i).eval (m : Γ(V i,⊤)))
  rw [c.preimage_basicOpen_top,mem,mem,← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
  have he : q.eval (m : Γ(W,⊤)) = c.appTop ((p i).eval (m : Γ(V i,⊤))) := by
    simpa only [q,Polynomial.eval_map,map_intCast] using
      (Polynomial.eval₂_at_apply (p := p i) c.appTop.hom (m : Γ(V i,⊤)))
  rw [← he,← Polynomial.eval₂_at_apply,← Polynomial.eval₂_at_apply,Ideal.Quotient.eq.mpr ht]

end HodgeAtoms.Stack
