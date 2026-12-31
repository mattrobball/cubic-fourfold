module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.section_trivialization


@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms

/-- For an ample invertible sheaf on a quasi-compact scheme, one positive tensor power
provides an affine nonvanishing-locus cover. Take a common multiple of the exponents
in Tau Ceti's finite affine cover by nonvanishing loci. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_dominates_degree.uniform_affine_cover"]
theorem ample_dominates_degree_uniform_affine_cover
    {Y : Scheme.{u}} [CompactSpace Y] (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hA : HodgeAtoms.IsAmple Y A) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : Y,
      ∃ s : Γ((TauCeti.tensorPow A N).obj, ⊤),
        x ∈ (TauCeti.tensorPow A N).obj.nonvanishingLocus s ∧
          IsAffineOpen ((TauCeti.tensorPow A N).obj.nonvanishingLocus s) := by
  have hAmple : (TauCeti.AlgebraicGeometry.LineBundleClass.mk A).IsAmple := hA
  obtain ⟨S, hcover, hsections⟩ := hAmple.exists_finset_isAffineOpen_nonvanishingLocus
  have hUniform : ∃ N : ℕ, 0 < N ∧ ∀ U ∈ S,
      ∃ s : Γ((TauCeti.tensorPow A N).obj, ⊤), (TauCeti.tensorPow A N).obj.nonvanishingLocus s = U := by
    have hdata : ∀ U ∈ S, ∃ n : ℕ, 0 < n ∧
        ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
          ∃ (_ : TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
            TauCeti.AlgebraicGeometry.LineBundleClass.mk A ^ n),
          ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = U := by
      intro U hU
      exact (hsections U hU).2
    classical
    choose n hn L hL s hloc using hdata
    let exponent (U : Y.Opens) : ℕ := if hU : U ∈ S then n U hU else 1
    let N : ℕ := S.prod exponent
    have hExponent : ∀ U ∈ S, 0 < exponent U := by
      intro U hU
      simpa [exponent, hU] using hn U hU
    have hN : 0 < N := by
      dsimp [N]
      exact Finset.prod_pos fun U hU => hExponent U hU
    refine ⟨N, hN, fun U hU ↦ ?_⟩
    have hdiv : n U hU ∣ N := by
      change n U hU ∣ S.prod exponent
      exact dvd_trans (by simpa [exponent, hU]) (Finset.dvd_prod_of_mem exponent hU)
    obtain ⟨k, hk⟩ := hdiv
    have hkpos : 0 < k := by
      by_contra hknot
      have hkzero : k = 0 := Nat.eq_zero_of_not_pos hknot
      simp [hkzero] at hk
      omega
    obtain ⟨K, t, htClass, htLocus⟩ :=
      HodgeAtoms.exists_tensorPower_section_same_locus (L U hU) (s U hU) k (by omega)
    have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow A N) := by
      calc
        TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk (L U hU)) ^ k := htClass
        _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk A ^ n U hU) ^ k := by
          rw [hL U hU]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk A ^ N := by
          rw [← pow_mul, ← hk]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow A N) := by
          symm
          exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow A N
    obtain ⟨e⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hclass
    have hmem : K.obj.nonvanishingLocus t ∈
        Set.range ((TauCeti.tensorPow A N).obj.nonvanishingLocus (U := ⊤)) := by
      rw [← Scheme.Modules.range_nonvanishingLocus_eq_of_iso e ⊤]
      exact ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := hmem
    refine ⟨t', ?_⟩
    calc
      (TauCeti.tensorPow A N).obj.nonvanishingLocus t' = K.obj.nonvanishingLocus t := ht'
      _ = (L U hU).obj.nonvanishingLocus (s U hU) := htLocus
      _ = U := hloc U hU
  obtain ⟨N, hN, hUniform⟩ := hUniform
  refine ⟨N, hN, fun x ↦ ?_⟩
  have hx : x ∈ sSup (S : Set Y.Opens) := hcover ▸ Opens.mem_top x
  obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.mp hx
  obtain ⟨s, hs⟩ := hUniform U hU
  exact ⟨s, hs.symm ▸ hxU, hs.symm ▸ (hsections U hU).1⟩

end HodgeAtoms
