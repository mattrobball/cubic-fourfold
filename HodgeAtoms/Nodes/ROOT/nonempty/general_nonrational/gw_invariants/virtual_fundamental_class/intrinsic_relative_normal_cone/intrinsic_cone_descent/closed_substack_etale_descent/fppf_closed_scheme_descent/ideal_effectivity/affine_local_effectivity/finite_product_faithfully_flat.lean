module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.RingHom.FaithfullyFlat

public section

universe u v w

/-- A finite family of flat algebras whose spectra jointly cover the spectrum of the base
has faithfully flat product algebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.affine_local_effectivity.finite_product_faithfully_flat"]
theorem finite_product_faithfully_flat
    (A : Type u) [CommRing A] (ι : Type v) [Finite ι]
    (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (hflat : ∀ i, (algebraMap A (B i)).Flat)
    (hcover : ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i),
      PrimeSpectrum.comap (algebraMap A (B i)) q = p) :
    (RingHom.pi fun i => algebraMap A (B i)).FaithfullyFlat := by
  apply RingHom.FaithfullyFlat.pi_of_exists_map_ne_top hflat
  intro m hm
  obtain ⟨i, q, hq⟩ := hcover ⟨m, hm.isPrime⟩
  refine ⟨i, ?_⟩
  intro htop
  have hcomap : Ideal.comap (algebraMap A (B i)) q.asIdeal = m := by
    simpa using congrArg PrimeSpectrum.asIdeal hq
  have hle : (⊤ : Ideal (B i)) ≤ q.asIdeal := by
    rw [← htop, ← hcomap]
    exact Ideal.map_comap_le
  exact q.isPrime.ne_top (top_le_iff.mp hle)
