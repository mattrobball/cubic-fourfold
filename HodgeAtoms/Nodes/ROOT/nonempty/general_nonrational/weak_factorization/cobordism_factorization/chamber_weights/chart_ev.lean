module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.alg_closed_point

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

/-- Evaluation at the base point of a chart point: if the projection of the chart
point's image in the projective bundle is a closed point of the base, there is a ring
homomorphism from the sections over the chart affine to the algebraically closed field
`K`, with maximal kernel the chart prime, restricting to the identity on constants. -/
theorem exists_ev_chartPoint {K : Type} [Field K] [IsAlgClosed K] {X : Scheme}
    [X.Over (Spec (CommRingCat.of K))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of K))]
    {E : X.Modules} [E.IsQuasicoherent] (U : X.affineOpens) [Algebra K Γ(X, U)]
    (q : affineProjectiveBundle Γ(X, U) Γ(E, U))
    (hyclosed : IsClosed
      ({E.projectiveBundleπ ((projectiveBundleGluingData E).cover.f U q)} : Set X))
    (halg : ∀ k : K, algebraMap K Γ(X, U) k =
      ((X.baseRingToStructurePresheaf K).app (Opposite.op (U : X.Opens))).hom k) :
    ∃ ev : Γ(X, U) →+* K,
      ∃ hmax : (RingHom.ker ev).IsMaximal,
        (affineProjectiveBundle.π Γ(X, U) Γ(E, U)) q =
          (⟨RingHom.ker ev, hmax.isPrime⟩ : PrimeSpectrum Γ(X, U)) ∧
        (∀ k : K, ev (algebraMap K Γ(X, U) k) = k) := by
  have hUaff : IsAffineOpen (U : X.Opens) := U.2
  set x := X ↘ Spec (CommRingCat.of K) with hx
  set p : Spec (CommRingCat.of Γ(X, U)) :=
    (affineProjectiveBundle.π Γ(X, U) Γ(E, U)) q with hp
  have hcomm : hUaff.fromSpec p =
      E.projectiveBundleπ ((projectiveBundleGluingData E).cover.f U q) := by
    have h := congrArg (fun m => m q) ((projectiveBundleGluingData E).ι_toBase U)
    exact h.symm
  have hcl : IsClosed ({p} : Set (Spec (CommRingCat.of Γ(X, U)))) := by
    have hset : ({p} : Set (Spec (CommRingCat.of Γ(X, U)))) = hUaff.fromSpec ⁻¹'
        {E.projectiveBundleπ ((projectiveBundleGluingData E).cover.f U q)} := by
      ext z
      rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff, ← hcomm]
      exact (hUaff.fromSpec.isOpenEmbedding.injective.eq_iff).symm
    rw [hset]
    exact hyclosed.preimage hUaff.fromSpec.continuous
  have hmax : p.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hcl
  have htop : (U : X.Opens) ≤ x ⁻¹ᵁ ⊤ := le_top
  have hspec : hUaff.fromSpec ≫ x =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) := by
    have hring : CommRingCat.ofHom (algebraMap K Γ(X, U)) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ x.appLE ⊤ U htop := by
      ext k
      rw [CommRingCat.hom_ofHom, halg k,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE K X U]
    rw [hring, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
      IsAffineOpen.SpecMap_appLE_fromSpec x (isAffineOpen_top _) hUaff htop]
  have hfin : (algebraMap K Γ(X, U)).FiniteType := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U)))) := by
      rw [← hspec]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  obtain ⟨ev, hker, hev⟩ := exists_ringHom_ker_eq_of_isMaximal (algebraMap K Γ(X, U)) hfin
    (RingHom.id K) (fun k => ⟨k, rfl⟩) p.asIdeal (hm := hmax) (by
      intro k hk
      have h0 : k = 0 := hk
      rw [h0]
      exact zero_mem _)
  refine ⟨ev, hker ▸ hmax, ?_, hev⟩
  exact PrimeSpectrum.ext hker.symm

end HodgeAtoms
