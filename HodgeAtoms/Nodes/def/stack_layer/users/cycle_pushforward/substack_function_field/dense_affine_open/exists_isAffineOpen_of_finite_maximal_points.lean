module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Topology.QuasiSeparated
import Mathlib.AlgebraicGeometry.Limits

public section

open scoped Function
open AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The algebra heart (Stacks Project, Properties of Schemes, the proof of
"affine opens containing generic points of irreducible components"): in a prime spectrum,
a quasi-compact open missing a point `p` that has no proper generalization is disjoint
from some basic open still containing `p`. -/
private theorem exists_basicOpen_disjoint_of_maxPoint {R : Type u} [CommRing R]
    {W : TopologicalSpace.Opens (PrimeSpectrum R)} (hW : IsCompact W.carrier)
    (p : PrimeSpectrum R)
    (hmax : ∀ q : PrimeSpectrum R, p ∈ closure ({q} : Set (PrimeSpectrum R)) → q = p)
    (hpW : p ∉ W) :
    ∃ f : R, p ∈ PrimeSpectrum.basicOpen f ∧ Disjoint (PrimeSpectrum.basicOpen f) W := by
  classical
  -- `W` is covered by finitely many basic opens, each contained in `W`.
  have hcov : ∃ T : Finset R, (∀ g ∈ T, PrimeSpectrum.basicOpen g ≤ W) ∧
      ∀ z ∈ W.carrier, ∃ g ∈ T, z ∈ PrimeSpectrum.basicOpen g := by
    have hc : W.carrier ⊆ ⋃ i : {g : R // PrimeSpectrum.basicOpen g ≤ W},
        ((PrimeSpectrum.basicOpen i.val : TopologicalSpace.Opens (PrimeSpectrum R)).carrier) := by
      intro z hz
      obtain ⟨V, hV, hzV, hVW⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hz
      obtain ⟨g, rfl⟩ := hV
      exact Set.mem_iUnion.mpr ⟨⟨g, hVW⟩, hzV⟩
    obtain ⟨t, ht⟩ := hW.elim_finite_subcover
      (fun i : {g : R // PrimeSpectrum.basicOpen g ≤ W} =>
        ((PrimeSpectrum.basicOpen i.val : TopologicalSpace.Opens (PrimeSpectrum R)).carrier))
      (fun i => (PrimeSpectrum.basicOpen i.val).isOpen) hc
    refine ⟨t.image (fun i => i.val), fun g hg => ?_, fun z hz => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      exact i.property
    · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact ⟨i.val, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hzi⟩
  obtain ⟨T, hTW, hWT⟩ := hcov
  -- each `g ∈ T` lies in the prime of `p`
  have hgT : ∀ g ∈ T, g ∈ p.asIdeal := by
    intro g hg
    have hpnb : p ∉ PrimeSpectrum.basicOpen g := fun h => hpW (hTW g hg h)
    exact not_not.mp fun h => hpnb ((PrimeSpectrum.mem_basicOpen g p).mpr h)
  -- in the localization at `p` every `g ∈ T` becomes nilpotent
  have hloc : ∀ g : R, g ∈ T →
      IsNilpotent (algebraMap R (Localization.AtPrime p.asIdeal) g) := by
    intro g hg
    rw [nilpotent_iff_mem_prime]
    intro J hJ
    obtain ⟨hJprime, hdisj⟩ :=
      (IsLocalization.isPrime_iff_isPrime_disjoint p.asIdeal.primeCompl
        (Localization.AtPrime p.asIdeal) J).mp hJ
    have hsub : (Ideal.comap (algebraMap R (Localization.AtPrime p.asIdeal)) J : Set R) ⊆
        (p.asIdeal : Set R) :=
      Set.disjoint_compl_left_iff_subset.mp hdisj
    have hmem : p ∈ closure
        ({(⟨Ideal.comap (algebraMap R (Localization.AtPrime p.asIdeal)) J, hJprime⟩ :
            PrimeSpectrum R)} : Set (PrimeSpectrum R)) := by
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
      exact hsub
    have heq : (Ideal.comap (algebraMap R (Localization.AtPrime p.asIdeal)) J) = p.asIdeal :=
      congrArg (fun q : PrimeSpectrum R => q.asIdeal) (hmax _ hmem)
    have hgin : g ∈ Ideal.comap (algebraMap R (Localization.AtPrime p.asIdeal)) J := by
      rw [heq]
      exact hgT g hg
    exact Ideal.map_le_iff_le_comap.mpr le_rfl (Ideal.mem_map_of_mem _ hgin)
  -- a single `f ∉ p.asIdeal` kills every `g ∈ T` up to nilpotence
  have hstep : ∀ g : R, ∃ t : R, (g ∈ T → (t ∉ p.asIdeal ∧ ∃ n : ℕ, t * g ^ n = 0)) := by
    intro g
    by_cases hg : g ∈ T
    · obtain ⟨n, hn⟩ := hloc g hg
      have hzero : (IsLocalization.mk' (Localization.AtPrime p.asIdeal) (g ^ n)
          (1 : p.asIdeal.primeCompl)) = 0 := by
        rw [IsLocalization.mk'_one, map_pow]
        exact hn
      obtain ⟨m, hm⟩ := IsLocalization.mk'_eq_zero_iff _ _ |>.mp hzero
      exact ⟨m, fun _ => ⟨m.property, n, hm⟩⟩
    · exact ⟨1, fun hg' => absurd hg' hg⟩
  choose t ht using hstep
  refine ⟨∏ j ∈ T, t j, ?_, ?_⟩
  · rw [PrimeSpectrum.mem_basicOpen]
    intro hmem
    obtain ⟨j, hj, hjmem⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
    exact (ht j hj).1 hjmem
  · rw [disjoint_iff, ← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_inf,
      TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_of_subset_empty (fun ⦃z⦄ hz => ?_)
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨g, hg, hzg⟩ := hWT z hz2
    obtain ⟨-, n, hn⟩ := ht g hg
    have hfgn : (∏ j ∈ T, t j) * g ^ n = 0 := by
      have hprod : (∏ j ∈ T, t j) = t g * ∏ j ∈ T.erase g, t j :=
        (Finset.mul_prod_erase T t hg).symm
      rw [hprod, mul_assoc, mul_comm (∏ j ∈ T.erase g, t j) (g ^ n), ← mul_assoc, hn, zero_mul]
    have hnil : ((∏ j ∈ T, t j) * g) ^ (n + 1) = 0 := by
      have hring : ((∏ j ∈ T, t j) * g) ^ (n + 1) =
          (∏ j ∈ T, t j) ^ n * ((∏ j ∈ T, t j) * g ^ n) * g := by ring
      rw [hring, hfgn, mul_zero, zero_mul]
    have h1 : z ∈ PrimeSpectrum.basicOpen ((∏ j ∈ T, t j) * g) := by
      rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨hz1, hzg⟩
    rw [PrimeSpectrum.mem_basicOpen] at h1
    exact h1 (nilpotent_iff_mem_prime.mp ⟨n + 1, hnil⟩ z z.isPrime)

/-- A finite set of maximal points (points with no proper generalization) of a quasi-separated
scheme lies in one affine open. -/
@[blueprint "exists_isAffineOpen_of_finite_maximal_points"]
theorem exists_isAffineOpen_of_finite_maximal_points
    {X : Scheme.{u}} [QuasiSeparatedSpace X] (s : Finset X)
    (hmax : ∀ x ∈ s, ∀ y : X, y ⤳ x → y = x) :
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U := by
  classical
  -- distinct points of `s` are incomparable: `x ∈ closure {y} → x = y`
  have hnc : ∀ x ∈ s, ∀ y ∈ s, x ∈ closure ({y} : Set X) → x = y := by
    intro x hx y hy hxy
    exact (hmax x hx y (specializes_iff_mem_closure.mpr hxy)).symm
  -- Step 1: an affine open `V x ∋ x` avoiding the closures of the other points of `s`
  have hV : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      (x ∈ s → ∀ y ∈ s, y ≠ x → (V.carrier ∩ closure ({y} : Set X)) = ∅) := by
    intro x
    by_cases hx : x ∈ s
    · have hCclosed : IsClosed (⋃ y ∈ ((s.erase x : Finset X) : Set X), closure ({y} : Set X)) :=
        (s.erase x).finite_toSet.isClosed_biUnion fun y _ => isClosed_closure
      have hxNC : x ∉ (⋃ y ∈ ((s.erase x : Finset X) : Set X), closure ({y} : Set X)) := by
        intro hmem
        obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨hymem, hxy⟩ := Set.mem_iUnion.mp hy
        have hyfin : y ∈ s.erase x := Finset.mem_coe.mpr hymem
        exact (Finset.mem_erase.mp hyfin).1
          (hnc x hx y (Finset.mem_erase.mp hyfin).2 hxy).symm
      obtain ⟨V, hVaff, hxV, hVsub⟩ :=
        exists_isAffineOpen_mem_and_subset
          (U := (⟨(⋃ y ∈ ((s.erase x : Finset X) : Set X), closure ({y} : Set X))ᶜ,
            hCclosed.isOpen_compl⟩ : X.Opens)) (fun hmem' => hxNC hmem')
      have hVC : V.carrier ⊆ (⋃ y ∈ ((s.erase x : Finset X) : Set X),
          closure ({y} : Set X))ᶜ := hVsub
      exact ⟨V, hVaff, hxV, fun hx' y hy hne => by
        have hsub : V.carrier ⊆ (closure ({y} : Set X))ᶜ := fun ⦃z⦄ hz hz' =>
          hVC hz (Set.mem_biUnion (Finset.mem_coe.mp (Finset.mem_erase.mpr ⟨hne, hy⟩)) hz')
        exact Set.eq_empty_of_subset_empty (fun ⦃z⦄ hz => hsub hz.1 hz.2)⟩
    · obtain ⟨V, hVaff, hxV, -⟩ :=
        exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (by simp)
      exact ⟨V, hVaff, hxV, fun hx' => absurd hx' hx⟩
  choose V hVaff hxV hVdisj using hV
  -- Step 2: the quasi-compact open `W x = V x ∩ ⋃_{y ≠ x} V y` misses `x`
  have hW : ∀ x : X, ∃ W : X.Opens, W ≤ V x ∧
      (x ∈ s → (IsCompact W.carrier ∧ x ∉ W ∧ ∀ y ∈ s, y ≠ x → V x ⊓ V y ≤ W)) := by
    intro x
    have hWopen : IsOpen (⋃ y ∈ ((s.erase x : Finset X) : Set X),
        ((V x : Set X) ∩ (V y : Set X))) :=
      isOpen_biUnion fun y _ => (V x).isOpen.inter (V y).isOpen
    refine ⟨⟨⋃ y ∈ ((s.erase x : Finset X) : Set X), ((V x : Set X) ∩ (V y : Set X)), hWopen⟩,
      SetLike.coe_subset_coe.mpr
        (Set.iUnion₂_subset fun y _ => Set.inter_subset_left), fun hx => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · show IsCompact (⋃ y ∈ ((s.erase x : Finset X) : Set X), ((V x : Set X) ∩ (V y : Set X)))
      exact (s.erase x).finite_toSet.isCompact_biUnion fun y _ =>
        IsCompact.inter_of_isOpen (hVaff x).isCompact (hVaff y).isCompact
          (V x).isOpen (V y).isOpen
    · intro hxW
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hxW
      obtain ⟨hymem, hxy⟩ := Set.mem_iUnion.mp hy
      have hyfin : y ∈ s.erase x := Finset.mem_coe.mpr hymem
      have hint : ((V y : Set X) ∩ closure ({x} : Set X)) = ∅ :=
        hVdisj y (Finset.mem_of_mem_erase hyfin) x hx
          (Ne.symm (Finset.mem_erase.mp hyfin).1)
      exact absurd (Set.mem_inter hxy.2 (subset_closure rfl :
        x ∈ closure ({x} : Set X))) (by rw [hint]; exact Set.notMem_empty x)
    · intro y hy hne
      refine SetLike.coe_subset_coe.mpr ?_
      show ((V x : Set X) ∩ (V y : Set X)) ⊆
        (⋃ y' ∈ ((s.erase x : Finset X) : Set X), ((V x : Set X) ∩ (V y' : Set X)))
      intro z hz
      exact Set.mem_biUnion (Finset.mem_coe.mp (Finset.mem_erase.mpr ⟨hne, hy⟩)) hz
  choose W hWV hWprop using hW
  have hWcomp' : ∀ x ∈ s, IsCompact (W x).carrier := fun x hx => (hWprop x hx).1
  have hxW' : ∀ x ∈ s, x ∉ W x := fun x hx => (hWprop x hx).2.1
  have hWy' : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → V x ⊓ V y ≤ W x := fun x hx => (hWprop x hx).2.2
  -- Step 3: the algebra heart on the affine `V x` produces a basic open `A x ∋ x`
  -- disjoint from every other `V y`
  have hA : ∀ x : X, ∃ A : X.Opens, IsAffineOpen A ∧ A ≤ V x ∧ x ∈ A ∧
      (x ∈ s → ∀ y ∈ s, y ≠ x → Disjoint A (V y)) := by
    intro x
    by_cases hx : x ∈ s
    · -- the open immersion from the spectrum of the sections over `V x`
      have hφopen : Topology.IsOpenEmbedding ⇑(hVaff x).fromSpec :=
        (hVaff x).fromSpec.isOpenEmbedding
      have hrange : Set.range ⇑(hVaff x).fromSpec = (V x : Set X) :=
        IsAffineOpen.range_fromSpec (hVaff x)
      let hp : PrimeSpectrum Γ(X, V x) := (hVaff x).primeIdealOf ⟨x, hxV x⟩
      have hpx : ⇑(hVaff x).fromSpec hp = x :=
        IsAffineOpen.fromSpec_primeIdealOf (hVaff x) ⟨x, hxV x⟩
      -- the quasi-compact open `W x` pulls back to a quasi-compact open of the spectrum
      have hWsub : (W x).carrier ⊆ (V x).carrier := fun ⦃z⦄ hz =>
        (IsConcreteLE.le_iff (S := W x) (T := V x)).mp (hWV x) hz
      have hW'sub : (W x).carrier ⊆ Set.range ⇑(hVaff x).fromSpec := by
        rw [hrange]; exact hWsub
      have hW'comp : IsCompact (((hVaff x).fromSpec ⁻¹ᵁ W x).carrier) := by
        have himg : ⇑(hVaff x).fromSpec '' (((hVaff x).fromSpec ⁻¹ᵁ W x).carrier) =
            (W x).carrier := by
          show ⇑(hVaff x).fromSpec '' ((⇑(hVaff x).fromSpec) ⁻¹' (W x).carrier) = (W x).carrier
          rw [Set.image_preimage_eq_inter_range, Set.inter_eq_self_of_subset_left hW'sub]
        exact (Topology.IsEmbedding.isCompact_iff hφopen.isEmbedding).mpr
          (by rw [himg]; exact hWcomp' x hx)
      -- maximality of `x` transfers to the spectrum
      have hmax' : ∀ q : PrimeSpectrum Γ(X, V x),
          hp ∈ closure ({q} : Set (PrimeSpectrum Γ(X, V x))) → q = hp := by
        intro q hq
        have hcont := hφopen.continuous
        have hmem : ⇑(hVaff x).fromSpec hp ∈
            closure ({⇑(hVaff x).fromSpec q} : Set X) := by
          have h1 : ⇑(hVaff x).fromSpec hp ∈
              closure (⇑(hVaff x).fromSpec '' ({q} : Set (PrimeSpectrum Γ(X, V x)))) :=
            hcont.continuousOn.image_closure ⟨hp, hq, rfl⟩
          have h2 : ⇑(hVaff x).fromSpec '' ({q} : Set (PrimeSpectrum Γ(X, V x))) =
              ({⇑(hVaff x).fromSpec q} : Set X) := Set.image_singleton
          rwa [h2] at h1
        have hmem' : x ∈ closure ({⇑(hVaff x).fromSpec q} : Set X) := by
          rwa [hpx] at hmem
        exact (hVaff x).fromSpec.isOpenEmbedding.injective
          ((hmax x hx (⇑(hVaff x).fromSpec q)
            (specializes_iff_mem_closure.mpr hmem')).trans hpx.symm)
      -- the algebra heart
      obtain ⟨f, hf1, hf2⟩ := exists_basicOpen_disjoint_of_maxPoint hW'comp hp hmax'
        (by
          intro hmem
          have h4 : ⇑(hVaff x).fromSpec hp ∈ (W x).carrier := Set.mem_preimage.mp hmem
          rw [hpx] at h4
          exact hxW' x hx h4)
      refine ⟨X.basicOpen f, (hVaff x).basicOpen f, Scheme.basicOpen_le X f, ?_, fun hy => ?_⟩
      · have h2 : hp ∈ (hVaff x).fromSpec ⁻¹ᵁ X.basicOpen f := by
          rw [IsAffineOpen.fromSpec_preimage_basicOpen]
          exact hf1
        have h3 : ⇑(hVaff x).fromSpec hp ∈ (X.basicOpen f : Set X) := Set.mem_preimage.mp h2
        rwa [hpx] at h3
      · intro y hy hne
        refine TopologicalSpace.Opens.coe_disjoint.mp ?_
        rw [Set.disjoint_left]
        intro z hz1 hz2
        have hzW : z ∈ (W x : X.Opens) := by
          have hzVx : z ∈ (V x : X.Opens) :=
            (IsConcreteLE.le_iff (S := X.basicOpen f) (T := V x)).mp (Scheme.basicOpen_le X f) hz1
          have hzVy : z ∈ (V y : X.Opens) := hz2
          exact (IsConcreteLE.le_iff (S := V x ⊓ V y) (T := W x)).mp (hWy' x hx y hy hne) (by
            show z ∈ ((V x ⊓ V y : X.Opens) : Set X)
            exact ⟨hzVx, hzVy⟩)
        obtain ⟨w, rfl⟩ := (by
          have hAsub : (X.basicOpen f).carrier ⊆ Set.range ⇑(hVaff x).fromSpec := by
            rw [hrange]
            intro z' hz'
            exact (IsConcreteLE.le_iff (S := X.basicOpen f) (T := V x)).mp
              (Scheme.basicOpen_le X f) hz'
          exact hAsub hz1)
        have hw1 : w ∈ (PrimeSpectrum.basicOpen f :
          TopologicalSpace.Opens (PrimeSpectrum Γ(X, V x))) := by
          have hw0 : w ∈ (hVaff x).fromSpec ⁻¹ᵁ (X.basicOpen f) :=
            Set.mem_preimage.mpr hz1
          rwa [IsAffineOpen.fromSpec_preimage_basicOpen] at hw0
        have hw2 : w ∈ ((hVaff x).fromSpec ⁻¹ᵁ W x) := Set.mem_preimage.mpr hzW
        exact Set.disjoint_left.mp (TopologicalSpace.Opens.coe_disjoint.mpr hf2) hw1 hw2
    · exact ⟨V x, hVaff x, le_refl _, hxV x, fun hx' => absurd hx' hx⟩
  choose A hAaff hAle hxAp hAdisj using hA
  -- Step 4: the `A x` are pairwise disjoint, so their union is affine
  have hdisj' : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (A a) (A b) := fun a ha b hb e =>
    Disjoint.mono le_rfl (hAle b) (hAdisj a ha b hb e.symm)
  refine ⟨⨆ i : {x // x ∈ s}, A i.val, ?_, ?_⟩
  · refine IsAffineOpen.iSup_of_disjoint (fun i => hAaff i.val) ?_
    intro i j e
    exact hdisj' i.val i.property j.val j.property (fun h => e (Subtype.ext h))
  · intro x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxAp x⟩

end HodgeAtoms.Stack
