module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.branch_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.curve_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.nodal_stalk
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import StacksFrontier.AlgebraicGeometry.Curves.NodeNormalizationExactSequence
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import StacksFrontier.AlgebraicGeometry.Curves.ProjectiveLineCriterion.SectionPoint
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalKernelLocalRings

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry TopologicalSpace

universe u

namespace HodgeAtoms.Stack

/-- At a point of a prestable curve over a field that is not smooth, a split normalization by
projective lines has exactly two branches; functions on the lines that agree on the two
branches come from the curve near the point, and every difference of branch values occurs. -/
theorem exists_two_branches_at_node {K : Type u} [Field K] {C : Scheme.{u}}
    (π : C ⟶ Spec (.of K)) [PrestableFamily π] {m : ℕ} (ν : Fin m → (projectiveLine K ⟶ C))
    (hν : ∀ i, ν i ≫ π = projectiveLine K ↘ Spec (.of K))
    [∀ i, IsFinite (ν i)]
    (hsurj : ∀ x : C, ∃ i y, ν i y = x)
    (hinj : ∀ i i' y y', ν i y = ν i' y' → ν i y ∈ π.smoothLocus → i = i' ∧ y = y')
    (hopen : ∀ i, IsOpenImmersion ((ν i) ∣_ π.smoothLocus))
    (hbranch : ∀ i y, ν i y ∉ π.smoothLocus →
      ∃ p : Spec (.of K) ⟶ projectiveLine K,
        p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧ y ∈ Set.range p)
    (x : C) (hx : x ∉ π.smoothLocus) (W : C.Opens) (hxW : x ∈ W) :
    ∃ U : C.Opens, x ∈ U ∧ U ≤ W ∧ (∀ z ∈ U, z ∉ π.smoothLocus → z = x) ∧
      ∃ (i₁ i₂ : Fin m) (q₁ q₂ : Spec (.of K) ⟶ projectiveLine K),
        q₁ ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧
        q₂ ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧
        ν i₁ (q₁ (IsLocalRing.closedPoint K)) = x ∧
        ν i₂ (q₂ (IsLocalRing.closedPoint K)) = x ∧
        ¬ (i₁ = i₂ ∧ q₁ = q₂) ∧
        (∀ (i : Fin m) (q : Spec (.of K) ⟶ projectiveLine K),
          q ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ →
          ν i (q (IsLocalRing.closedPoint K)) = x →
          (i = i₁ ∧ q = q₁) ∨ (i = i₂ ∧ q = q₂)) ∧
        (∀ (e₁ : ⊤ ≤ q₁ ⁻¹ᵁ (ν i₁ ⁻¹ᵁ U)) (e₂ : ⊤ ≤ q₂ ⁻¹ᵁ (ν i₂ ⁻¹ᵁ U))
          (t : ∀ i, Γ(projectiveLine K, ν i ⁻¹ᵁ U)),
          (q₁.appLE (ν i₁ ⁻¹ᵁ U) ⊤ e₁ ≫ (Scheme.ΓSpecIso (.of K)).hom).hom (t i₁) =
            (q₂.appLE (ν i₂ ⁻¹ᵁ U) ⊤ e₂ ≫ (Scheme.ΓSpecIso (.of K)).hom).hom (t i₂) →
          ∃ (U' : C.Opens) (hU' : U' ≤ U), x ∈ U' ∧ ∃ a : Γ(C, U'), ∀ i,
            ((ν i).app U').hom a = ((projectiveLine K).presheaf.map
              (homOfLE ((ν i).preimage_mono hU')).op).hom (t i)) ∧
        (∀ c : K, ∃ (U' : C.Opens) (_ : U' ≤ U), x ∈ U' ∧
          ∃ t : ∀ i, Γ(projectiveLine K, ν i ⁻¹ᵁ U'),
            ∀ (e₁ : ⊤ ≤ q₁ ⁻¹ᵁ (ν i₁ ⁻¹ᵁ U')) (e₂ : ⊤ ≤ q₂ ⁻¹ᵁ (ν i₂ ⁻¹ᵁ U')),
              (q₁.appLE (ν i₁ ⁻¹ᵁ U') ⊤ e₁ ≫ (Scheme.ΓSpecIso (.of K)).hom).hom (t i₁) -
                (q₂.appLE (ν i₂ ⁻¹ᵁ U') ⊤ e₂ ≫ (Scheme.ΓSpecIso (.of K)).hom).hom (t i₂) = c) := by
  classical
  let P := projectiveLine K
  let Sm : C.Opens := π.smoothLocus
  have hred : AlgebraicGeometry.IsReduced C := isReduced_of_prestableFamily_field K π
  have : IsProper π := inferInstance
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
  letI : C.Over (Spec (.of K)) := ⟨π⟩
  have : IsProper (C ↘ Spec (.of K)) := ‹IsProper π›
  have : PrestableFamily (C ↘ Spec (.of K)) := ‹PrestableFamily π›
  have hfinZ : ((π.smoothLocus : Set C)ᶜ).Finite :=
    Scheme.finite_compl_smoothLocus (K := K) C
      (inferInstance : PrestableFamily (C ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne
  have hclosedZ : ∀ z : C, z ∉ π.smoothLocus → IsClosed ({z} : Set C) := by
    intro z hz
    have h := (inferInstance : PrestableFamily (C ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne
    have := h.syntomic
    exact Scheme.isClosed_singleton_of_mem_compl_smoothLocus (K := K) C h hz
  -- An affine neighbourhood meeting the nonsmooth locus only at `x`.
  have hZ' : IsClosed (((π.smoothLocus : Set C)ᶜ) \ {x}) := by
    have : (((π.smoothLocus : Set C)ᶜ) \ {x}) = ⋃ z ∈ (((π.smoothLocus : Set C)ᶜ) \ {x}), {z} :=
      (Set.biUnion_of_singleton _).symm
    rw [this]
    exact (hfinZ.subset Set.diff_subset).isClosed_biUnion fun z hz => hclosedZ z hz.1
  let W' : C.Opens := W ⊓ ⟨(((π.smoothLocus : Set C)ᶜ) \ {x})ᶜ, hZ'.isOpen_compl⟩
  have hxW' : x ∈ W' := ⟨hxW, fun h => h.2 rfl⟩
  obtain ⟨U, hU, hxU, hUW'⟩ := exists_isAffineOpen_mem_and_subset hxW'
  have hUonly : ∀ z ∈ U, z ∉ π.smoothLocus → z = x := by
    intro z hz hzs
    by_contra h
    exact (hUW' hz).2 ⟨hzs, h⟩
  have hUW : U ≤ W := fun z hz => (hUW' hz).1
  refine ⟨U, hxU, hUW, hUonly, ?_⟩
  -- The rings.
  let A := Γ(C, U)
  let B : Fin m → Type u := fun i => Γ(P, ν i ⁻¹ᵁ U)
  letI : ∀ i, Algebra A (B i) := fun i => ((ν i).app U).hom.toAlgebra
  have hV : ∀ i, IsAffineOpen (ν i ⁻¹ᵁ U) := fun i => hU.preimage (ν i)
  have hBfin : ∀ i, Module.Finite A (B i) := fun i => IsFinite.finite_app U hU (f := ν i)
  have hBint : ∀ i, Algebra.IsIntegral A (B i) := fun i => Algebra.IsIntegral.of_finite A (B i)
  let R := C.presheaf.stalk x
  letI : Algebra A R := C.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let p : Ideal A := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hRloc : IsLocalization.AtPrime R p := hU.isLocalization_stalk ⟨x, hxU⟩
  let M : Submonoid A := p.primeCompl
  have hmemM : ∀ g : A, g ∈ M ↔ x ∈ C.basicOpen g := by
    intro g
    rw [C.mem_basicOpen g x hxU]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff R p g).symm
  have hpmax : p.IsMaximal := by
    have h1 : IsClosed ({hU.primeIdealOf ⟨x, hxU⟩} : Set (PrimeSpectrum A)) := by
      have h2 : hU.fromSpec ⁻¹' {x} = {hU.primeIdealOf ⟨x, hxU⟩} := by
        ext z
        constructor
        · intro hz
          apply hU.fromSpec.isOpenEmbedding.injective
          rw [hU.fromSpec_primeIdealOf]
          exact hz
        · rintro rfl
          exact hU.fromSpec_primeIdealOf ⟨x, hxU⟩
      have h3 := (hclosedZ x hx).preimage hU.fromSpec.continuous
      rw [h2] at h3
      exact h3
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp h1
  let L : Fin m → Type u := fun i => Localization (Algebra.algebraMapSubmonoid (B i) M)
  let φ : ∀ i, R →+* L i := fun i =>
    IsLocalization.map (M := M) (L i) (algebraMap A (B i))
      (show M ≤ (Algebra.algebraMapSubmonoid (B i) M).comap (algebraMap A (B i)) from
        M.le_comap_map)
  letI : ∀ i, Algebra R (L i) := fun i => (φ i).toAlgebra
  have hφA : ∀ i (a : A), algebraMap R (L i) (algebraMap A R a) =
      algebraMap (B i) (L i) (algebraMap A (B i) a) := fun i a => IsLocalization.map_eq _ a
  have hLint : ∀ i, Algebra.IsIntegral R (L i) := fun i =>
    ⟨isIntegral_localization (R := A) (S := B i) (M := M) (Rₘ := R) (Sₘ := L i)⟩
  have : Algebra.IsIntegral R (∀ i, L i) := by
    refine ⟨fun s => ?_⟩
    choose q hq h0 using fun i => (hLint i).isIntegral (s i)
    refine ⟨∏ i, q i, Polynomial.monic_prod_of_monic _ _ fun i _ => hq i, funext fun i => ?_⟩
    have h1 := Polynomial.aeval_algHom_apply (Pi.evalAlgHom R L i) s (∏ j, q j)
    have h2 : Polynomial.aeval (s i) (∏ j, q j) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 i)
    exact h1.symm.trans h2
  -- The projective line is integral and normal.
  have : IsIntegral P := inferInstance
  have : Stacks.AlgebraicGeometry.IsNormal P := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · infer_instance
    · have : Smooth (P ↘ Spec (.of K)) := inferInstance
      have h := Stacks.AlgebraicGeometry.ProjectiveLineCriterion.isNormalRing_stalk_of_smooth
        (P ↘ Spec (.of K)) y
      exact Stacks.IsNormalRing.isIntegrallyClosed h
  have hBdom : ∀ i, Nonempty (ν i ⁻¹ᵁ U) → IsDomain (B i) := fun i _ =>
    inferInstanceAs (IsDomain Γ(P, ν i ⁻¹ᵁ U))
  have hBsub : ∀ i, ¬ Nonempty (ν i ⁻¹ᵁ U) → Subsingleton (B i) := by
    intro i h
    have : ν i ⁻¹ᵁ U = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      exact (h ⟨⟨y, hy⟩⟩).elim
    change Subsingleton Γ(P, ν i ⁻¹ᵁ U)
    rw [this]
    infer_instance
  have hL : ∀ i, Subsingleton (L i) ∨ (IsDomain (L i) ∧ IsIntegrallyClosed (L i)) := by
    intro i
    by_cases hne : Nonempty (ν i ⁻¹ᵁ U)
    · have := hBdom i hne
      have : IsIntegrallyClosed (B i) :=
        Stacks.AlgebraicGeometry.isIntegrallyClosed_sections P (ν i ⁻¹ᵁ U) (hV i)
      by_cases h0 : (0 : B i) ∈ Algebra.algebraMapSubmonoid (B i) M
      · exact Or.inl (IsLocalization.subsingleton (S := L i) h0)
      · have hle := le_nonZeroDivisors_of_noZeroDivisors h0
        exact Or.inr ⟨IsLocalization.isDomain_of_le_nonZeroDivisors (L i) hle,
          isIntegrallyClosed_of_isLocalization (L i) _ hle⟩
    · have := hBsub i hne
      exact Or.inl (IsLocalization.subsingleton (S := L i)
        (M := Algebra.algebraMapSubmonoid (B i) M)
        (by rw [Subsingleton.elim (0 : B i) 1]; exact one_mem _))
  -- No component is contracted to `x`.
  have hnonconst : ∀ i, ¬ ∀ y : P, ν i y = x := by
    intro i h
    have h1 : (ν i ⁻¹' {x}) = Set.univ := Set.eq_univ_of_forall h
    have h2 : (Set.univ : Set P).Finite := h1 ▸ (ν i).finite_preimage_singleton x
    have : Finite P := Set.finite_univ_iff.mp h2
    have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (P ↘ Spec (.of K))
    have : DiscreteTopology P := inferInstance
    have : Subsingleton P := ⟨fun a b => by
      obtain ⟨c, h1, h2⟩ := nonempty_preirreducible_inter (isOpen_discrete ({a} : Set P))
        (isOpen_discrete ({b} : Set P)) (Set.singleton_nonempty a) (Set.singleton_nonempty b)
      exact h1.symm.trans h2⟩
    exact not_subsingleton P this
  have hker : ∀ i, Nonempty (ν i ⁻¹ᵁ U) → ¬ p ≤ RingHom.ker (algebraMap A (B i)) := by
    intro i hne hle
    have := hBdom i hne
    have hprime : (RingHom.ker (algebraMap A (B i))).IsPrime := RingHom.ker_isPrime _
    have heq : p = RingHom.ker (algebraMap A (B i)) := hpmax.eq_of_le hprime.ne_top hle
    have hsub : ((ν i ⁻¹ᵁ U : P.Opens) : Set P) = ν i ⁻¹' {x} := by
      apply Set.Subset.antisymm
      · intro y hy
        have hz : ν i y ∈ U := hy
        have hpz : p ≤ (hU.primeIdealOf ⟨ν i y, hz⟩).asIdeal := by
          intro g hg
          by_contra hgz
          have h1 : ν i y ∈ C.basicOpen g := by
            have h2 : hU.primeIdealOf ⟨ν i y, hz⟩ ∈ PrimeSpectrum.basicOpen g := hgz
            rw [← hU.fromSpec_preimage_basicOpen g] at h2
            have h3 : hU.fromSpec (hU.primeIdealOf ⟨ν i y, hz⟩) ∈ C.basicOpen g := h2
            rwa [hU.fromSpec_primeIdealOf] at h3
          have h4 : y ∈ P.basicOpen (algebraMap A (B i) g) := by
            change y ∈ P.basicOpen (((ν i).app U).hom g)
            rw [← Scheme.preimage_basicOpen]
            exact h1
          have h5 : algebraMap A (B i) g = 0 := by
            rw [heq] at hg
            exact hg
          rw [h5, Scheme.basicOpen_zero] at h4
          exact h4.elim
        have h6 : p = (hU.primeIdealOf ⟨ν i y, hz⟩).asIdeal :=
          hpmax.eq_of_le (hU.primeIdealOf ⟨ν i y, hz⟩).isPrime.ne_top hpz
        have h7 : hU.primeIdealOf ⟨x, hxU⟩ = hU.primeIdealOf ⟨ν i y, hz⟩ := PrimeSpectrum.ext h6
        have h8 := congrArg hU.fromSpec h7
        rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h8
        exact h8.symm
      · intro y hy
        have : ν i y = x := hy
        change ν i y ∈ U
        rw [this]
        exact hxU
    have hclopen : IsClopen (ν i ⁻¹' {x}) :=
      ⟨(hclosedZ x hx).preimage (ν i).continuous, hsub ▸ (ν i ⁻¹ᵁ U).isOpen⟩
    rcases isClopen_iff.mp hclopen with h | h
    · obtain ⟨⟨y, hy⟩⟩ := hne
      have : y ∈ ν i ⁻¹' {x} := hsub ▸ hy
      rw [h] at this
      exact this
    · exact hnonconst i fun y => by
        have : y ∈ ν i ⁻¹' {x} := h ▸ Set.mem_univ y
        exact this
  -- A function vanishing at `x` and not identically zero on any component.
  obtain ⟨f, hfp, hfreg⟩ : ∃ f ∈ p, ∀ i, Nonempty (ν i ⁻¹ᵁ U) → algebraMap A (B i) f ≠ 0 := by
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
    · exact ⟨0, p.zero_mem, fun i => isEmptyElim i⟩
    let s : Finset (Fin m) := Finset.univ.filter fun i => Nonempty (ν i ⁻¹ᵁ U)
    have h : ¬ (p : Set A) ⊆ ⋃ i ∈ (s : Set (Fin m)), (RingHom.ker (algebraMap A (B i)) : Set A) := by
      rw [Ideal.subset_union_prime (f := fun i => RingHom.ker (algebraMap A (B i))) 
        (s := s) i₀ i₀ (fun i hi _ _ => by
          have := hBdom i (Finset.mem_filter.mp hi).2
          exact RingHom.ker_isPrime _)]
      rintro ⟨i, hi, hle⟩
      exact hker i (Finset.mem_filter.mp hi).2 hle
    obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp h
    refine ⟨f, hf, fun i hi h0 => hf' ?_⟩
    exact Set.mem_biUnion (x := i) (Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi⟩)) h0
  have hDSm : C.basicOpen f ≤ Sm := by
    intro z hz
    have hzU : z ∈ U := C.basicOpen_le f hz
    by_contra hzs
    have := hUonly z hzU hzs
    subst this
    exact (hmemM f).mpr hz hfp
  have hfregB : ∀ i (b : B i), algebraMap A (B i) f * b = 0 → b = 0 := by
    intro i b h
    by_cases hne : Nonempty (ν i ⁻¹ᵁ U)
    · have := hBdom i hne
      exact (mul_eq_zero.mp h).resolve_left (hfreg i hne)
    · have := hBsub i hne
      exact Subsingleton.elim _ _
  -- Properties of the product of the semi-local rings.
  have hAinj : ∀ a : A, (∀ i, algebraMap A (B i) a = 0) → a = 0 := fun a ha =>
    eq_of_app_eq_of_jointly_surjective ν hsurj U a 0 fun i => by
      rw [map_zero]
      exact ha i
  have hinjRS : Function.Injective (algebraMap R (∀ i, L i)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨⟨a, g⟩, hag⟩ := IsLocalization.surj M r
    have h1 : ∀ i, ∃ h : M, algebraMap A (B i) (h * a) = 0 := by
      intro i
      have h2 : algebraMap (B i) (L i) (algebraMap A (B i) a) = 0 := by
        rw [← hφA, ← hag, map_mul]
        have : algebraMap R (L i) r = 0 := congrFun hr i
        rw [this, zero_mul]
      obtain ⟨⟨c, h, hhM, hhc⟩, hc⟩ := (IsLocalization.map_eq_zero_iff
        (Algebra.algebraMapSubmonoid (B i) M) (L i) _).mp h2
      exact ⟨⟨h, hhM⟩, by rw [map_mul, hhc]; exact hc⟩
    choose h hh using h1
    have h3 : ((∏ i, h i : M) : A) * a = 0 := by
      refine hAinj _ fun i => ?_
      rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc,
        map_mul, hh i, mul_zero]
    have h4 : algebraMap A R a = 0 := by
      have h5 := congrArg (algebraMap A R) h3
      rw [map_mul, map_zero] at h5
      exact (IsLocalization.map_units R (∏ i, h i)).mul_right_eq_zero.mp h5
    rw [h4] at hag
    exact (IsLocalization.map_units R g).mul_left_eq_zero.mp hag
  have hfregS : ∀ s : ∀ i, L i, algebraMap R (∀ i, L i) (algebraMap A R f) * s = 0 → s = 0 := by
    intro s hs
    funext i
    have h1 : algebraMap (B i) (L i) (algebraMap A (B i) f) * s i = 0 := by
      rw [← hφA]
      exact congrFun hs i
    obtain ⟨⟨b, g⟩, hbg⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid (B i) M) (s i)
    have h2 : algebraMap (B i) (L i) (algebraMap A (B i) f * b) = 0 := by
      rw [map_mul, ← hbg, ← mul_assoc, h1, zero_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff
      (Algebra.algebraMapSubmonoid (B i) M) (L i) _).mp h2
    have h3 : (c : B i) * b = 0 := hfregB i _ (by rw [← hc]; ring)
    have h4 : algebraMap (B i) (L i) b = 0 :=
      (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid (B i) M) (L i) _).mpr ⟨c, h3⟩
    rw [h4] at hbg
    exact (IsLocalization.map_units (L i) g).mul_left_eq_zero.mp hbg
  have hcommon : ∀ s : ∀ i, L i, ∃ (g : M) (b : ∀ i, B i), ∀ i,
      s i * algebraMap (B i) (L i) (algebraMap A (B i) g) = algebraMap (B i) (L i) (b i) := by
    intro s
    have h1 : ∀ i, ∃ (g : M) (b : B i),
        s i * algebraMap (B i) (L i) (algebraMap A (B i) g) = algebraMap (B i) (L i) b := by
      intro i
      obtain ⟨⟨b, ⟨c, g, hg, rfl⟩⟩, hbg⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid (B i) M) (s i)
      exact ⟨⟨g, hg⟩, b, hbg⟩
    choose g b hb using h1
    refine ⟨∏ i, g i, fun i => algebraMap A (B i) ((∏ j ∈ Finset.univ.erase i, g j : M) : A) * b i,
      fun i => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Submonoid.coe_mul, map_mul, map_mul,
      map_mul, ← hb i]
    ring
  have hbir : ∀ s : ∀ i, L i, ∃ (n : ℕ) (r : R),
      algebraMap R (∀ i, L i) r = algebraMap R (∀ i, L i) (algebraMap A R f) ^ n * s := by
    intro s
    obtain ⟨g, b, hgb⟩ := hcommon s
    obtain ⟨a', ha'⟩ := exists_app_eq_of_le_of_isOpenImmersion (hopen := fun i => by
        have := hopen i
        rw [← morphismRestrict_ι]
        infer_instance) ν Sm (fun i i' y y' h h' => (hinj i i' y y' h h').1) hsurj
      (C.basicOpen f) hDSm (fun i => (P.presheaf.map
        (homOfLE ((ν i).preimage_mono (C.basicOpen_le f))).op).hom (b i))
    have hAf := hU.isLocalization_basicOpen f
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, han⟩ := IsLocalization.surj (Submonoid.powers f) a'
    have h1 : ∀ i, algebraMap A (B i) a = algebraMap A (B i) f ^ n * b i := by
      intro i
      have hres : ∀ c : A, ((ν i).app (C.basicOpen f)).hom
          (algebraMap A Γ(C, C.basicOpen f) c) =
          (P.presheaf.map (homOfLE ((ν i).preimage_mono (C.basicOpen_le f))).op).hom
            (algebraMap A (B i) c) := by
        intro c
        have := (ν i).naturality (homOfLE (C.basicOpen_le f)).op
        exact congrArg (fun ψ => ψ.hom c) this
      have h2 : (P.presheaf.map (homOfLE ((ν i).preimage_mono (C.basicOpen_le f))).op).hom
          (algebraMap A (B i) a) =
          (P.presheaf.map (homOfLE ((ν i).preimage_mono (C.basicOpen_le f))).op).hom
          (algebraMap A (B i) f ^ n * b i) := by
        have h3 := congrArg ((ν i).app (C.basicOpen f)).hom han
        rw [map_mul, ha' i, hres, hres] at h3
        rw [← h3, map_mul, map_pow, map_pow, mul_comm]
      have hD : ν i ⁻¹ᵁ C.basicOpen f = P.basicOpen (algebraMap A (B i) f) :=
        Scheme.preimage_basicOpen (ν i) f
      letI : Algebra (B i) Γ(P, ν i ⁻¹ᵁ C.basicOpen f) :=
        (P.presheaf.map (homOfLE ((ν i).preimage_mono (C.basicOpen_le f))).op).hom.toAlgebra
      have : IsLocalization.Away (algebraMap A (B i) f) Γ(P, ν i ⁻¹ᵁ C.basicOpen f) :=
        (hV i).isLocalization_of_eq_basicOpen _ _ hD
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists
        (Submonoid.powers (algebraMap A (B i) f)) Γ(P, ν i ⁻¹ᵁ C.basicOpen f)).mp h2
      have h4 : ∀ (j : ℕ) (c : B i), algebraMap A (B i) f ^ j * c = 0 → c = 0 := by
        intro j
        induction j with
        | zero => intro c hc; simpa using hc
        | succ j ih =>
          intro c hc
          refine ih c (hfregB i _ ?_)
          rw [← mul_assoc, ← pow_succ']
          exact hc
      refine sub_eq_zero.mp (h4 k _ ?_)
      rw [mul_sub, sub_eq_zero]
      exact hk
    refine ⟨n, IsLocalization.mk' R a g, funext fun i => ?_⟩
    have hu : IsUnit (algebraMap (B i) (L i) (algebraMap A (B i) g)) :=
      IsLocalization.map_units (L i)
        (⟨algebraMap A (B i) g, g, g.2, rfl⟩ : Algebra.algebraMapSubmonoid (B i) M)
    change algebraMap R (L i) (IsLocalization.mk' R a g) =
      algebraMap R (L i) (algebraMap A R f) ^ n * s i
    apply hu.mul_right_cancel
    rw [← hφA i g, ← map_mul, IsLocalization.mk'_spec, hφA, hφA, mul_assoc, hφA i g, hgb i,
      h1 i, map_mul, map_pow]
  obtain ⟨e⟩ := nonempty_algEquiv_integralClosure_of_birational L hL hinjRS (algebraMap A R f)
    hfregS hbir
  -- The base field.
  let κA : K →+* A := (((Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ U le_top).hom)
  letI : Algebra K A := κA.toAlgebra
  let κR : K →+* R :=
    (((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ C.presheaf.germ ⊤ x trivial).hom)
  letI : Algebra K R := κR.toAlgebra
  have hκ : ∀ c : K, algebraMap A R (κA c) = κR c := by
    intro c
    have h : π.appLE ⊤ U le_top ≫ C.presheaf.germ U x hxU =
        π.appTop ≫ C.presheaf.germ ⊤ x trivial := by
      rw [← C.presheaf.germ_res (homOfLE (le_top : U ≤ ⊤)) x hxU]
      change _ = π.app ⊤ ≫ C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ C.presheaf.germ U x hxU
      rw [Scheme.Hom.app_eq_appLE]
      exact (congrArg (· ≫ C.presheaf.germ U x hxU) (Scheme.Hom.appLE_map π _ _).symm).trans
        (Category.assoc _ _ _)
    exact congrArg (fun ψ => ψ.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) h
  have hnodal : Stacks.Curves.IsNodalAlgebra K R :=
    isNodalAlgebra_stalk_of_notMem_smoothLocus (K := K) (X := C) (x := x) hx
  letI : Algebra K (∀ i, L i) := ((algebraMap R (∀ i, L i)).comp κR).toAlgebra
  have : IsScalarTower K R (∀ i, L i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- Evaluation at a branch.
  have hxmem : ∀ (i : Fin m) (q : Spec (.of K) ⟶ P),
      ν i (q (IsLocalRing.closedPoint K)) = x → ⊤ ≤ q ⁻¹ᵁ (ν i ⁻¹ᵁ U) := by
    intro i q h t _
    change ν i (q t) ∈ U
    rw [Subsingleton.elim t (IsLocalRing.closedPoint K), h]
    exact hxU
  let ev : ∀ (i : Fin m) (q : Spec (.of K) ⟶ P), ⊤ ≤ q ⁻¹ᵁ (ν i ⁻¹ᵁ U) → B i →+* K :=
    fun i q h => (q.appLE (ν i ⁻¹ᵁ U) ⊤ h ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
  have hevne : ∀ i q h (b : B i), ev i q h b ≠ 0 ↔ q (IsLocalRing.closedPoint K) ∈ P.basicOpen b :=
    fun i q h b => appLE_ne_zero_iff q _ h b
  have hevM : ∀ i q (hq : ν i (q (IsLocalRing.closedPoint K)) = x) (g : M),
      ev i q (hxmem i q hq) (algebraMap A (B i) g) ≠ 0 := by
    intro i q hq g
    rw [hevne]
    change q _ ∈ P.basicOpen (((ν i).app U).hom g)
    rw [← Scheme.preimage_basicOpen]
    change ν i (q _) ∈ C.basicOpen (g : A)
    rw [hq]
    exact (hmemM g).mp g.2
  have hevK : ∀ i q (h : ⊤ ≤ q ⁻¹ᵁ (ν i ⁻¹ᵁ U)), q ≫ (P ↘ Spec (.of K)) = 𝟙 _ →
      ∀ c : K, ev i q h (algebraMap A (B i) (κA c)) = c := by
    intro i q h hq c
    have h0 : π.appLE ⊤ U le_top ≫ (ν i).app U ≫ q.appLE (ν i ⁻¹ᵁ U) ⊤ h = 𝟙 _ := by
      have h1 : q ≫ ν i ≫ π = 𝟙 _ := by rw [hν i, hq]
      have hid : ∀ (g : Spec (.of K) ⟶ Spec (.of K)) (e : ⊤ ≤ g ⁻¹ᵁ ⊤), g = 𝟙 _ →
          g.appLE ⊤ ⊤ e = 𝟙 _ := by
        intro g e hg
        subst hg
        exact Scheme.Hom.appLE_eq_id_of_eq_id rfl _ _
      rw [Scheme.Hom.app_eq_appLE]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.appLE (ν i ⁻¹ᵁ U) ⊤ h)
        (Scheme.Hom.appLE_comp_appLE (ν i) π ⊤ U (ν i ⁻¹ᵁ U) le_top le_rfl)).trans
        ((Scheme.Hom.appLE_comp_appLE q (ν i ≫ π) ⊤ (ν i ⁻¹ᵁ U) ⊤ le_top h).trans
          (hid _ _ h1)))
    have h2 := congrArg (fun ψ => (Scheme.ΓSpecIso (.of K)).hom.hom
      (ψ.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))) h0
    refine h2.trans ?_
    change (Scheme.ΓSpecIso (.of K)).hom.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c) = c
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of K)) c
  have hunits : ∀ i q (hq : ν i (q (IsLocalRing.closedPoint K)) = x)
      (g : Algebra.algebraMapSubmonoid (B i) M), IsUnit (ev i q (hxmem i q hq) g) := by
    rintro i q hq ⟨_, g, hg, rfl⟩
    exact isUnit_iff_ne_zero.mpr (hevM i q hq ⟨g, hg⟩)
  let evL : ∀ (i : Fin m) (q : Spec (.of K) ⟶ P),
      ν i (q (IsLocalRing.closedPoint K)) = x → L i →+* K :=
    fun i q hq => IsLocalization.lift (M := Algebra.algebraMapSubmonoid (B i) M)
      (g := ev i q (hxmem i q hq)) (hunits i q hq)
  have hevL : ∀ i q hq (b : B i), evL i q hq (algebraMap (B i) (L i) b) =
      ev i q (hxmem i q hq) b := fun i q hq b => IsLocalization.lift_eq _ b
  have hevLK : ∀ i q hq, q ≫ (P ↘ Spec (.of K)) = 𝟙 _ → ∀ c : K,
      evL i q hq (algebraMap R (L i) (κR c)) = c := by
    intro i q hq hqs c
    rw [← hκ, hφA, hevL i q hq]
    exact hevK i q _ hqs c
  let E : ∀ (i : Fin m) (q : Spec (.of K) ⟶ P),
      ν i (q (IsLocalRing.closedPoint K)) = x → q ≫ (P ↘ Spec (.of K)) = 𝟙 _ →
      (∀ i, L i) →ₐ[K] K :=
    fun i q hq hqs =>
      { (evL i q hq).comp (Pi.evalRingHom L i) with
        commutes' := fun c => hevLK i q hq hqs c }
  have hE : ∀ i q hq hqs (s : ∀ i, L i), E i q hq hqs s = evL i q hq (s i) := fun _ _ _ _ _ => rfl
  -- Every maximal ideal is the kernel of an evaluation at a branch.
  have hmax : ∀ n : Ideal (∀ i, L i), n.IsMaximal →
      ∃ (i : Fin m) (q : Spec (.of K) ⟶ P) (hq : ν i (q (IsLocalRing.closedPoint K)) = x)
        (hqs : q ≫ (P ↘ Spec (.of K)) = 𝟙 _), n = RingHom.ker (E i q hq hqs) := by
    intro n hn
    obtain ⟨i, P0, hP0⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨n, hn.isPrime⟩
    have hn' : n = P0.asIdeal.comap (Pi.evalRingHom L i) := (congrArg PrimeSpectrum.asIdeal hP0).symm
    have hP0max : P0.asIdeal.IsMaximal := by
      obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal P0.asIdeal P0.isPrime.ne_top
      have h1 : n = N.comap (Pi.evalRingHom L i) :=
        hn.eq_of_le (hN.isPrime.comap _).ne_top (hn' ▸ Ideal.comap_mono hle)
      have h2 : P0.asIdeal = N :=
        Ideal.comap_injective_of_surjective (Pi.evalRingHom L i)
          (Function.surjective_eval i) (hn'.symm.trans h1)
      exact h2 ▸ hN
    let n0 : Ideal (B i) := P0.asIdeal.comap (algebraMap (B i) (L i))
    have hn0prime : n0.IsPrime := Ideal.IsPrime.comap _
    have hn0A : n0.comap (algebraMap A (B i)) = p := by
      have h1 : (P0.asIdeal.comap (algebraMap R (L i))).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R (L i))
          (fun z => (hLint i).isIntegral z) P0.asIdeal
      have h2 := IsLocalRing.eq_maximalIdeal h1
      ext a
      rw [Ideal.mem_comap, Ideal.mem_comap, ← hφA, ← Ideal.mem_comap, h2]
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff R p a
    have hn0max : n0.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A (B i))
        (fun z => (hBint i).isIntegral z) n0 (hn0A ▸ hpmax)
    let y0 : PrimeSpectrum (B i) := ⟨n0, hn0prime⟩
    let y : P := (hV i).fromSpec y0
    have hyV : y ∈ ν i ⁻¹ᵁ U := by
      have : y ∈ Set.range (hV i).fromSpec := ⟨y0, rfl⟩
      rwa [IsAffineOpen.range_fromSpec] at this
    have hymem : ∀ b : B i, y ∈ P.basicOpen b ↔ b ∉ n0 := by
      intro b
      change y0 ∈ (hV i).fromSpec ⁻¹ᵁ P.basicOpen b ↔ _
      rw [(hV i).fromSpec_preimage_basicOpen b]
      rfl
    have hνy : ν i y = x := by
      have hz : ν i y ∈ U := hyV
      have h1 : (hU.primeIdealOf ⟨ν i y, hz⟩).asIdeal = p := by
        ext g
        have h2 : ν i y ∈ C.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨ν i y, hz⟩).asIdeal := by
          have h3 : hU.fromSpec (hU.primeIdealOf ⟨ν i y, hz⟩) ∈ C.basicOpen g ↔
              hU.primeIdealOf ⟨ν i y, hz⟩ ∈ PrimeSpectrum.basicOpen g := by
            change _ ∈ hU.fromSpec ⁻¹ᵁ C.basicOpen g ↔ _
            rw [hU.fromSpec_preimage_basicOpen g]
            rfl
          rwa [hU.fromSpec_primeIdealOf] at h3
        have h4 : ν i y ∈ C.basicOpen g ↔ y ∈ P.basicOpen (algebraMap A (B i) g) := by
          change _ ↔ y ∈ P.basicOpen (((ν i).app U).hom g)
          rw [← Scheme.preimage_basicOpen]
          rfl
        have h5 : g ∉ (hU.primeIdealOf ⟨ν i y, hz⟩).asIdeal ↔ g ∉ p := by
          rw [← h2, h4, hymem, ← Ideal.mem_comap, hn0A]
        exact not_iff_not.mp h5
      have h6 : hU.primeIdealOf ⟨ν i y, hz⟩ = hU.primeIdealOf ⟨x, hxU⟩ := PrimeSpectrum.ext h1
      have h7 := congrArg hU.fromSpec h6
      rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h7
    obtain ⟨q, hqs, hyq⟩ := hbranch i y (hνy ▸ hx)
    have hqy : q (IsLocalRing.closedPoint K) = y := by
      obtain ⟨t, ht⟩ := hyq
      rwa [Subsingleton.elim t (IsLocalRing.closedPoint K)] at ht
    have hq : ν i (q (IsLocalRing.closedPoint K)) = x := by rw [hqy, hνy]
    refine ⟨i, q, hq, hqs, ?_⟩
    have hEker : (RingHom.ker (E i q hq hqs)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective (E i q hq hqs) fun c =>
        ⟨algebraMap K _ c, (E i q hq hqs).commutes c⟩
    refine hn.eq_of_le hEker.ne_top fun s hs => ?_
    rw [RingHom.mem_ker, hE i q hq hqs]
    rw [hn'] at hs
    have hs' : s i ∈ P0.asIdeal := hs
    obtain ⟨⟨b, g⟩, hbg⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid (B i) M) (s i)
    have hb : b ∈ n0 := by
      change algebraMap (B i) (L i) b ∈ P0.asIdeal
      rw [← hbg]
      exact Ideal.mul_mem_right _ _ hs'
    have hb0 : ev i q (hxmem i q hq) b = 0 := by
      by_contra h
      have h' := (hevne _ _ _ _).mp h
      rw [hqy, hymem] at h'
      exact h' hb
    have h1 := congrArg (evL i q hq) hbg
    rw [map_mul, hevL i q hq, hevL i q hq, hb0] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hunits i q hq g).ne_zero
  have : IsNoetherianRing R := inferInstance
  have hsepK : ∀ ε ε' : (∀ i, L i) →ₐ[K] K, RingHom.ker ε = RingHom.ker ε' → ε = ε' := by
    intro ε ε' h
    ext s
    have h1 : s - algebraMap K _ (ε s) ∈ RingHom.ker ε := by simp [RingHom.mem_ker]
    rw [h, RingHom.mem_ker, map_sub, ε'.commutes, sub_eq_zero] at h1
    exact h1.symm
  obtain ⟨ε₁, ε₂, hne12, hall, heq⟩ := exists_two_points_of_split_node K R hnodal (∀ i, L i) e
    (fun n hn => by
      obtain ⟨i, q, hq, hqs, h⟩ := hmax n hn
      exact ⟨E i q hq hqs, h⟩)
  have hrep : ∀ ε : (∀ i, L i) →ₐ[K] K,
      ∃ (i : Fin m) (q : Spec (.of K) ⟶ P) (hq : ν i (q (IsLocalRing.closedPoint K)) = x)
        (hqs : q ≫ (P ↘ Spec (.of K)) = 𝟙 _), ε = E i q hq hqs := by
    intro ε
    have : (RingHom.ker ε).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ε fun c => ⟨algebraMap K _ c, ε.commutes c⟩
    obtain ⟨i, q, hq, hqs, h⟩ := hmax _ this
    exact ⟨i, q, hq, hqs, hsepK _ _ h⟩
  obtain ⟨i₁, q₁, hq₁, hqs₁, h1⟩ := hrep ε₁
  obtain ⟨i₂, q₂, hq₂, hqs₂, h2⟩ := hrep ε₂
  have hEinj : ∀ i q hq hqs i' q' hq' hqs', E i q hq hqs = E i' q' hq' hqs' → i = i' ∧ q = q' := by
    intro i q hq hqs i' q' hq' hqs' h
    have hi : i = i' := by
      by_contra hii
      have h3 := DFunLike.congr_fun h (Pi.single i 1)
      rw [hE i q hq hqs, hE i' q' hq' hqs', Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hii),
        map_one, map_zero] at h3
      exact one_ne_zero h3
    subst hi
    refine ⟨rfl, ?_⟩
    refine eq_of_apply_closedPoint_eq_of_comp_eq_id hqs hqs' ?_
    by_contra hpt
    have hmemV : ∀ (r : Spec (.of K) ⟶ P), ν i (r (IsLocalRing.closedPoint K)) = x →
        r (IsLocalRing.closedPoint K) ∈ ν i ⁻¹ᵁ U := fun r hr => by
      change ν i (r _) ∈ U
      rw [hr]
      exact hxU
    have hcl : IsClosed ({q' (IsLocalRing.closedPoint K)} : Set P) := by
      have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (P ↘ Spec (.of K))
      have h4 : IsClosedImmersion q' := isClosedImmersion_of_comp_eq_id (P ↘ Spec (.of K)) q' hqs'
      have h5 := q'.isClosedEmbedding.isClosed_range
      have h6 : Set.range q' = {q' (IsLocalRing.closedPoint K)} := by
        rw [Set.range_eq_singleton_iff]
        intro t
        rw [Subsingleton.elim t (IsLocalRing.closedPoint K)]
      rwa [h6] at h5
    obtain ⟨b, hb, hqb⟩ := (hV i).exists_basicOpen_le
      (V := (ν i ⁻¹ᵁ U) ⊓ ⟨{q' (IsLocalRing.closedPoint K)}ᶜ, hcl.isOpen_compl⟩)
      ⟨q (IsLocalRing.closedPoint K), ⟨hmemV q hq, hpt⟩⟩ (hmemV q hq)
    have h7 : ev i q (hxmem i q hq) b ≠ 0 := (hevne _ _ _ _).mpr hqb
    have h8 : ev i q' (hxmem i q' hq') b = 0 := by
      by_contra h9
      exact (hb ((hevne _ _ _ _).mp h9)).2 rfl
    have h10 := DFunLike.congr_fun h (Pi.single i (algebraMap (B i) (L i) b))
    rw [hE i q hq hqs, hE i q' hq' hqs', Pi.single_eq_same, hevL i q hq, hevL i q' hq', h8] at h10
    exact h7 h10
  refine ⟨i₁, i₂, q₁, q₂, hqs₁, hqs₂, hq₁, hq₂, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hi, hq⟩
    apply hne12
    subst hi hq
    rw [h1, h2]
  · intro i q hqs hq
    rcases hall (E i q hq hqs) with h | h
    · exact Or.inl (hEinj i q hq hqs i₁ q₁ hq₁ hqs₁ (h.trans h1))
    · exact Or.inr (hEinj i q hq hqs i₂ q₂ hq₂ hqs₂ (h.trans h2))
  · intro e₁ e₂ t ht
    let s : ∀ i, L i := fun i => algebraMap (B i) (L i) (t i)
    have hs : ε₁ s = ε₂ s := by
      rw [h1, h2, hE i₁ q₁ hq₁ hqs₁, hE i₂ q₂ hq₂ hqs₂]
      change evL i₁ q₁ hq₁ (algebraMap _ _ (t i₁)) = evL i₂ q₂ hq₂ (algebraMap _ _ (t i₂))
      rw [hevL i₁ q₁ hq₁, hevL i₂ q₂ hq₂]
      exact ht
    obtain ⟨r, hr⟩ := heq s hs
    obtain ⟨⟨a, g⟩, hag⟩ := IsLocalization.surj M r
    have h3 : ∀ i, ∃ h : M, algebraMap A (B i) h * (t i * algebraMap A (B i) g) =
        algebraMap A (B i) h * algebraMap A (B i) a := by
      intro i
      have h4 : algebraMap (B i) (L i) (t i * algebraMap A (B i) g) =
          algebraMap (B i) (L i) (algebraMap A (B i) a) := by
        rw [map_mul, ← hφA, ← hφA, ← hag, map_mul]
        congr 1
        exact (congrFun hr i).symm
      obtain ⟨⟨_, h, hh, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists
        (Algebra.algebraMapSubmonoid (B i) M) (L i)).mp h4
      exact ⟨⟨h, hh⟩, hc⟩
    choose h hh using h3
    let h' : M := ∏ i, h i
    have h5 : ∀ i, algebraMap A (B i) h' * (t i * algebraMap A (B i) g) =
        algebraMap A (B i) h' * algebraMap A (B i) a := by
      intro i
      have : (h' : A) = ((∏ j ∈ Finset.univ.erase i, h j : M) : A) * h i := by
        rw [← Submonoid.coe_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rw [this, map_mul, mul_assoc, mul_assoc, hh i]
    let d : A := h' * g
    have hdM : d ∈ M := M.mul_mem h'.2 g.2
    have hxd : x ∈ C.basicOpen d := (hmemM d).mp hdM
    refine ⟨C.basicOpen d, C.basicOpen_le d, hxd, ?_⟩
    have hAd := hU.isLocalization_basicOpen d
    refine ⟨IsLocalization.mk' Γ(C, C.basicOpen d) (h' * a : A)
      (⟨d, Submonoid.mem_powers d⟩ : Submonoid.powers d), fun i => ?_⟩
    have hres : ∀ c : A, ((ν i).app (C.basicOpen d)).hom
        (algebraMap A Γ(C, C.basicOpen d) c) =
        (P.presheaf.map (homOfLE ((ν i).preimage_mono (C.basicOpen_le d))).op).hom
          (algebraMap A (B i) c) := by
      intro c
      have := (ν i).naturality (homOfLE (C.basicOpen_le d)).op
      exact congrArg (fun ψ => ψ.hom c) this
    have hu : IsUnit (((ν i).app (C.basicOpen d)).hom (algebraMap A Γ(C, C.basicOpen d) d)) :=
      (IsLocalization.map_units Γ(C, C.basicOpen d)
        (⟨d, Submonoid.mem_powers d⟩ : Submonoid.powers d)).map _
    apply hu.mul_right_cancel
    rw [← map_mul, IsLocalization.mk'_spec, hres, hres, ← map_mul]
    congr 1
    change algebraMap A (B i) (h' * a) = t i * algebraMap A (B i) (h' * g)
    rw [map_mul, map_mul, ← h5 i]
    ring
  · intro c
    obtain ⟨s, hs⟩ := Stacks.Curves.surjective_sub_of_ne hne12 c
    obtain ⟨g, b, hgb⟩ := hcommon s
    refine ⟨C.basicOpen (g : A), C.basicOpen_le _, (hmemM g).mp g.2, ?_⟩
    have hle : ∀ i, ν i ⁻¹ᵁ C.basicOpen (g : A) ≤ ν i ⁻¹ᵁ U :=
      fun i => (ν i).preimage_mono (C.basicOpen_le _)
    have hgu : ∀ i, IsUnit ((P.presheaf.map (homOfLE (hle i)).op).hom (algebraMap A (B i) g)) := by
      intro i
      have h3 : ((ν i).app (C.basicOpen (g : A))).hom
          (algebraMap A Γ(C, C.basicOpen (g : A)) g) =
          (P.presheaf.map (homOfLE (hle i)).op).hom (algebraMap A (B i) g) := by
        have := (ν i).naturality (homOfLE (C.basicOpen_le (g : A))).op
        exact congrArg (fun ψ => ψ.hom (g : A)) this
      rw [← h3]
      exact (RingedSpace.isUnit_res_basicOpen C.toRingedSpace (g : A)).map _
    refine ⟨fun i => (P.presheaf.map (homOfLE (hle i)).op).hom (b i) * ↑(hgu i).unit⁻¹,
      fun e₁ e₂ => ?_⟩
    have hev : ∀ i q (hq : ν i (q (IsLocalRing.closedPoint K)) = x)
        (hqs : q ≫ (P ↘ Spec (.of K)) = 𝟙 _)
        (e : ⊤ ≤ q ⁻¹ᵁ (ν i ⁻¹ᵁ C.basicOpen (g : A))),
        (q.appLE (ν i ⁻¹ᵁ C.basicOpen (g : A)) ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
          ((P.presheaf.map (homOfLE (hle i)).op).hom (b i) * ↑(hgu i).unit⁻¹) =
          E i q hq hqs s := by
      intro i q hq hqs e
      set ψ := (q.appLE (ν i ⁻¹ᵁ C.basicOpen (g : A)) ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
        with hψ
      have h4 : ∀ z : B i, ψ ((P.presheaf.map (homOfLE (hle i)).op).hom z) =
          ev i q (hxmem i q hq) z := by
        intro z
        have h5 : P.presheaf.map (homOfLE (hle i)).op ≫
            q.appLE (ν i ⁻¹ᵁ C.basicOpen (g : A)) ⊤ e =
            q.appLE (ν i ⁻¹ᵁ U) ⊤ (hxmem i q hq) := Scheme.Hom.map_appLE _ _ _
        exact congrArg (fun χ => (Scheme.ΓSpecIso (.of K)).hom.hom (χ.hom z)) h5
      have h6 : ψ ↑(hgu i).unit⁻¹ * ev i q (hxmem i q hq) (algebraMap A (B i) g) = 1 := by
        rw [← h4, ← map_mul, IsUnit.val_inv_mul, map_one]
      have h7 := congrArg (evL i q hq) (hgb i)
      rw [map_mul, hevL i q hq, hevL i q hq] at h7
      rw [hE i q hq hqs, map_mul, h4, ← h7, mul_assoc, mul_comm (ev i q (hxmem i q hq) _), h6, mul_one]
    rw [hev i₁ q₁ hq₁ hqs₁, hev i₂ q₂ hq₂ hqs₂, ← h1, ← h2]
    exact hs

end HodgeAtoms.Stack
