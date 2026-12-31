module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_projective_ranks
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- A surjection between finite projective modules has finite projective kernel. -/
@[blueprint "affine_surjective_two_term_kernel_finite_projective"]
private theorem HodgeAtoms.affineSurjectiveTwoTermKernelFiniteProjective
    {A : Type u} [CommRing A] {P Q : Type u}
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (f : P →ₗ[A] Q)
    (hPfinite : Module.Finite A P) (hPprojective : Module.Projective A P)
    (hQprojective : Module.Projective A Q)
    (hf : Function.Surjective f) :
    Module.Finite A (LinearMap.ker f) ∧ Module.Projective A (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let r : P →ₗ[A] LinearMap.ker f :=
    { toFun := fun x => ⟨x - s (f x), by
        rw [LinearMap.mem_ker, map_sub]
        have hfs : f (s (f x)) = f x := LinearMap.congr_fun hs (f x)
        rw [hfs, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun c x => Subtype.ext (by simp [smul_sub]) }
  have hri : r.comp (LinearMap.ker f).subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    simp [r, LinearMap.mem_ker.mp hx]
  have hrSurj : Function.Surjective r := Function.RightInverse.surjective (LinearMap.congr_fun hri)
  exact ⟨Module.Finite.of_surjective r hrSurj,
    Module.Projective.of_split (LinearMap.ker f).subtype r hri⟩

/-- A termwise-surjective two-term quasi-isomorphism has exact kernel differentials. -/
@[blueprint "affine_surjective_two_term_kernel_exact"]
private theorem HodgeAtoms.affineSurjectiveTwoTermKernelExact
    {A : Type u} [CommRing A] [Nontrivial A] {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom) :
    let M := LinearMap.ker (f.f (-1)).hom
    let inc := (K.d (-1) 0).hom.comp M.subtype
    Function.Injective inc ∧ Function.Exact inc (f.f 0).hom ∧
      Function.Injective M.subtype ∧ Function.Exact M.subtype (f.f (-1)).hom := by
  let M := LinearMap.ker (f.f (-1)).hom
  let inc := (K.d (-1) 0).hom.comp M.subtype
  change Function.Injective inc ∧ Function.Exact inc (f.f 0).hom ∧
    Function.Injective M.subtype ∧ Function.Exact M.subtype (f.f (-1)).hom
  have hKminus2 : Subsingleton (K.X (-2)) :=
    hK.support (-2) (by norm_num) (by norm_num)
  have hLminus2 : Subsingleton (L.X (-2)) :=
    hL.support (-2) (by norm_num) (by norm_num)
  have hKone : Subsingleton (K.X 1) :=
    hK.support 1 (by norm_num) (by norm_num)
  have hqminus1 :=
    (CochainComplex.moduleCat_quasiIsoAt_iff f (-1)).1
      (inferInstance : QuasiIsoAt f (-1))
  have hqzero :=
    (CochainComplex.moduleCat_quasiIsoAt_iff f 0).1
      (inferInstance : QuasiIsoAt f 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    change (K.d (-1) 0).hom (x : K.X (-1)) =
      (K.d (-1) 0).hom (y : K.X (-1)) at hxy
    have hcycle : (K.d (-1) 0).hom (x.1 - y.1) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hx0 : (f.f (-1)).hom x.1 = 0 := LinearMap.mem_ker.mp x.2
    have hy0 : (f.f (-1)).hom y.1 = 0 := LinearMap.mem_ker.mp y.2
    have hfzero : (f.f (-1)).hom (x.1 - y.1) = 0 := by
      rw [map_sub, hx0, hy0, sub_self]
    obtain ⟨a, ha⟩ := hqminus1.2 (x.1 - y.1) hcycle 0 (by simp [hfzero])
    have hKminus2' : Subsingleton (K.X (-1 - 1)) := by simpa using hKminus2
    letI : Subsingleton (K.X (-1 - 1)) := hKminus2'
    have ha0 : a = 0 := Subsingleton.elim _ _
    have hdiff : x.1 - y.1 = 0 := by
      simpa [ha0] using ha.symm
    exact sub_eq_zero.mp hdiff
  · intro z
    constructor
    · intro hz
      have hcycle : (K.d 0 1).hom z = 0 := by
        letI : Subsingleton (K.X 1) := hKone
        exact Subsingleton.elim _ _
      obtain ⟨a, ha⟩ := hqzero.2 z hcycle 0 (by simp [hz])
      have hidx : (0 : ℤ) - 1 = -1 := by norm_num
      let a' : K.X (-1) := hidx ▸ a
      have ha' : (K.d (-1) 0).hom a' = z := by
        simpa [a', hidx] using ha
      have hay : (L.d (-1) 0).hom ((f.f (-1)).hom a') = 0 := by
        rw [HomologicalComplex.Hom.comm_apply, ha', hz]
      obtain ⟨x, hx, b, hb⟩ := hqminus1.1 ((f.f (-1)).hom a') hay
      have hLminus2' : Subsingleton (L.X (-1 - 1)) := by simpa using hLminus2
      letI : Subsingleton (L.X (-1 - 1)) := hLminus2' 
      have hb0 : b = 0 := Subsingleton.elim _ _
      have hfdiff : (f.f (-1)).hom a' - (f.f (-1)).hom x = 0 := by
        simpa [hb0] using hb.symm
      have hfa : (f.f (-1)).hom a' = (f.f (-1)).hom x := sub_eq_zero.mp hfdiff
      have hx' : (K.d (-1) 0).hom x = 0 := by simpa using hx
      let u : K.X (-1) := a' - x
      have hu : (f.f (-1)).hom u = 0 := by
        dsimp [u]
        rw [map_sub, hfa, sub_self]
      let m : M := ⟨u, LinearMap.mem_ker.mpr hu⟩
      exact ⟨m, by
        change (K.d (-1) 0).hom u = z
        dsimp [u]
        rw [map_sub, hx', sub_zero, ha']⟩
    · rintro ⟨m, hm⟩
      rw [← hm]
      change (f.f 0).hom ((K.d (-1) 0).hom (m : K.X (-1))) = 0
      have hm0 : (f.f (-1)).hom (m : K.X (-1)) = 0 :=
        LinearMap.mem_ker.mp m.property
      rw [← HomologicalComplex.Hom.comm_apply, hm0, map_zero]
  · intro x y hxy
    exact Subtype.ext hxy
  · intro z
    constructor
    · intro hz
      exact ⟨⟨z, LinearMap.mem_ker.mpr hz⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      exact LinearMap.mem_ker.mp m.property

/-- Constant stalk ranks add in two short exact sequences with common kernel. -/
@[blueprint "affine_surjective_two_term_kernel_rank"]
private theorem HodgeAtoms.affineSurjectiveTwoTermKernelRank
    {A : Type u} [CommRing A] [Nontrivial A]
    {M P₀ Q₀ P₁ Q₁ : Type u}
    [AddCommGroup M] [Module A M]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup Q₀] [Module A Q₀]
    [AddCommGroup P₁] [Module A P₁] [AddCommGroup Q₁] [Module A Q₁]
    {k₀ k₁ l₀ l₁ : ℕ}
    (hMfinite : Module.Finite A M) (hMprojective : Module.Projective A M)
    (hP₀finite : Module.Finite A P₀) (hP₀projective : Module.Projective A P₀)
    (hQ₀finite : Module.Finite A Q₀) (hQ₀projective : Module.Projective A Q₀)
    (hP₁finite : Module.Finite A P₁) (hP₁projective : Module.Projective A P₁)
    (hQ₁finite : Module.Finite A Q₁) (hQ₁projective : Module.Projective A Q₁)
    (i₀ : M →ₗ[A] P₀) (q₀ : P₀ →ₗ[A] Q₀)
    (hi₀ : Function.Injective i₀) (he₀ : Function.Exact i₀ q₀)
    (hq₀ : Function.Surjective q₀)
    (i₁ : M →ₗ[A] P₁) (q₁ : P₁ →ₗ[A] Q₁)
    (hi₁ : Function.Injective i₁) (he₁ : Function.Exact i₁ q₁)
    (hq₁ : Function.Surjective q₁)
    (hP₀rank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) P₀ p = k₀)
    (hP₁rank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) P₁ p = k₁)
    (hQ₀rank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) Q₀ p = l₀)
    (hQ₁rank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) Q₁ p = l₁) :
    ∃ m : ℕ, m + l₀ = k₀ ∧ m + l₁ = k₁ ∧
      ∀ p, Module.rankAtStalk (R := A) M p = m := by
  letI : Module.Finite A M := hMfinite
  letI : Module.Projective A M := hMprojective
  letI : Module.Finite A P₀ := hP₀finite
  letI : Module.Projective A P₀ := hP₀projective
  letI : Module.Finite A Q₀ := hQ₀finite
  letI : Module.Projective A Q₀ := hQ₀projective
  letI : Module.Finite A P₁ := hP₁finite
  letI : Module.Projective A P₁ := hP₁projective
  letI : Module.Finite A Q₁ := hQ₁finite
  letI : Module.Projective A Q₁ := hQ₁projective
  have splitEquiv {P Q : Type u} [AddCommGroup P] [Module A P]
      [AddCommGroup Q] [Module A Q]
      (i : M →ₗ[A] P) (q : P →ₗ[A] Q) (hi : Function.Injective i)
      (he : Function.Exact i q) (hq : Function.Surjective q)
      (hP : Module.Projective A P) (hQ : Module.Projective A Q) :
      (M × Q) ≃ₗ[A] P := by
    letI : Module.Projective A P := hP
    have hsplit := (Module.Projective.iff_split_of_projective q hq).mp hQ
    let s : Q →ₗ[A] P := Classical.choose hsplit
    have hs := Classical.choose_spec hsplit
    have hqs : ∀ x : Q, q (s x) = x := by
      intro x
      have hx := congrArg (fun g : Q →ₗ[A] Q => g x) hs
      simpa using hx
    have hiq (x : M) : q (i x) = 0 := by
      exact (he (i x)).2 ⟨x, rfl⟩
    let e : M × Q →ₗ[A] P :=
      i.comp (LinearMap.fst A M Q) + s.comp (LinearMap.snd A M Q)
    have hbij : Function.Bijective e := by
      constructor
      · intro x y hxy
        have hqxy : x.2 = y.2 := by
          have h := congrArg q hxy
          simpa [e, LinearMap.comp_apply, hiq, hqs] using h
        have hixy : i x.1 = i y.1 := by
          have h := hxy
          change i x.1 + s x.2 = i y.1 + s y.2 at h
          rw [hqxy] at h
          exact add_right_cancel h
        exact Prod.ext (hi hixy) hqxy
      · intro z
        have hz : q (z - s (q z)) = 0 := by
          rw [map_sub, hqs, sub_self]
        have hker : z - s (q z) ∈ LinearMap.ker q := LinearMap.mem_ker.mpr hz
        have hrange : z - s (q z) ∈ LinearMap.range i := (he _).1 hker
        obtain ⟨m, hm⟩ := LinearMap.mem_range.mp hrange
        refine ⟨(m, q z), ?_⟩
        change i m + s (q z) = z
        rw [hm]
        simp
    simpa only using (LinearEquiv.ofBijective e hbij)
  have h₀ : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M p + l₀ = k₀ := by
    intro p
    have h := congrFun (Module.rankAtStalk_eq_of_equiv (R := A) (M := M × Q₀)
      (splitEquiv i₀ q₀ hi₀ he₀ hq₀ hP₀projective hQ₀projective)) p
    rw [Module.rankAtStalk_prod] at h
    change Module.rankAtStalk (R := A) M p + Module.rankAtStalk (R := A) Q₀ p =
      Module.rankAtStalk (R := A) P₀ p at h
    rw [hP₀rank p, hQ₀rank p] at h
    exact h
  have h₁ : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) M p + l₁ = k₁ := by
    intro p
    have h := congrFun (Module.rankAtStalk_eq_of_equiv (R := A) (M := M × Q₁)
      (splitEquiv i₁ q₁ hi₁ he₁ hq₁ hP₁projective hQ₁projective)) p
    rw [Module.rankAtStalk_prod] at h
    change Module.rankAtStalk (R := A) M p + Module.rankAtStalk (R := A) Q₁ p =
      Module.rankAtStalk (R := A) P₁ p at h
    rw [hP₁rank p, hQ₁rank p] at h
    exact h
  let p : PrimeSpectrum A := Classical.choice (inferInstance : Nonempty (PrimeSpectrum A))
  refine ⟨Module.rankAtStalk (R := A) M p, h₀ p, h₁ p, ?_⟩
  intro p'
  exact Nat.add_right_cancel ((h₀ p').trans (h₀ p).symm)

/-- A termwise-surjective two-term quasi-isomorphism has a finite projective kernel,
whose differential identifies its degree `-1` and degree `0` terms. -/
@[blueprint "affine_surjective_two_term_kernel"]
theorem HodgeAtoms.affineSurjectiveTwoTermKernel
    {A : Type u} [CommRing A] [Nontrivial A] {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom) :
    let M := LinearMap.ker (f.f (-1)).hom
    let inc := (K.d (-1) 0).hom.comp M.subtype
    Module.Finite A M ∧ Module.Projective A M ∧
      Function.Injective inc ∧ Function.Exact inc (f.f 0).hom ∧
      ∃ m : ℕ, m + l₀ = k₀ ∧ m + l₁ = k₁ ∧
        ∀ p, Module.rankAtStalk (R := A) M p = m := by
  let M := LinearMap.ker (f.f (-1)).hom
  let inc := (K.d (-1) 0).hom.comp M.subtype
  change Module.Finite A M ∧ Module.Projective A M ∧
    Function.Injective inc ∧ Function.Exact inc (f.f 0).hom ∧
      (∃ m : ℕ, m + l₀ = k₀ ∧ m + l₁ = k₁ ∧
        ∀ p, Module.rankAtStalk (R := A) M p = m)
  have hM := HodgeAtoms.affineSurjectiveTwoTermKernelFiniteProjective
    (f.f (-1)).hom hK.finite₁ hK.projective₁ hL.projective₁ hs₁
  have hexact := HodgeAtoms.affineSurjectiveTwoTermKernelExact hK hL f hs₀ hs₁
  rcases hexact with ⟨hinc_injective, hinc_exact, hsub_injective, hsub_exact⟩
  have hrank := HodgeAtoms.affineSurjectiveTwoTermKernelRank
    hM.1 hM.2
    hK.finite₀ hK.projective₀ hL.finite₀ hL.projective₀
    hK.finite₁ hK.projective₁ hL.finite₁ hL.projective₁
    inc (f.f 0).hom hinc_injective hinc_exact hs₀
    M.subtype (f.f (-1)).hom hsub_injective hsub_exact hs₁
    hK.rank₀ hK.rank₁ hL.rank₀ hL.rank₁
  exact ⟨hM.1, hM.2, hinc_injective, hinc_exact, hrank⟩
