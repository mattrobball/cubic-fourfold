module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.SectionRingChartMap.Multiplicative
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios
import TauCeti.Topology.Sheaves.Presheaf

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open Stacks.Ample Stacks.AmpleFiniteAvoidance
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (powSections mul mulMap sectionRing)
open Stacks.SectionProduct (globalSection)
open Stacks.SectionExtension (resTop)
open Stacks.SectionRingChartMap (ratio ratio_smul_resTop ratio_unique nvOpen_mul)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (secOf globalSection_secOf)

universe u

namespace HodgeAtoms

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The restriction to `V` of the degree-`k` part of an element of the section ring. -/
private noncomputable def sectionRestrict (V : X.Opens) (k : ℕ) (z : sectionRing L) :
    Γ(natTensorPow L k, V) :=
  resTop V (globalSection X (natTensorPow L k) (z k))

private theorem sectionRestrict_add (V : X.Opens) (k : ℕ) (z w : sectionRing L) :
    sectionRestrict L V k (z + w) = sectionRestrict L V k z + sectionRestrict L V k w := by
  unfold sectionRestrict resTop
  rw [DirectSum.add_apply]
  rw [show globalSection X (natTensorPow L k) (z k + w k)
      = globalSection X _ (z k) + globalSection X _ (w k) from
    map_add (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _) _ _]
  exact map_add _ _ _

private theorem sectionRestrict_zero (V : X.Opens) (k : ℕ) :
    sectionRestrict L V k 0 = 0 := by
  have h := sectionRestrict_add L V k 0 0
  rw [add_zero] at h
  simpa using h

private theorem sectionRestrict_neg (V : X.Opens) (k : ℕ) (z : sectionRing L) :
    sectionRestrict L V k (-z) = -sectionRestrict L V k z := by
  have h := sectionRestrict_add L V k (-z) z
  rw [neg_add_cancel, sectionRestrict_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem sectionRestrict_res {V W : X.Opens} (h : W ≤ V) (k : ℕ) (z : sectionRing L) :
    (natTensorPow L k).presheaf.map (homOfLE h).op (sectionRestrict L V k z)
      = sectionRestrict L W k z := by
  unfold sectionRestrict resTop
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Multiplying on the left by a homogeneous element is linear on restrictions. -/
private theorem sectionRestrict_mul_left {V : X.Opens} {m n k : ℕ} (hk : m + n = k)
    {x t t' : sectionRing L} (hx : x ∈ grading L m) (ht : t ∈ grading L n)
    (ht' : t' ∈ grading L n) (g : Γ(X, V))
    (h : sectionRestrict L V n t = g • sectionRestrict L V n t') :
    sectionRestrict L V k (x * t) = g • sectionRestrict L V k (x * t') := by
  subst hk
  obtain ⟨xs, rfl⟩ := Stacks.ExternalGrading.mem_summand_iff.mp hx
  obtain ⟨ts, rfl⟩ := Stacks.ExternalGrading.mem_summand_iff.mp ht
  obtain ⟨ts', rfl⟩ := Stacks.ExternalGrading.mem_summand_iff.mp ht'
  have key : ∀ y : powSections L n,
      sectionRestrict L V (m + n) (DirectSum.of (powSections L) m xs
          * DirectSum.of (powSections L) n y)
        = (mulMap xs n).app V (sectionRestrict L V n (DirectSum.of (powSections L) n y)) := by
    intro y
    unfold sectionRestrict
    rw [Stacks.SectionProduct.of_mul_of, DirectSum.of_eq_same, DirectSum.of_eq_same,
      Stacks.SectionProduct.globalSection_mul]
    exact (PresheafOfModules.naturality_apply (mulMap xs n).val
      (homOfLE (le_top : V ≤ ⊤)).op (globalSection X _ y)).symm
  rw [key, key, h]
  exact Scheme.Modules.Hom.app_smul (mulMap xs n) g _

/-- The powers of a degree-one section, with their degrees on the nose. -/
private noncomputable def sectionPw (a : powSections L 1) : (m : ℕ) → powSections L m
  | 0 => GradedMonoid.GOne.one
  | m + 1 => mul (sectionPw a m) a

private theorem of_sectionPw (a : powSections L 1) (m : ℕ) :
    DirectSum.of (powSections L) m (sectionPw L a m)
      = DirectSum.of (powSections L) 1 a ^ m := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ, ← ih, Stacks.SectionProduct.of_mul_of]
    rfl

private theorem le_nvOpen_sectionPw (a : powSections L 1) (m : ℕ) :
    nvOpen L a ≤ nvOpen L (sectionPw L a m) := by
  induction m with
  | zero =>
    have h1 : mul a (sectionPw L a 0) = a := by
      apply DirectSum.of_injective (β := powSections L) 1
      have h := Stacks.SectionProduct.of_mul_of L 1 0 a (sectionPw L a 0)
      rw [of_sectionPw, pow_zero, mul_one] at h
      exact h.symm
    have h2 := nvOpen_mul L a (sectionPw L a 0)
    rw [h1] at h2
    exact h2.le.trans inf_le_right
  | succ m ih =>
    exact (le_inf ih le_rfl).trans (nvOpen_mul L (sectionPw L a m) a).ge

/-- `z` is `f` times the `m`-th power of `a` on `V`. -/
private def IsRatio (a : powSections L 1) (V : X.Opens) (m : ℕ) (z : sectionRing L)
    (f : Γ(X, V)) : Prop :=
  sectionRestrict L V m z
    = f • sectionRestrict L V m (DirectSum.of (powSections L) 1 a ^ m)

private theorem sectionRestrict_pow (a : powSections L 1) (V : X.Opens) (m : ℕ) :
    sectionRestrict L V m (DirectSum.of (powSections L) 1 a ^ m)
      = resTop V (globalSection X (natTensorPow L m) (sectionPw L a m)) := by
  unfold sectionRestrict
  rw [← of_sectionPw, DirectSum.of_eq_same]

private theorem exists_isRatio (a : powSections L 1) {V : X.Opens} (hV : V ≤ nvOpen L a)
    (m : ℕ) (z : sectionRing L) : ∃ f, IsRatio L a V m z f := by
  refine ⟨ratio L (sectionPw L a m) (hV.trans (le_nvOpen_sectionPw L a m)) (z m), ?_⟩
  unfold IsRatio
  rw [sectionRestrict_pow]
  exact (ratio_smul_resTop L _ _ _).symm

private theorem IsRatio.unique {a : powSections L 1} {V : X.Opens} (hV : V ≤ nvOpen L a)
    {m : ℕ} {z : sectionRing L} {f g : Γ(X, V)} (hf : IsRatio L a V m z f)
    (hg : IsRatio L a V m z g) : f = g := by
  have key : ∀ e, IsRatio L a V m z e →
      ratio L (sectionPw L a m) (hV.trans (le_nvOpen_sectionPw L a m)) (z m) = e := by
    intro e he
    refine ratio_unique L _ _ _ e ?_
    unfold IsRatio at he
    rw [sectionRestrict_pow] at he
    exact he
  rw [← key f hf, ← key g hg]

private theorem isRatio_pow_self (a : powSections L 1) (V : X.Opens) (m : ℕ) :
    IsRatio L a V m (DirectSum.of (powSections L) 1 a ^ m) 1 := by
  unfold IsRatio
  rw [one_smul]

private theorem isRatio_zero (a : powSections L 1) (V : X.Opens) (m : ℕ) :
    IsRatio L a V m 0 0 := by
  unfold IsRatio
  rw [zero_smul, sectionRestrict_zero]

private theorem IsRatio.add {a : powSections L 1} {V : X.Opens} {m : ℕ} {z w : sectionRing L}
    {f g : Γ(X, V)} (hf : IsRatio L a V m z f) (hg : IsRatio L a V m w g) :
    IsRatio L a V m (z + w) (f + g) := by
  unfold IsRatio at *
  rw [sectionRestrict_add, add_smul, hf, hg]

private theorem IsRatio.neg {a : powSections L 1} {V : X.Opens} {m : ℕ} {z : sectionRing L}
    {f : Γ(X, V)} (hf : IsRatio L a V m z f) : IsRatio L a V m (-z) (-f) := by
  unfold IsRatio at *
  rw [sectionRestrict_neg, neg_smul, hf]

private theorem IsRatio.restrict {a : powSections L 1} {V W : X.Opens} (h : W ≤ V) {m : ℕ}
    {z : sectionRing L} {f : Γ(X, V)} (hf : IsRatio L a V m z f) :
    IsRatio L a W m z (X.presheaf.map (homOfLE h).op f) := by
  unfold IsRatio at *
  rw [← sectionRestrict_res L h m z, ← sectionRestrict_res L h m, hf]
  exact Scheme.Modules.map_smul _ _ _ _

private theorem IsRatio.mul {a : powSections L 1} {V : X.Opens} {m n k : ℕ} (hk : m + n = k)
    {s t : sectionRing L} (hs : s ∈ grading L m) (ht : t ∈ grading L n)
    {f g : Γ(X, V)} (hf : IsRatio L a V m s f) (hg : IsRatio L a V n t g) :
    IsRatio L a V k (s * t) (f * g) := by
  have hP : ∀ j : ℕ, DirectSum.of (powSections L) 1 a ^ j ∈ grading L j := by
    intro j
    rw [← of_sectionPw]
    exact Stacks.ExternalGrading.of_mem_summand _ _
  unfold IsRatio at *
  have h1 := sectionRestrict_mul_left L (V := V) hk hs ht (hP n) g hg
  have h2 := sectionRestrict_mul_left L (V := V) (m := n) (n := m) (k := k)
    (by omega) (hP n) hs (hP m) f hf
  rw [h1, mul_comm s, h2, ← pow_add, smul_smul, mul_comm g,
    show n + m = k by omega]

/-- Two sections of degree one with no common zero give the two identities of a pencil in the
section ring: an element killed by both is zero, and every relation `s0 * a + s1 * b = 0`
comes from one element `c` with `a = s1 * c` and `b = -(s0 * c)`. -/
@[blueprint "HodgeAtoms.sectionRing_pencil"]
theorem sectionRing_pencil (s0 s1 : powSections L 1)
    (hcover : nvOpen L s0 ⊔ nvOpen L s1 = ⊤) :
    (∀ m, ∀ c ∈ grading L m, DirectSum.of (powSections L) 1 s0 * c = 0 →
      DirectSum.of (powSections L) 1 s1 * c = 0 → c = 0) ∧
    (∀ m, ∀ a ∈ grading L (m + 1), ∀ b ∈ grading L (m + 1),
      DirectSum.of (powSections L) 1 s0 * a + DirectSum.of (powSections L) 1 s1 * b = 0 →
      ∃ c ∈ grading L m, a = DirectSum.of (powSections L) 1 s1 * c ∧
        b = -(DirectSum.of (powSections L) 1 s0 * c)) := by
  set P0 := DirectSum.of (powSections L) 1 s0 with hP0def
  set P1 := DirectSum.of (powSections L) 1 s1 with hP1def
  have hP0 : P0 ∈ grading L 1 := Stacks.ExternalGrading.of_mem_summand _ _
  have hP1 : P1 ∈ grading L 1 := Stacks.ExternalGrading.of_mem_summand _ _
  set V0 := nvOpen L s0 with hV0
  set V1 := nvOpen L s1 with hV1
  have self0 : ∀ V : X.Opens, IsRatio L s0 V 1 P0 1 := fun V => by
    have h := isRatio_pow_self L s0 V 1
    rwa [pow_one] at h
  have self1 : ∀ V : X.Opens, IsRatio L s1 V 1 P1 1 := fun V => by
    have h := isRatio_pow_self L s1 V 1
    rwa [pow_one] at h
  -- an element is determined by its restrictions to the two opens
  have ext : ∀ (k : ℕ) (z w : sectionRing L), z ∈ grading L k → w ∈ grading L k →
      sectionRestrict L V0 k z = sectionRestrict L V0 k w →
      sectionRestrict L V1 k z = sectionRestrict L V1 k w → z = w := by
    intro k z w hz hw h0 h1
    obtain ⟨zs, rfl⟩ := Stacks.ExternalGrading.mem_summand_iff.mp hz
    obtain ⟨ws, rfl⟩ := Stacks.ExternalGrading.mem_summand_iff.mp hw
    unfold sectionRestrict at h0 h1
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same] at h0 h1
    have hg : globalSection X (natTensorPow L k) zs = globalSection X _ ws := by
      let F : TopCat.Sheaf Ab X := ⟨(natTensorPow L k).presheaf, (natTensorPow L k).isSheaf⟩
      exact F.eq_of_locally_eq₂ (homOfLE (le_top : V0 ≤ ⊤)) (homOfLE (le_top : V1 ≤ ⊤))
        hcover.ge _ _ h0 h1
    exact congrArg _ ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).injective hg)
  refine ⟨?_, ?_⟩
  · intro m c hc h0 h1
    have vanish : ∀ (s : powSections L 1),
        DirectSum.of (powSections L) 1 s * c = 0 →
        sectionRestrict L (nvOpen L s) m c = 0 := by
      intro s hs
      obtain ⟨f, hf⟩ := exists_isRatio L s (le_refl (nvOpen L s)) m c
      have hself : IsRatio L s (nvOpen L s) 1 (DirectSum.of (powSections L) 1 s) 1 := by
        have h := isRatio_pow_self L s (nvOpen L s) 1
        rwa [pow_one] at h
      have h := IsRatio.mul L (k := 1 + m) rfl (Stacks.ExternalGrading.of_mem_summand 1 s) hc
        hself hf
      rw [hs, one_mul] at h
      have hf0 : f = 0 := IsRatio.unique L le_rfl h (isRatio_zero L s _ _)
      unfold IsRatio at hf
      rw [hf, hf0, zero_smul]
    refine ext m c 0 hc (zero_mem _) ?_ ?_
    · rw [sectionRestrict_zero]
      exact vanish s0 h0
    · rw [sectionRestrict_zero]
      exact vanish s1 h1
  · intro m a ha b hb hrel
    obtain ⟨α0, hα0⟩ := exists_isRatio L s0 (le_refl V0) (m + 1) a
    obtain ⟨β0, hβ0⟩ := exists_isRatio L s0 (le_refl V0) (m + 1) b
    obtain ⟨α1, hα1⟩ := exists_isRatio L s1 (le_refl V1) (m + 1) a
    obtain ⟨β1, hβ1⟩ := exists_isRatio L s1 (le_refl V1) (m + 1) b
    -- the two local candidates agree on the overlap
    have hW0 : V0 ⊓ V1 ≤ V0 := inf_le_left
    have hW1 : V0 ⊓ V1 ≤ V1 := inf_le_right
    obtain ⟨r, hr⟩ := exists_isRatio L s0 hW0 1 P1
    obtain ⟨r', hr'⟩ := exists_isRatio L s1 hW1 1 P0
    have hrr : r' * r = 1 := by
      have h : IsRatio L s0 (V0 ⊓ V1) 1 P0 (r' * r) := by
        unfold IsRatio at hr hr' ⊢
        rw [pow_one, ← hP0def] at hr ⊢
        rw [pow_one, ← hP1def] at hr'
        rw [mul_smul, ← hr, ← hr']
      exact IsRatio.unique L hW0 h (self0 _)
    have hpow : ∀ j : ℕ, IsRatio L s0 (V0 ⊓ V1) j (P1 ^ j) (r ^ j) := by
      intro j
      induction j with
      | zero =>
        rw [pow_zero, pow_zero]
        have h := isRatio_pow_self L s0 (V0 ⊓ V1) 0
        rwa [pow_zero] at h
      | succ j ih =>
        rw [pow_succ, pow_succ]
        exact IsRatio.mul L rfl (SetLike.pow_mem_graded j hP1 |> fun h => by simpa using h) hP1
          ih hr
    have change : ∀ (j : ℕ) (z : sectionRing L) (e : Γ(X, V0 ⊓ V1)),
        IsRatio L s1 (V0 ⊓ V1) j z e → IsRatio L s0 (V0 ⊓ V1) j z (e * r ^ j) := by
      intro j z e he
      have h := hpow j
      unfold IsRatio at he h ⊢
      rw [mul_smul, he, ← hP1def, h, ← hP0def]
    have hα : X.presheaf.map (homOfLE hW0).op α0
        = X.presheaf.map (homOfLE hW1).op α1 * r ^ (m + 1) :=
      IsRatio.unique L hW0 (IsRatio.restrict L hW0 hα0)
        (change _ _ _ (IsRatio.restrict L hW1 hα1))
    have hsum : X.presheaf.map (homOfLE hW0).op α0
        + r * X.presheaf.map (homOfLE hW0).op β0 = 0 := by
      have h1 := IsRatio.mul L (k := 1 + (m + 1)) rfl hP0 ha (self0 _)
        (IsRatio.restrict L hW0 hα0)
      have h2 := IsRatio.mul L (k := 1 + (m + 1)) rfl hP1 hb hr (IsRatio.restrict L hW0 hβ0)
      have h := IsRatio.add L h1 h2
      rw [hrel, one_mul] at h
      exact IsRatio.unique L hW0 h (isRatio_zero L _ _ _)
    have hcompat : X.presheaf.map (homOfLE hW1).op α1 * r ^ m
        = -X.presheaf.map (homOfLE hW0).op β0 := by
      have h : r * (X.presheaf.map (homOfLE hW1).op α1 * r ^ m
          + X.presheaf.map (homOfLE hW0).op β0) = 0 := by
        rw [← hsum, hα]
        ring
      have h' := congrArg (r' * ·) h
      simp only [mul_zero, ← mul_assoc, hrr, one_mul] at h'
      exact eq_neg_of_add_eq_zero_left h'
    let c0 : Γ(natTensorPow L m, V0) := (-β0) • sectionRestrict L V0 m (P0 ^ m)
    let c1 : Γ(natTensorPow L m, V1) := α1 • sectionRestrict L V1 m (P1 ^ m)
    obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Γ(natTensorPow L m, ⊤),
        resTop V0 σ = c0 ∧ resTop V1 σ = c1 := by
      have hagree : (natTensorPow L m).presheaf.map (homOfLE hW0).op c0
          = (natTensorPow L m).presheaf.map (homOfLE hW1).op c1 := by
        have e0 : (natTensorPow L m).presheaf.map (homOfLE hW0).op c0
            = X.presheaf.map (homOfLE hW0).op (-β0)
              • sectionRestrict L (V0 ⊓ V1) m (P0 ^ m) := by
          rw [← sectionRestrict_res L hW0]
          exact Scheme.Modules.map_smul _ _ _ _
        have e1 : (natTensorPow L m).presheaf.map (homOfLE hW1).op c1
            = X.presheaf.map (homOfLE hW1).op α1
              • sectionRestrict L (V0 ⊓ V1) m (P1 ^ m) := by
          rw [← sectionRestrict_res L hW1]
          exact Scheme.Modules.map_smul _ _ _ _
        have h := hpow m
        unfold IsRatio at h
        rw [e0, e1, h, ← hP0def, smul_smul, hcompat, map_neg]
      obtain ⟨σ, ⟨h1, h2⟩, -⟩ := TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup
        (natTensorPow L m).isSheaf c0 c1 hagree
      refine ⟨(natTensorPow L m).presheaf.map (eqToHom hcover.symm).op σ, ?_, ?_⟩
      · unfold resTop
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact h1
      · unfold resTop
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact h2
    set c := DirectSum.of (powSections L) m (secOf L σ) with hcdef
    have hc : c ∈ grading L m := Stacks.ExternalGrading.of_mem_summand _ _
    have hcres : ∀ V : X.Opens, sectionRestrict L V m c = resTop V σ := by
      intro V
      unfold sectionRestrict
      rw [hcdef, DirectSum.of_eq_same, globalSection_secOf]
    have hc0 : IsRatio L s0 V0 m c (-β0) := by
      unfold IsRatio
      rw [hcres, hσ0]
    have hc1 : IsRatio L s1 V1 m c α1 := by
      unfold IsRatio
      rw [hcres, hσ1]
    obtain ⟨ρ, hρ⟩ := exists_isRatio L s0 (le_refl V0) 1 P1
    obtain ⟨ρ', hρ'⟩ := exists_isRatio L s1 (le_refl V1) 1 P0
    -- the relations read on each of the two opens
    have hα0eq : α0 = ρ * -β0 := by
      have h1 := IsRatio.mul L (k := 1 + (m + 1)) rfl hP0 ha (self0 _) hα0
      have h2 := IsRatio.mul L (k := 1 + (m + 1)) rfl hP1 hb hρ hβ0
      have h := IsRatio.add L h1 h2
      rw [hrel, one_mul] at h
      have h0 := IsRatio.unique L le_rfl h (isRatio_zero L _ _ _)
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left h0
    have hβ1eq : β1 = -(ρ' * α1) := by
      have h1 := IsRatio.mul L (k := 1 + (m + 1)) rfl hP0 ha hρ' hα1
      have h2 := IsRatio.mul L (k := 1 + (m + 1)) rfl hP1 hb (self1 _) hβ1
      have h := IsRatio.add L h1 h2
      rw [hrel, one_mul] at h
      have h0 := IsRatio.unique L le_rfl h (isRatio_zero L _ _ _)
      exact eq_neg_of_add_eq_zero_right h0
    have hmem : ∀ x : sectionRing L, x ∈ grading L 1 → x * c ∈ grading L (m + 1) := by
      intro x hx
      have h := SetLike.mul_mem_graded hx hc
      rwa [add_comm] at h
    refine ⟨c, hc, ?_, ?_⟩
    · refine ext (m + 1) a (P1 * c) ha (hmem _ hP1) ?_ ?_
      · have h := IsRatio.mul L (k := m + 1) (add_comm 1 m) hP1 hc hρ hc0
        rw [← hα0eq] at h
        exact hα0.trans h.symm
      · have h := IsRatio.mul L (k := m + 1) (add_comm 1 m) hP1 hc (self1 _) hc1
        rw [one_mul] at h
        exact hα1.trans h.symm
    · refine ext (m + 1) b (-(P0 * c)) hb (neg_mem (hmem _ hP0)) ?_ ?_
      · have h := IsRatio.neg L (IsRatio.mul L (k := m + 1) (add_comm 1 m) hP0 hc (self0 _) hc0)
        rw [one_mul, neg_neg] at h
        exact hβ0.trans h.symm
      · have h := IsRatio.neg L (IsRatio.mul L (k := m + 1) (add_comm 1 m) hP0 hc hρ' hc1)
        rw [← hβ1eq] at h
        exact hβ1.trans h.symm

end HodgeAtoms
