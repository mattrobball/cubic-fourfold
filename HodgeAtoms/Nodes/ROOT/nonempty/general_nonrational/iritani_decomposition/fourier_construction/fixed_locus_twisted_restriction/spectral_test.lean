module
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Data.Fintype.BigOperators

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
/-- On a stable kernel, a complete finite family acts diagonally after the projections. -/
theorem bigJFixed_spectral_test {A : Type*} [Category* A] [Abelian A]
    {J B : Type*} [Fintype J] [Zero B] {K U Q : A} (i : K ⟶ U) [Mono i]
    (q : U ⟶ Q) (w : i ≫ q = 0) (hex : (ShortComplex.mk i q w).Exact)
    (V : J → A) (r : ∀ j, K ⟶ V j)
    (a : J → B) (P : B → (U ⟶ U))
    (s : B → (𝟭 A ⟶ 𝟭 A)) (hd : ∀ b c, b ≠ c → ∀ X, IsIso ((s b).app X - (s c).app X))
    (L : U ⟶ U) (T : K ⟶ K) (hi : i ≫ L = T ≫ i)
    (hr : ∀ j, T ≫ r j = r j ≫ (s (a j)).app (V j))
    (he : ∀ b, P b ≫ L = P b ≫ (s b).app U)
    (hq : ∀ b, b ≠ 0 → P b ≫ q = 0)
    (S : Finset B) (h0 : 0 ∈ S) (ha : ∀ j, a j ∈ S) (hs : ∑ b ∈ S, P b = 𝟙 U) :
    ∀ b, ∃ t : K ⟶ K, i ≫ P b = t ≫ i ∧
      (∀ j, b = a j → t ≫ r j = r j) ∧ (∀ j, b ≠ a j → t ≫ r j = 0) := by
  classical
  haveI : Mono (ShortComplex.mk i q w).f := inferInstanceAs (Mono i)
  have hIPq : ∀ b, i ≫ P b ≫ q = 0 := by
    intro b
    by_cases hb : b = 0
    · subst hb
      have hsum : (∑ c ∈ S, i ≫ P c ≫ q) = i ≫ q := by
        rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hs, Category.id_comp]
      have hsing : (∑ c ∈ S, i ≫ P c ≫ q) = i ≫ P 0 ≫ q :=
        Finset.sum_eq_single_of_mem 0 h0 (fun c _ hc => by
          rw [hq c hc, Limits.comp_zero])
      rw [hsing] at hsum
      rw [hsum, w]
    · rw [hq b hb, Limits.comp_zero]
  have hk : ∀ b, (i ≫ P b) ≫ q = 0 := fun b => by
    rw [Category.assoc]; exact hIPq b
  have hexists : ∀ b, ∃ t : K ⟶ K, t ≫ i = i ≫ P b :=
    fun b => ⟨hex.lift (i ≫ P b) (hk b), hex.lift_f (i ≫ P b) (hk b)⟩
  choose t ht using hexists
  have hsumt : (∑ b ∈ S, t b) = 𝟙 K := by
    apply (CategoryTheory.cancel_mono i).mp
    calc (∑ b ∈ S, t b) ≫ i = ∑ b ∈ S, t b ≫ i := Preadditive.sum_comp S t i
      _ = ∑ b ∈ S, i ≫ P b := Finset.sum_congr rfl (fun b _ => ht b)
      _ = i ≫ (∑ b ∈ S, P b) := (Preadditive.comp_sum S i P).symm
      _ = i ≫ 𝟙 U := by rw [hs]
      _ = 𝟙 K ≫ i := by rw [Category.comp_id, Category.id_comp]
  have htT : ∀ b, t b ≫ T = t b ≫ (s b).app K := by
    intro b
    apply (CategoryTheory.cancel_mono i).mp
    calc (t b ≫ T) ≫ i = t b ≫ (T ≫ i) := Category.assoc _ _ _
      _ = t b ≫ (i ≫ L) := by rw [← hi]
      _ = (t b ≫ i) ≫ L := (Category.assoc _ _ _).symm
      _ = (i ≫ P b) ≫ L := by rw [ht b]
      _ = i ≫ (P b ≫ L) := Category.assoc _ _ _
      _ = i ≫ (P b ≫ (s b).app U) := by rw [he b]
      _ = (i ≫ P b) ≫ (s b).app U := (Category.assoc _ _ _).symm
      _ = (t b ≫ i) ≫ (s b).app U := by rw [ht b]
      _ = t b ≫ (i ≫ (s b).app U) := Category.assoc _ _ _
      _ = t b ≫ ((s b).app K ≫ i) :=
          congrArg (fun x => t b ≫ x) ((s b).naturality i)
      _ = (t b ≫ (s b).app K) ≫ i := (Category.assoc _ _ _).symm
  have hoff : ∀ b j, b ≠ a j → t b ≫ r j = 0 := by
    intro b j hb
    haveI : IsIso ((s b).app (V j) - (s (a j)).app (V j)) := hd b (a j) hb (V j)
    haveI : Mono ((s b).app (V j) - (s (a j)).app (V j)) :=
      IsIso.mono_of_iso _
    apply (CategoryTheory.cancel_mono ((s b).app (V j) - (s (a j)).app (V j))).mp
    rw [Preadditive.comp_sub, Limits.zero_comp, sub_eq_zero]
    calc (t b ≫ r j) ≫ (s b).app (V j) = t b ≫ (r j ≫ (s b).app (V j)) :=
          Category.assoc _ _ _
      _ = t b ≫ ((s b).app K ≫ r j) :=
          congrArg (fun x => t b ≫ x) ((s b).naturality (r j))
      _ = (t b ≫ (s b).app K) ≫ r j := (Category.assoc _ _ _).symm
      _ = (t b ≫ T) ≫ r j := by rw [htT b]
      _ = t b ≫ (T ≫ r j) := Category.assoc _ _ _
      _ = t b ≫ (r j ≫ (s (a j)).app (V j)) := by rw [hr j]
      _ = (t b ≫ r j) ≫ (s (a j)).app (V j) := (Category.assoc _ _ _).symm
  intro b
  refine ⟨t b, (ht b).symm, ?_, fun j hb => hoff b j hb⟩
  intro j hb_eq
  subst hb_eq
  have hsum_r : (∑ c ∈ S, t c) ≫ r j = r j := by rw [hsumt, Category.id_comp]
  rw [Preadditive.sum_comp,
    Finset.sum_eq_single_of_mem (a j) (ha j) (fun c _ hc => hoff c j hc)] at hsum_r
  exact hsum_r

end HodgeAtoms
