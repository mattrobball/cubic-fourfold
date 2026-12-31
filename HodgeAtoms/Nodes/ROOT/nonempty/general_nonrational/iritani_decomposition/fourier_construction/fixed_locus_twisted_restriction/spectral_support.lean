module
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Data.Fintype.BigOperators

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
/-- Nonzero projector images lie in the kernel and vanish outside its scalar spectrum. -/
theorem bigJFixed_spectral_support {A : Type*} [Category* A] [Abelian A]
    {J B : Type*} [Fintype J] [Zero B] {K U Q : A} (i : K ⟶ U) [Mono i]
    (q : U ⟶ Q) (w : i ≫ q = 0) (hex : (ShortComplex.mk i q w).Exact)
    (V : J → A) (r : ∀ j, K ⟶ V j)
    (m : ∀ j, V j ⟶ K) (ht : ∑ j, r j ≫ m j = 𝟙 K)
    (a : J → B) (P : B → (U ⟶ U))
    (s : B → (𝟭 A ⟶ 𝟭 A)) (hd : ∀ b c, b ≠ c → ∀ X, IsIso ((s b).app X - (s c).app X))
    (L : U ⟶ U) (T : K ⟶ K) (hi : i ≫ L = T ≫ i)
    (hr : ∀ j, T ≫ r j = r j ≫ (s (a j)).app (V j))
    (he : ∀ b, P b ≫ L = P b ≫ (s b).app U)
    (hl : L ≫ q = q ≫ (s 0).app Q) :
    (∀ b, b ≠ 0 → P b ≫ q = 0) ∧ (∀ b, b ≠ 0 → b ∉ Set.range a → P b = 0) := by
  have nat : ∀ (t : B) {X Y : A} (φ : X ⟶ Y), (s t).app X ≫ φ = φ ≫ (s t).app Y := by
    intro t X Y φ
    simpa using ((s t).naturality φ).symm
  have hvanish : ∀ b, b ≠ 0 → P b ≫ q = 0 := by
    intro b hb
    haveI : IsIso ((s b).app Q - (s 0).app Q) := hd b 0 hb Q
    have key : (P b ≫ q) ≫ (s b).app Q = (P b ≫ q) ≫ (s 0).app Q := by
      calc (P b ≫ q) ≫ (s b).app Q
          = P b ≫ (q ≫ (s b).app Q) := by rw [Category.assoc]
        _ = P b ≫ ((s b).app U ≫ q) := by rw [← nat b q]
        _ = (P b ≫ (s b).app U) ≫ q := by rw [Category.assoc]
        _ = (P b ≫ L) ≫ q := by rw [he b]
        _ = P b ≫ (L ≫ q) := by rw [Category.assoc]
        _ = P b ≫ (q ≫ (s 0).app Q) := by rw [hl]
        _ = (P b ≫ q) ≫ (s 0).app Q := by rw [Category.assoc]
    have hdiff : (P b ≫ q) ≫ ((s b).app Q - (s 0).app Q) = 0 := by
      rw [Preadditive.comp_sub, key, sub_self]
    have h0 : (P b ≫ q) ≫ ((s b).app Q - (s 0).app Q)
        = (0 : U ⟶ Q) ≫ ((s b).app Q - (s 0).app Q) := by
      rw [hdiff]
      simp
    exact (cancel_mono ((s b).app Q - (s 0).app Q)).mp h0
  refine ⟨hvanish, ?_⟩
  intro b hb hbnot
  have hPb : P b ≫ q = 0 := hvanish b hb
  haveI : Mono (ShortComplex.mk i q w).f := inferInstanceAs (Mono i)
  obtain ⟨f, hf⟩ := hex.lift' (P b) hPb
  have hf' : f ≫ i = P b := hf
  have hTf : f ≫ T = f ≫ (s b).app K := by
    apply (cancel_mono i).mp
    calc (f ≫ T) ≫ i
        = f ≫ (T ≫ i) := by rw [Category.assoc]
      _ = f ≫ (i ≫ L) := by rw [← hi]
      _ = (f ≫ i) ≫ L := by rw [Category.assoc]
      _ = P b ≫ L := by rw [hf']
      _ = P b ≫ (s b).app U := he b
      _ = (f ≫ i) ≫ (s b).app U := by rw [hf']
      _ = f ≫ (i ≫ (s b).app U) := by rw [Category.assoc]
      _ = f ≫ ((s b).app K ≫ i) := by rw [nat b i]
      _ = (f ≫ (s b).app K) ≫ i := by rw [Category.assoc]
  have hfr : ∀ j, f ≫ r j = 0 := by
    intro j
    have hbaj : b ≠ a j := by
      intro h
      exact hbnot ⟨j, h.symm⟩
    haveI : IsIso ((s b).app (V j) - (s (a j)).app (V j)) := hd b (a j) hbaj (V j)
    have key : (f ≫ r j) ≫ (s b).app (V j) = (f ≫ r j) ≫ (s (a j)).app (V j) := by
      calc (f ≫ r j) ≫ (s b).app (V j)
          = f ≫ (r j ≫ (s b).app (V j)) := by rw [Category.assoc]
        _ = f ≫ ((s b).app K ≫ r j) := by rw [nat b (r j)]
        _ = (f ≫ (s b).app K) ≫ r j := by rw [Category.assoc]
        _ = (f ≫ T) ≫ r j := by rw [hTf]
        _ = f ≫ (T ≫ r j) := by rw [Category.assoc]
        _ = f ≫ (r j ≫ (s (a j)).app (V j)) := by rw [hr j]
        _ = (f ≫ r j) ≫ (s (a j)).app (V j) := by rw [Category.assoc]
    have hdiff : (f ≫ r j) ≫ ((s b).app (V j) - (s (a j)).app (V j)) = 0 := by
      rw [Preadditive.comp_sub, key, sub_self]
    have h0 : (f ≫ r j) ≫ ((s b).app (V j) - (s (a j)).app (V j))
        = (0 : U ⟶ V j) ≫ ((s b).app (V j) - (s (a j)).app (V j)) := by
      rw [hdiff]
      simp
    exact (cancel_mono ((s b).app (V j) - (s (a j)).app (V j))).mp h0
  have hf0 : f = 0 := by
    calc f = f ≫ 𝟙 K := by rw [Category.comp_id]
      _ = f ≫ ∑ j, r j ≫ m j := by rw [ht]
      _ = ∑ j, f ≫ (r j ≫ m j) := by rw [Preadditive.comp_sum]
      _ = ∑ j, (f ≫ r j) ≫ m j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Category.assoc]
      _ = ∑ j, (0 : U ⟶ V j) ≫ m j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hfr j]
      _ = 0 := by simp
  calc P b = f ≫ i := hf'.symm
    _ = 0 := by rw [hf0]; simp

end HodgeAtoms
