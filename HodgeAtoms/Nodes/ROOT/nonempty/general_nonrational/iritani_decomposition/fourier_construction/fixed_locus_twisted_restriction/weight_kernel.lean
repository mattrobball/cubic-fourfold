module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Fintype.BigOperators

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

/-- The weight projectors on the middle term of an exact sequence are
the given retracts at the labelled weights and zero elsewhere. -/
theorem bigJFixed_weight_kernel {A : Type*} [Category* A] [Abelian A]
    {J B : Type*} [Fintype J] [Zero B] {K U Q : A} (i : K ⟶ U) [Mono i]
    (q : U ⟶ Q) (w : i ≫ q = 0) (hex : (ShortComplex.mk i q w).Exact)
    (V : J → A) (m : ∀ j, V j ⟶ K) (r : ∀ j, K ⟶ V j)
    (hs : ∀ j, m j ≫ r j = 𝟙 _) (ht : ∑ j, r j ≫ m j = 𝟙 K)
    (a : J → B) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (P : B → (U ⟶ U)) (hid : ∀ b, P b ≫ P b = P b)
    (hq : ∀ b, b ≠ 0 → P b ≫ q = 0)
    (hm : ∀ j, m j ≫ i ≫ P (a j) = m j ≫ i)
    (hz : ∀ j b, b ≠ a j → m j ≫ i ≫ P b = 0) :
    (∀ j, Nonempty (image (P (a j)) ≅ V j)) ∧
      ∀ b, b ≠ 0 → b ∉ Set.range a → IsZero (image (P b)) := by
  haveI : Mono (ShortComplex.mk i q w).f := inferInstanceAs (Mono i)
  set L : ∀ (b : B), b ≠ 0 → (U ⟶ K) := fun b hb => hex.lift (P b) (hq b hb) with hLdef
  have hLf : ∀ (b : B) (hb : b ≠ 0), L b hb ≫ i = P b :=
    fun b hb => hex.lift_f (P b) (hq b hb)
  have key_j : ∀ j : J, m j ≫ i ≫ L (a j) (hn j) = m j := by
    intro j
    rw [← cancel_mono i]
    simp only [Category.assoc, hLf]
    exact hm j
  have key_zero : ∀ (b : B) (hb : b ≠ 0) (k : J), b ≠ a k →
      m k ≫ i ≫ L b hb = 0 := by
    intro b hb k hbk
    rw [← cancel_mono i]
    simp only [Category.assoc, hLf]
    simp [hz k b hbk]
  have hmid_eq : ∀ j : J, i ≫ L (a j) (hn j) = r j ≫ m j := by
    intro j
    calc i ≫ L (a j) (hn j)
        = (∑ k, r k ≫ m k) ≫ (i ≫ L (a j) (hn j)) := by
          rw [ht, CategoryTheory.Category.id_comp]
      _ = ∑ k, r k ≫ (m k ≫ i ≫ L (a j) (hn j)) := by
          simp only [Preadditive.sum_comp, Category.assoc]
      _ = r j ≫ (m j ≫ i ≫ L (a j) (hn j)) := by
          apply Fintype.sum_eq_single j
          intro k hk
          have hbk : a j ≠ a k := fun h => hk (ha h).symm
          simp [key_zero _ _ k hbk]
      _ = r j ≫ m j := by rw [key_j j]
  have hfactor : ∀ j : J, P (a j) = (L (a j) (hn j) ≫ r j) ≫ (m j ≫ i) := by
    intro j
    calc P (a j)
        = (L (a j) (hn j) ≫ i) ≫ (L (a j) (hn j) ≫ i) := by
          simp only [hLf, hid]
      _ = L (a j) (hn j) ≫ (i ≫ L (a j) (hn j)) ≫ i := by
          simp only [Category.assoc]
      _ = L (a j) (hn j) ≫ (r j ≫ m j) ≫ i := by
          rw [hmid_eq j]
      _ = (L (a j) (hn j) ≫ r j) ≫ (m j ≫ i) := by
          simp only [Category.assoc]
  have hzero : ∀ (b : B) (hb : b ≠ 0), b ∉ Set.range a → P b = 0 := by
    intro b hb hbnot
    have hmid0 : i ≫ L b hb = 0 := by
      calc i ≫ L b hb
          = (∑ k, r k ≫ m k) ≫ (i ≫ L b hb) := by
            rw [ht, CategoryTheory.Category.id_comp]
        _ = ∑ k, r k ≫ (m k ≫ i ≫ L b hb) := by
            simp only [Preadditive.sum_comp, Category.assoc]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            simp [key_zero b hb k (fun h => hbnot ⟨k, h.symm⟩)]
    calc P b
        = (L b hb ≫ i) ≫ (L b hb ≫ i) := by
          simp only [hLf, hid]
      _ = L b hb ≫ (i ≫ L b hb) ≫ i := by
          simp only [Category.assoc]
      _ = 0 := by
          rw [hmid0]
          simp
  refine ⟨fun j => ?_, fun b hb hbnot => ?_⟩
  · have hts : (m j ≫ i) ≫ (L (a j) (hn j) ≫ r j) = 𝟙 (V j) := by
      calc (m j ≫ i) ≫ (L (a j) (hn j) ≫ r j)
          = (m j ≫ i ≫ L (a j) (hn j)) ≫ r j := by
            simp only [Category.assoc]
        _ = m j ≫ r j := by rw [key_j j]
        _ = 𝟙 (V j) := hs j
    haveI : Epi (L (a j) (hn j) ≫ r j) := epi_of_epi_fac hts
    haveI : Mono (m j ≫ i) := mono_of_mono_fac hts
    haveI : StrongEpi (L (a j) (hn j) ≫ r j) := strongEpi_of_epi _
    exact ⟨(image.isoStrongEpiMono _ _ (hfactor j).symm).symm⟩
  · rw [hzero b hb hbnot]
    exact IsZero.of_iso (isZero_zero A) imageZero

end HodgeAtoms
