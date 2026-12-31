module

public import Mathlib.Algebra.Homology.Refinements
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
import StacksCore.CategoryTheory.Abelian.CommSq

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Abelian C]

/-- The last square of a comparison with the obstruction theory homology
bounds is cocartesian if the target has no incoming boundaries in degree −1. -/
theorem regularSpecialization_complexPushout {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (hK : K.d 0 1 = 0) (hL : L.d 0 1 = 0) (hl : L.d (-2) (-1) = 0)
    (h₀ : IsIso (homologyMap φ 0)) (h₁ : Epi (homologyMap φ (-1))) :
    IsPushout (K.d (-1) 0) (φ.f (-1)) (φ.f 0) (L.d (-1) 0) := by
  have hp : (ComplexShape.up ℤ).prev 0 = -1 := ComplexShape.prev_eq' _ (by decide)
  have hn : (ComplexShape.up ℤ).next 0 = 1 := ComplexShape.next_eq' _ (by decide)
  have hp' : (ComplexShape.up ℤ).prev (-1) = -2 := ComplexShape.prev_eq' _ (by decide)
  have hn' : (ComplexShape.up ℤ).next (-1) = 0 := ComplexShape.next_eq' _ (by decide)
  apply (Stacks.CategoryTheory.CommSq.isPushout_iff_exact_and_epi_g ⟨(φ.comm (-1) 0).symm⟩).mpr
  constructor
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    change T ⟶ K.X 0 ⊞ L.X (-1) at x
    change x ≫ biprod.desc (φ.f 0) (L.d (-1) 0) = 0 at hx
    rw [biprod.desc_eq, Preadditive.comp_add] at hx
    have he := eq_neg_of_add_eq_zero_left hx
    obtain ⟨T', p, _, a, ha⟩ := (mono_homologyMap_iff_up_to_refinements φ _ _ _ hp hn).mp
      (IsIso.mono_of_iso _) (x ≫ biprod.fst) (by simp [hK]) (-(x ≫ biprod.snd))
      (by simpa using he)
    let z := p ≫ x ≫ biprod.snd + a ≫ φ.f (-1)
    have hz : z ≫ L.d (-1) 0 = 0 := by
      dsimp [z]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, φ.comm,
        ← Category.assoc a, ← ha]
      simp [he]
    obtain ⟨T'', q, _, b, hb, c, hc⟩ :=
      (epi_homologyMap_iff_up_to_refinements φ _ _ _ hp' hn').mp h₁ z hz
    simp only [hl, comp_zero, add_zero, z, Preadditive.comp_add] at hc
    refine ⟨T'', q ≫ p, inferInstance, q ≫ a - b, ?_⟩
    change (q ≫ p) ≫ x = (q ≫ a - b) ≫ biprod.lift (K.d (-1) 0) (-(φ.f (-1)))
    apply biprod.hom_ext
    · simp [ha, hb]
    · simp [← hc]
  · rw [epi_iff_surjective_up_to_refinements]
    intro T y
    obtain ⟨T', p, _, b, _, i, hi⟩ := (epi_homologyMap_iff_up_to_refinements φ _ _ _ hp hn).mp
      (IsIso.epi_of_iso _) y (by simp [hL])
    exact ⟨T', p, inferInstance, biprod.lift b i, by simpa only [CommSq.shortComplex_g,
      biprod.lift_desc] using hi⟩

/-- In particular the prescribed strict frame gives a pushout before taking sections. -/
theorem regularSpecialization_pushout {A B M N : C}
    {δ : A ⟶ B} {d : M ⟶ N} {u : A ⟶ M} {v : B ⟶ N} (w : u ≫ d = δ ≫ v)
    (h₀ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) 0))
    (h₁ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) (-1))) : IsPushout δ u v d := by
  let r : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  have sq := regularSpecialization_complexPushout (doubleMap r (by decide) u v w)
    (double_d_eq_zero₀ _ _ _ _ (by decide)) (double_d_eq_zero₀ _ _ _ _ (by decide))
    (double_d_eq_zero₀ _ _ _ _ (by decide)) h₀ h₁
  exact sq.of_iso (doubleXIso₀ δ r) (doubleXIso₁ δ r (by decide))
    (doubleXIso₀ d r) (doubleXIso₁ d r (by decide))
    (by simp [double_d δ r (by decide)]) (by simp) (by simp) (by simp [double_d d r (by decide)])

end HodgeAtoms.Stack
