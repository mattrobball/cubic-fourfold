module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.alternating_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.biprod_triangle

public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

namespace HodgeAtoms

set_option autoImplicit false

/-- Let `P ⟶ K ⟶ Q ⟶ P[1]` be a distinguished triangle of complexes of modules and let `Y` be the sum
of `X` and `K`. If `X` and `Y` are complexes of free modules of ranks `t₁, t₀` and `r₁, r₀` in degrees
`-1, 0`, `P` is free of rank `c₀` in degree `0`, and `Q` is the shift of a free module of rank `c₁`,
then `r₀ - r₁ = (t₀ - t₁) + (c₀ - c₁)`. -/
theorem rank_sub_eq_of_biprod_distTriang {R : Type 1} [CommRing R] [Nontrivial R]
    [HasDerivedCategory.{1} (ModuleCat.{1} R)]
    (T : Triangle (DerivedCategory (ModuleCat.{1} R))) (hT : T ∈ distTriang _)
    {X Y : DerivedCategory (ModuleCat.{1} R)} (σ : X ⊞ T.obj₂ ≅ Y)
    (F G A B : CochainComplex (ModuleCat.{1} R) ℤ) (t₁ t₀ r₁ r₀ c₀ c₁ : ℕ)
    (f₁ : Nonempty (F.X (-1) ≅ ModuleCat.of R (ULift.{1} (Fin t₁) → R)))
    (f₀ : Nonempty (F.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin t₀) → R)))
    (fz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (F.X i))
    (g₁ : Nonempty (G.X (-1) ≅ ModuleCat.of R (ULift.{1} (Fin r₁) → R)))
    (g₀ : Nonempty (G.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin r₀) → R)))
    (gz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (G.X i))
    (a₀ : Nonempty (A.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin c₀) → R)))
    (az : ∀ i, i ≠ 0 → IsZero (A.X i))
    (b₀ : Nonempty (B.X 0 ≅ ModuleCat.of R (ULift.{1} (Fin c₁) → R)))
    (bz : ∀ i, i ≠ 0 → IsZero (B.X i))
    (eX : Nonempty (X ≅ DerivedCategory.Q.obj F)) (eY : Nonempty (Y ≅ DerivedCategory.Q.obj G))
    (eP : Nonempty (T.obj₁ ≅ DerivedCategory.Q.obj A))
    (eQ : Nonempty (T.obj₃ ≅ (DerivedCategory.Q.obj B)⟦(1 : ℤ)⟧)) :
    (r₀ : ℤ) - r₁ = ((t₀ : ℤ) - t₁) + ((c₀ : ℤ) - c₁) := by
  have hfree : ∀ (N : ModuleCat.{1} R) (r : ℕ),
      Nonempty (N ≅ ModuleCat.of R (ULift.{1} (Fin r) → R)) →
        (Module.Free R N ∧ Module.Finite R N) ∧ Module.finrank R N = r := by
    rintro N r ⟨e⟩
    have l := e.toLinearEquiv
    exact ⟨⟨Module.Free.of_equiv l.symm, Module.Finite.equiv l.symm⟩, by
      rw [l.finrank_eq]; simp⟩
  have hfz : ∀ (N : ModuleCat.{1} R), IsZero N →
      (Module.Free R N ∧ Module.Finite R N) ∧ Module.finrank R N = 0 := by
    intro N hN
    have := ModuleCat.subsingleton_of_isZero hN
    exact ⟨⟨inferInstance, inferInstance⟩, Module.finrank_zero_of_subsingleton⟩
  have hbi : ∀ (N M L : ModuleCat.{1} R) (n m : ℕ), Nonempty (L ≅ N ⊞ M) →
      (Module.Free R N ∧ Module.Finite R N) ∧ Module.finrank R N = n →
      (Module.Free R M ∧ Module.Finite R M) ∧ Module.finrank R M = m →
      (Module.Free R L ∧ Module.Finite R L) ∧ Module.finrank R L = n + m := by
    rintro N M L n m ⟨e⟩ ⟨⟨h₁, h₂⟩, h₃⟩ ⟨⟨h₄, h₅⟩, h₆⟩
    have l := (e ≪≫ ModuleCat.biprodIsoProd N M).toLinearEquiv
    have l' : L ≃ₗ[R] N × M := l
    exact ⟨⟨Module.Free.of_equiv l'.symm, Module.Finite.equiv l'.symm⟩, by
      rw [l'.finrank_eq, Module.finrank_prod, h₃, h₆]⟩
  have hF : ∀ i, ((Module.Free R (F.X i) ∧ Module.Finite R (F.X i)) ∧
      Module.finrank R (F.X i) = if i = -1 then t₁ else if i = 0 then t₀ else 0) := by
    intro i
    by_cases h : i = -1
    · subst h; simpa using hfree _ _ f₁
    by_cases h' : i = 0
    · subst h'; simpa using hfree _ _ f₀
    simpa [h, h'] using hfz _ (fz i h h')
  have hG : ∀ i, ((Module.Free R (G.X i) ∧ Module.Finite R (G.X i)) ∧
      Module.finrank R (G.X i) = if i = -1 then r₁ else if i = 0 then r₀ else 0) := by
    intro i
    by_cases h : i = -1
    · subst h; simpa using hfree _ _ g₁
    by_cases h' : i = 0
    · subst h'; simpa using hfree _ _ g₀
    simpa [h, h'] using hfz _ (gz i h h')
  have hA : ∀ i, ((Module.Free R (A.X i) ∧ Module.Finite R (A.X i)) ∧
      Module.finrank R (A.X i) = if i = 0 then c₀ else 0) := by
    intro i
    by_cases h' : i = 0
    · subst h'; simpa using hfree _ _ a₀
    simpa [h'] using hfz _ (az i h')
  have hB : ∀ i, ((Module.Free R (B.X i) ∧ Module.Finite R (B.X i)) ∧
      Module.finrank R (B.X i) = if i = 0 then c₁ else 0) := by
    intro i
    by_cases h' : i = 0
    · subst h'; simpa using hfree _ _ b₀
    simpa [h'] using hfz _ (bz i h')
  let B' := B⟦(1 : ℤ)⟧
  let H := F ⊞ B'
  have hX : ∀ i, Nonempty (H.X i ≅ F.X i ⊞ B.X (i + 1)) := fun i =>
    ⟨(HomologicalComplex.eval (ModuleCat.{1} R) (ComplexShape.up ℤ) i).mapBiprod F B'⟩
  have hH := fun i => hbi _ _ _ _ _ (hX i) (hF i) (hB (i + 1))
  obtain ⟨eX⟩ := eX
  obtain ⟨eY⟩ := eY
  obtain ⟨eP⟩ := eP
  obtain ⟨eQ⟩ := eQ
  obtain ⟨δ, hδ⟩ := exists_distinguished_of_biprod_iso (u := T.mor₁) (v := T.mor₂) (d := T.mor₃) hT σ
    (Iso.refl (X ⊞ T.obj₃))
  have hbp : PreservesBinaryBiproduct F B' (DerivedCategory.Q (C := ModuleCat.{1} R)) :=
    preservesBinaryBiproduct_of_preservesBiproduct _ _ _
  have eH : X ⊞ T.obj₃ ≅ DerivedCategory.Q.obj H :=
    biprod.mapIso eX (eQ ≪≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).symm.app B) ≪≫
      (DerivedCategory.Q.mapBiprod F B').symm
  have key := alternatingRank_eq_of_distTriang _ hδ A G H (fun i => (hA i).1) (fun i => (hG i).1)
    (fun i => (hH i).1) {-1, 0} ?_ ?_ ?_ eP eY eH
  · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      (hA _).2, (hA _).2, (hG _).2, (hG _).2, (hH _).2, (hH _).2] at key
    simp at key
    omega
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact az i hi.2
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact gz i hi.1 hi.2
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    obtain ⟨e⟩ := hX i
    exact ((biprod_isZero_iff _ _).2 ⟨fz i hi.1 hi.2, bz (i + 1) (by omega)⟩).of_iso e

end HodgeAtoms
