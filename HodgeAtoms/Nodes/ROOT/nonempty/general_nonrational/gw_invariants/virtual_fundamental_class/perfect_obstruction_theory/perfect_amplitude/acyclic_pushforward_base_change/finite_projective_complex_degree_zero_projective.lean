module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- A bounded complex of finite projectives with no positive cohomology has finite projective
degree-zero cohomology. -/
@[blueprint "finite_projective_complex_degree_zero_projective"]
theorem finiteProjectiveComplexDegreeZeroProjective {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ)
    (hLower : P.IsStrictlyGE 0) (hUpper : P.IsStrictlyLE (b : ℤ))
    (hTerms : ∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j))
    (hPositive : ∀ i : ℕ, 1 ≤ i → Subsingleton (P.homology (i : ℤ))) :
    Module.Finite R (P.homology 0) ∧ Module.Projective R (P.homology 0) := by
  have : P.IsStrictlyGE 0 := hLower
  have : P.IsStrictlyLE (b : ℤ) := hUpper
  -- Cycles in degree `(b + 1) - k` are finite projective, by descending induction from degree `b + 1`.
  have hCyc : ∀ k : ℕ, k ≤ b + 1 →
      Module.Finite R (P.cycles ((b : ℤ) + 1 - (k : ℤ))) ∧
        Module.Projective R (P.cycles ((b : ℤ) + 1 - (k : ℤ))) := by
    intro k hk
    induction k with
    | zero =>
      have hdeg : (b : ℤ) + 1 - ((0 : ℕ) : ℤ) = (b : ℤ) + 1 := by omega
      rw [hdeg]
      have hX : IsZero (P.X ((b : ℤ) + 1)) :=
        P.isZero_of_isStrictlyLE (b : ℤ) ((b : ℤ) + 1) (by omega)
      have hZ : IsZero (P.cycles ((b : ℤ) + 1)) := hX.of_mono (P.iCycles _)
      have : Subsingleton (P.cycles ((b : ℤ) + 1)) :=
        ModuleCat.isZero_iff_subsingleton.mp hZ
      refine ⟨?_, ?_⟩
      · have hsurj :
            Function.Surjective (0 : (Fin 0 → R) →ₗ[R] P.cycles ((b : ℤ) + 1)) := by
          intro x
          exact ⟨0, Subsingleton.elim _ _⟩
        exact Module.Finite.of_surjective
          (0 : (Fin 0 → R) →ₗ[R] P.cycles ((b : ℤ) + 1)) hsurj
      · exact Module.Projective.mk
          ⟨(0 : P.cycles ((b : ℤ) + 1) →ₗ[R] P.cycles ((b : ℤ) + 1) →₀ R),
            fun _ => Subsingleton.elim _ _⟩
    | succ k ih =>
      have hk' : k ≤ b + 1 := Nat.le_of_succ_le hk
      obtain ⟨hFin, hProj⟩ := ih hk'
      set j : ℤ := (b : ℤ) + 1 - (k : ℤ)
      have hj : (1 : ℤ) ≤ j := by omega
      have hidx : (b : ℤ) + 1 - ((Nat.succ k : ℕ) : ℤ) = j - 1 := by omega
      rw [hidx]
      have hRel : (ComplexShape.up ℤ).Rel (j - 1) j := by
        rw [ComplexShape.up_Rel]
        omega
      have hnat : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have hSub : Subsingleton (P.homology j) := by
        have hS : Subsingleton (P.homology ((j.toNat : ℕ) : ℤ)) :=
          hPositive j.toNat (by omega)
        simpa [hnat] using hS
      have hExact : P.ExactAt j :=
        (P.exactAt_iff_isZero_homology j).2
          (ModuleCat.isZero_iff_subsingleton.2 hSub)
      let S := ShortComplex.mk (P.iCycles (j - 1)) (P.toCycles (j - 1) j)
        (P.iCycles_toCycles (j - 1) j)
      have hSE : S.ShortExact :=
        P.shortExact_mk_iCycles_toCycles (j - 1) j hRel hExact
      have : Module.Finite R (P.cycles j) := hFin
      have : Module.Projective R (P.cycles j) := hProj
      have : Module.Finite R (P.X (j - 1)) := (hTerms (j - 1)).1
      have : Module.Projective R (P.X (j - 1)) := (hTerms (j - 1)).2
      have : Epi (P.toCycles (j - 1) j) := hSE.epi_g
      let s := Projective.factorThru (𝟙 (P.cycles j)) (P.toCycles (j - 1) j)
      have hs : s ≫ P.toCycles (j - 1) j = 𝟙 (P.cycles j) :=
        Projective.factorThru_comp (𝟙 (P.cycles j)) (P.toCycles (j - 1) j)
      have hw : (𝟙 (P.X (j - 1)) - P.toCycles (j - 1) j ≫ s) ≫ P.toCycles (j - 1) j = 0 := by
        rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self]
      let r := hSE.fIsKernel.lift
        (KernelFork.ofι (𝟙 (P.X (j - 1)) - P.toCycles (j - 1) j ≫ s) hw)
      have hr : r ≫ P.iCycles (j - 1) =
          𝟙 (P.X (j - 1)) - P.toCycles (j - 1) j ≫ s := by
        simpa [KernelFork.ι_ofι] using
          Fork.IsLimit.lift_ι
            (t := KernelFork.ofι (𝟙 (P.X (j - 1)) - P.toCycles (j - 1) j ≫ s) hw)
            hSE.fIsKernel
      have hfr : P.iCycles (j - 1) ≫ r = 𝟙 (P.cycles (j - 1)) := by
        have : Mono (P.iCycles (j - 1)) := hSE.mono_f
        rw [← cancel_mono (P.iCycles (j - 1)), Category.assoc, hr, Preadditive.comp_sub,
          Category.comp_id, ← Category.assoc, S.zero, Limits.zero_comp, sub_zero,
          Category.id_comp]
      exact ⟨
        CategoryTheory.Retract.moduleFinite ⟨P.iCycles (j - 1), r, hfr⟩,
        CategoryTheory.Retract.moduleProjective ⟨P.iCycles (j - 1), r, hfr⟩⟩
  have h0 := hCyc (b + 1) (Nat.le_refl _)
  have hdeg0 : (b : ℤ) + 1 - ((b + 1 : ℕ) : ℤ) = 0 := by omega
  have : Module.Finite R (P.cycles 0) := by
    rw [← hdeg0]
    exact h0.1
  have : Module.Projective R (P.cycles 0) := by
    rw [← hdeg0]
    exact h0.2
  have hXneg : IsZero (P.X (-1)) := P.isZero_of_isStrictlyGE 0 (-1) (by omega)
  have hd : P.d (-1) 0 = 0 := hXneg.eq_of_src _ _
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 :=
    (ComplexShape.up ℤ).prev_eq' (by rw [ComplexShape.up_Rel]; omega)
  let e := P.isoHomologyπ (-1) 0 hprev hd
  exact ⟨
    CategoryTheory.Retract.moduleFinite ⟨e.inv, e.hom, e.inv_hom_id⟩,
    CategoryTheory.Retract.moduleProjective ⟨e.inv, e.hom, e.inv_hom_id⟩⟩

end HodgeAtoms
