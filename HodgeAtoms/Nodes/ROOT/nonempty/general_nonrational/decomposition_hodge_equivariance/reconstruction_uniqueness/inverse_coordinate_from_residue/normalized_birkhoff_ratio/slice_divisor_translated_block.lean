module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_first_coefficient
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

public import HodgeAtoms.Nodes.def.iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.def.iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.def.iritani.descendant_matrix_evaluation.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_translated_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.descendant_matrix_column_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_point_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_star_block
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor_of_inputs
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public noncomputable section
open AlgebraicGeometry TauCeti CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms

local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- At a translated point the divisor connection acts by the classical cup
matrix plus the energy derivative of the normalized first matrix. -/
@[blueprint "HodgeAtoms.sliceDivisor_translated_block"]
theorem sliceDivisor_translated_block
    {J K Λ : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (ρ : K → ℕ) (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (E : Λ →+ ℝ)
    (e : D →+ ℝ) (he : e = E.comp D.subtype)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (ι : J → K) (hι : Function.Injective ι) (hρ : ∀ i, δ i = ρ (ι i))
    (hδ : ∀ a, (δ a : ZMod 2) = p (ι a))
    (c : J → LaurentSeries ℂ)
    (f : K → 𝒮(p,e,LaurentSeries ℂ))
    (hf0 : ∀ a, ((f a).coeff 0).coeff 0 = 0)
    (hfpar : ∀ a d m, ((f a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p a)
    (M : Matrix J J (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D e exponent character
      (fun a =>
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (ι a)) +
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))) M)
    (hex : exponent 0 = 0) (hch : character 0 = 1) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    IsUnit (M.map origin) →
    (∀ i j k z, 0 < z → coef (Ring.inverse (M.map origin) i j) 0 0 k z = 0) →
    (∀ i j k, coef (Ring.inverse (M.map origin) i j) 0 0 k 0 =
      if i = j ∧ k = 0 then (1 : ℂ) else 0) →
    let u (i : J) := f (ι i) + NovikovSeries.single 0
      (SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c i))
    let τ (l : Λ × ℤ) (m : K →₀ ℕ) :=
      if h : l.1 ∈ D then ∑ i, ((((u i).coeff ⟨l.1,h⟩).coeff m).coeff l.2) • b i else 0
    (∀ i k, k ≤ 0 → (((u i).coeff 0).coeff 0).coeff k = 0) →
    (∀ i d m k, (((u i).coeff d).coeff m).coeff k ≠ 0 →
      (δ i : ZMod 2) = (oddDegree p m : ZMod 2)) →
    (∀ x : Λ, {d | (exponent d).1 = x}.Finite) →
    (∀ d, (exponent d).1 = 0 → d = 0) →
    (∀ d d', exponent (d+d') = exponent d + exponent d') →
    (∀ d d', character (d+d') = character d * character d') →
    ∀ (η : (Λ × ℤ) →+ ℂ) (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)),
    (∀ l, η l = (E l.1 : ℂ)) →
    (letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
     letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
       inferInstanceAs (LocallyOfFiniteType Y.structureMap)
     letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
     letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
     ∀ d, η (exponent d) = (Classical.choose (numericalPairing Y.over
       (TopologicalSpace.dim Y.over.left)).2) ξ d.val) →
    let G : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := DirectSum.of _ 2 ξ
    ∀ (cup : Matrix K K ℂ),
    (∀ i j, cup (ι i) (ι j) = b.repr (G * b j) i) →
    (∀ i r, r ∉ Set.range ι → cup (ι i) r = 0) →
    let C : Matrix K K R := Matrix.of fun i j => NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cup i j))))
    ∀ (T₁ T T' Ψ : Matrix K K R),
    (∀ i j d m k z, z ≠ 0 → coef (T₁ i j) d m k z = 0) →
    (∀ i j d m k, coef (T₁ (ι i) (ι j)) d m k 0 =
      coef ((Ring.inverse (M.map origin) * M) i j) d m k (-1)) →
    (∀ i r, r ∉ Set.range ι → ∀ d m k, coef (T₁ (ι i) r) d m k 0 = 0) →
    (∀ i j, IsLoopBulkSubstitution p e f (T₁ i j) (T i j)) →
    (∀ i j d m k z, coef (T' i j) d m k z = (e d : ℂ) * coef (T i j) d m k z) →
    (∀ i j d m k z, coef (Ψ (ι i) j) d m k z ≠ 0 →
      (oddDegree p m : ZMod 2) = δ i + (ρ j : ZMod 2)) →
    ∀ {N : ℕ} (β : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, β i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (_ : OrdinaryFundamentalSolutionInputs Y B cor),
    ∀ (j : K) (v : Λ × ℤ → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
    (∀ l m n, (v l m).coeff n = ∑ i,
      (if h : l.1 ∈ D then (-1 : ℂ) ^ (oddDegree p m * δ i) *
        coef (Ψ (ι i) j) ⟨l.1,h⟩ m l.2 n else 0) • b i) →
    ∀ (i : J) (d : D) (m : K →₀ ℕ) (k : ℤ) (w : ℕ), OddSquarefree p m →
    b.repr ((bulkStarFamily Y degree exponent character β deg B cor τ 0
      (divisorLetterFamily η G τ) v (d.val,k) m).coeff w) i =
      (-1 : ℂ) ^ (oddDegree p m * δ i) * coef (((C + T') * Ψ) (ι i) j) d m k w := by
  subst e
  intro R origin coef hu hv hz u τ hpoint hpar hfib href hexadd hcadd η ξ hη hpair G
    cup hcup hcoff C T₁ T T' Ψ hloop hx hoff hs hd hΨ N β deg hβ B cor hIn j v hvv i d m k w hm
  let e := E.comp D.subtype
  haveI : Nonempty K := ⟨j⟩
  have hp' (r) : (degree r : ZMod 2) = p r := by
    have hh := (ZMod.intCast_eq_one_iff_odd (n := degree r)).trans (hp r)
    exact (show ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y by decide) _ _ hh
  obtain ⟨M',hM'⟩ := isDescendantMatrixEvaluation_exists Y b δ hb degree p hp' D e hpos hfin
    exponent hexpD hfib hex href character u hpoint hpar
  obtain ⟨A,hfib',hmem,hfinite,hsupp,hzero,htrip⟩ := slice_point_cone Y p D E hpos hfin
    exponent hexpD hfib (fun q h => by rw [href q h,hex]; rfl) b u hpoint
  have hτ (l : Λ × ℤ) (n : K →₀ ℕ) (t : ℕ) (hn : (τ l n) t ≠ 0) :
      (oddDegree p n : ZMod 2) = t := by
    by_contra hne
    apply hn
    unfold τ
    split
    · rename_i hl
      rw [DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [DirectSum.smul_apply]
      by_cases h : (((u r).coeff ⟨l.1,hl⟩).coeff n).coeff l.2 = 0
      · rw [h,zero_smul]
      have ht : t ≠ δ r := fun he => hne (he ▸ (hpar r _ _ _ h).symm)
      obtain ⟨x,he⟩ := hb r
      rw [he,DirectSum.of_eq_of_ne _ _ _ ht,smul_zero]
    · simp
  have ho (l : Λ × ℤ) (n : K →₀ ℕ) (t : ℕ) (hn : (τ l n) t ≠ 0) :
      Odd t ↔ Odd (n.sum fun r c => (c : ℤ) * degree r) := by
    rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.intCast_eq_one_iff_odd, ← hτ l n t hn]
    apply iff_of_eq
    apply congrArg (fun z : ZMod 2 => z = 1)
    rw [oddDegree_apply,Finsupp.sum,Finsupp.sum,Nat.cast_sum,Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul,Int.cast_natCast,hp']
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (p r) with h | h <;> simp [h]
  obtain ⟨hc,_,hpM⟩ := descendantMatrix_column_data Y b degree p D e exponent character u M'
    hM' hex hch δ hb
  have ht := fun r s => normalized_translated_first Y b δ hb degree p hp D e hpos hfin
    exponent hexpD character ι hι hδ c f hf0 hfpar M M' hM hM' hex hch hu hv hz r s
    _ _ (hx r s) (hs (ι r) (ι s))
  have hL (r s q n t z) (h : z ≠ 0) : coef (T r s) q n t z = 0 :=
    (loopBulkSubstitution_const_slice_eq p e hpos hfin f hf0 _ _ (hs r s) z
      (fun _ _ _ _ => hloop _ _ _ _ _ _ h) q n t).trans (hloop _ _ _ _ _ _ h)
  have hO (r) (hr : r ∉ Set.range ι) (q n t) : coef (T (ι i) r) q n t 0 = 0 :=
    (loopBulkSubstitution_const_slice_eq p e hpos hfin f hf0 _ _ (hs (ι i) r) 0
      (fun _ _ _ _ => hoff i r hr _ _ _) q n t).trans (hoff i r hr _ _ _)
  have hA (r s q n t z) : coef ((C + T') r s) q n t z =
      (if q = 0 ∧ n = 0 ∧ t = 0 ∧ z = 0 then cup r s else 0) +
        (e q : ℂ) * coef (T r s) q n t z := by
    rw [← hd]
    unfold coef
    rw [Matrix.add_apply, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add]
    apply congrArg (· + coef (T' r s) q n t z)
    have h := loopConstant_coeff p e (cup r s) q n t z
    refine h.trans ?_
    split <;> rfl
  have hL' (r s q n t z) (h : z ≠ 0) : coef ((C + T') r s) q n t z = 0 := by
    rw [hA,hL _ _ _ _ _ _ h]
    simp [h]
  have hO' (r) (hr : r ∉ Set.range ι) (q n t) : coef ((C + T') (ι i) r) q n t 0 = 0 := by
    rw [hA,hO r hr,hcoff i r hr]
    simp
  have hcupdeg (s : J) (hne : cup (ι i) (ι s) ≠ 0) : δ i = 2 + δ s := by
    by_contra hne'
    apply hne
    obtain ⟨x,hx'⟩ := hb s
    rw [hcup,hx']
    unfold G
    rw [ordinaryCohomologyRing_of_mul_of _ (rfl : 2 + δ s = 2 + δ s)]
    exact gradedBasis_repr_of_ne b δ hb _ _ i hne'
  dsimp only [coef] at hA
  rw [hρ i]
  refine sliceDivisor_star_block Y degree exponent character A τ hcadd hexadd hfib' hmem hfinite
    hsupp hzero ho β deg hβ B cor hIn hex hch b ι hι ρ (fun r => by rw [← hρ]; exact hb r)
    _ hc p hp D e v (htrip (fun r => Ψ (ι r) j) δ v hvv) η G ?_ T (C + T') Ψ hL' i j d m k w hm
    ?_ ?_ ?_ ?_ ?_ ?_ |>.trans ?_
  · intro r q n t
    rw [hpair q]
    exact genusZeroFundamentalSolution_divisor Y β deg hβ B cor hIn ξ r q n t
  · intro r l n hn
    by_cases hl : l.1 ∈ D
    · have hne : (⟨l.1,hl⟩ : D) ≠ 0 := by
        intro he
        apply hn
        rw [hη,show l.1 = 0 from congrArg Subtype.val he,map_zero,Complex.ofReal_zero]
      simp only [dite_eq_left hl,Module.Basis.repr_sum_self,ht i r,ite_eq_right (show ¬
        (⟨l.1,hl⟩ = (0 : D) ∧ n = 0) from fun h => hne h.1),hρ]
    · simp [hl]
  · intro r l n
    by_cases hl : l.1 ∈ D
    · simp only [dite_eq_left hl]
      rw [hA,hη,hcup]
      have he : e ⟨l.1,hl⟩ = E l.1 := rfl
      have hz' : (⟨l.1,hl⟩ : D) = 0 ↔ l.1 = 0 := Subtype.ext_iff
      simp only [he,hz']
      by_cases h : l = 0 ∧ n = 0
      · obtain ⟨rfl,rfl⟩ := h
        simp
      rw [ite_eq_right h,ite_eq_right (show ¬ (l.1 = 0 ∧ n = 0 ∧ l.2 = 0 ∧ True)
        from fun hh => h ⟨Prod.ext hh.1 hh.2.2.1,hh.2.1⟩),zero_add,add_zero,mul_left_comm]
    · have hn : l ≠ 0 := by rintro rfl; exact hl D.zero_mem
      simp [hl,hn]
  · intro r l n hn
    by_cases hl : l.1 ∈ D
    · simp only [dite_eq_left hl] at hn
      by_cases hr : r ∈ Set.range ι
      · obtain ⟨s,rfl⟩ := hr
        rw [hA] at hn
        by_cases ht0 : coef (T (ι i) (ι s)) ⟨l.1,hl⟩ n l.2 0 = 0
        · unfold coef at ht0
          rw [ht0,mul_zero,add_zero] at hn
          split at hn
          · rename_i hh
            rw [hh.2.1,← hρ,← hρ,hcupdeg s hn,map_zero,Nat.cast_zero,Nat.cast_add]
            generalize (δ s : ZMod 2) = a
            exact (show ∀ x : ZMod 2, 0 = (↑(2 : ℕ) + x) + x by decide) a
          contradiction
        have heq := ht i s ⟨l.1,hl⟩ n l.2
        dsimp only [coef] at heq ht0
        rw [heq] at ht0
        split at ht0
        · contradiction
        simpa only [hρ] using hpM hτ i s _ _ _ _ ht0
      exact False.elim (hn (hO' _ hr _ _ _))
    · simp [hl] at hn
  · intro r hr l n
    by_cases hl : l.1 ∈ D
    · simp only [dite_eq_left hl]; exact hO' _ hr _ _ _
    · simp [hl]
  · rintro _ ⟨r,rfl⟩ l n hn
    by_cases hl : l.1 ∈ D
    · simp only [dite_eq_left hl] at hn
      rw [← hρ]; exact hΨ _ _ _ _ _ _ hn
    · simp [hl] at hn
  · intro r l n
    rw [hvv,Module.Basis.repr_sum_self]
    by_cases hl : l.1 ∈ D <;> simp [hl,hρ,coef]
  · simp only [dite_eq_left d.property,Subtype.coe_eta,coef]
end HodgeAtoms
