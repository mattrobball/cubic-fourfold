module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Hironaka.Algebra.RegularSmooth.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
import Hironaka.Scheme.IdealSheaf.Derivative.Pullback
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.TotallySplit
import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

universe u

/-- Residue fields of an étale node chart over an algebraically closed field are identified. -/
@[blueprint "etale_node_chart_stalks_residue"]
theorem etale_node_chart_stalks_residue (K : Type u) [Field K] [IsAlgClosed K]
    {P : Ideal (TauCeti.NodeAlgebra K 0)} (_ : P.IsPrime)
    (hcoord0 : TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ P)
    (hcoord1 : TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ P)
    {T : Type u} [CommRing T] [IsLocalRing T] [Algebra K T]
    {R : Type u} [CommRing R] [IsLocalRing R] [Algebra K R]
    (φ : Localization.AtPrime P →ₐ[K] T) (ψ : R →ₐ[K] T)
    [IsLocalHom φ.toRingHom] [IsLocalHom ψ.toRingHom]
    (hφf : letI := φ.toRingHom.toAlgebra; Algebra.FormallyEtale (Localization.AtPrime P) T)
    (hφt : letI := φ.toRingHom.toAlgebra; Algebra.EssFiniteType (Localization.AtPrime P) T)
    (hψf : letI := ψ.toRingHom.toAlgebra; Algebra.FormallyEtale R T)
    (hψt : letI := ψ.toRingHom.toAlgebra; Algebra.EssFiniteType R T) :
    Function.Bijective (IsLocalRing.ResidueField.map φ.toRingHom) ∧
      Function.Bijective (IsLocalRing.ResidueField.map ψ.toRingHom) := by
  let _ := hψf
  let _ := hψt
  let : Algebra (Localization.AtPrime P) T := φ.toRingHom.toAlgebra
  have : Algebra.FormallyEtale (Localization.AtPrime P) T := hφf
  have : Algebra.EssFiniteType (Localization.AtPrime P) T := hφt
  have : IsScalarTower K (Localization.AtPrime P) T :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  -- Step 1: `K → NodeAlgebra K 0 ⧸ P` is surjective (every element is congruent to its constant term).
  have hmodP : ∀ a : TauCeti.NodeAlgebra K 0, ∃ c : K,
      a - algebraMap K (TauCeti.NodeAlgebra K 0) c ∈ P := by
    intro a
    obtain ⟨f, rfl⟩ := TauCeti.NodeAlgebra.mk_surjective 0 a
    refine ⟨MvPolynomial.constantCoeff f, ?_⟩
    have hdiff : TauCeti.NodeAlgebra.mk 0 f -
        algebraMap K (TauCeti.NodeAlgebra K 0) (MvPolynomial.constantCoeff f) =
        TauCeti.NodeAlgebra.mk 0 (f - MvPolynomial.C (MvPolynomial.constantCoeff f)) := by
      simp [map_sub]
    rw [hdiff]
    have hmem_ker : f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
        RingHom.ker (MvPolynomial.eval (0 : Fin 2 → K)) := by
      rw [RingHom.mem_ker, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_zero]
      exact sub_self _
    have hspan_le : RingHom.ker (MvPolynomial.eval (0 : Fin 2 → K)) ≤
        Ideal.comap (TauCeti.NodeAlgebra.mk 0).toRingHom P := by
      intro g hg
      rw [RingHom.mem_ker] at hg
      rw [Ideal.mem_comap]
      have hdecomp : g = ∑ d ∈ g.support, MvPolynomial.monomial d (g.coeff d) :=
        g.as_sum
      rw [hdecomp, map_sum]
      refine Ideal.sum_mem P fun d hd => ?_
      by_cases hd0 : d = 0
      · subst hd0
        have hzero : g.coeff 0 = 0 := by
          have : MvPolynomial.constantCoeff g = g.coeff 0 := rfl
          rw [← this, ← MvPolynomial.eval_zero]
          exact hg
        simp [hzero]
      · obtain ⟨i, hi⟩ : ∃ i : Fin 2, d i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hd0 (Finsupp.ext hall)
        have hmon : MvPolynomial.monomial d (g.coeff d) =
            MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (g.coeff d) := by
          have hd_eq : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
            ext j
            by_cases hj : j = i
            · subst hj
              have hpos : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr hi
              simp [Finsupp.single_eq_same, Nat.add_sub_cancel' hpos]
            · simp [Ne.symm hj]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hd_eq]
        rw [hmon, map_mul]
        refine Ideal.mul_mem_right _ P ?_
        change TauCeti.NodeAlgebra.mk 0 (MvPolynomial.X i) ∈ P
        rw [TauCeti.NodeAlgebra.mk_X]
        fin_cases i
        · exact hcoord0
        · exact hcoord1
    exact hspan_le hmem_ker
  -- Step 2: `K → IsLocalRing.ResidueField (Localization.AtPrime P)` is surjective.
  have hK_locP : Function.Surjective
      (algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime P))) := by
    have hres_mod : ∀ a : TauCeti.NodeAlgebra K 0, ∃ c : K,
        IsLocalRing.residue (Localization.AtPrime P) (algebraMap _ _ a) =
          algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime P)) c := by
      intro a
      obtain ⟨c, hc⟩ := hmodP a
      refine ⟨c, ?_⟩
      rw [← sub_eq_zero]
      have hsub : IsLocalRing.residue (Localization.AtPrime P)
            (algebraMap (TauCeti.NodeAlgebra K 0) (Localization.AtPrime P)
              (a - algebraMap K (TauCeti.NodeAlgebra K 0) c)) = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff,
          ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
        exact Ideal.mem_map_of_mem _ hc
      simpa [map_sub, IsScalarTower.algebraMap_apply K (TauCeti.NodeAlgebra K 0)
        (Localization.AtPrime P), IsScalarTower.algebraMap_apply K (Localization.AtPrime P)
        (IsLocalRing.ResidueField (Localization.AtPrime P))] using hsub
    intro x
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨⟨a, s, hs⟩, hz⟩ := IsLocalization.surj P.primeCompl z
    obtain ⟨ca, hca⟩ := hres_mod a
    obtain ⟨cs, hcs⟩ := hres_mod s
    have hcs_ne : cs ≠ 0 := by
      intro h0
      rw [h0, map_zero, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff] at hcs
      exact hcs (IsLocalization.map_units (Localization.AtPrime P) ⟨s, hs⟩)
    refine ⟨ca / cs, ?_⟩
    have hmul : IsLocalRing.residue (Localization.AtPrime P) z *
        algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime P)) cs =
        algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime P)) ca := by
      rw [← hcs, ← hca, ← map_mul]
      exact congrArg (IsLocalRing.residue (Localization.AtPrime P)) hz
    have hcs_ne' : algebraMap K (IsLocalRing.ResidueField (Localization.AtPrime P)) cs ≠ 0 :=
      (map_ne_zero _).mpr hcs_ne
    rw [map_div₀]
    exact (eq_div_of_mul_eq hcs_ne' hmul).symm
  -- Step 3: `ResidueField T` is formally unramified and essentially of finite type over `K`,
  -- hence finite split over `K`, hence `K → ResidueField T` is surjective.
  have : Algebra.EssFiniteType K (IsLocalRing.ResidueField (Localization.AtPrime P)) :=
    Algebra.EssFiniteType.of_surjective (Algebra.ofId K _) hK_locP
  let : Algebra (IsLocalRing.ResidueField (Localization.AtPrime P)) (IsLocalRing.ResidueField T) :=
    (IsLocalRing.ResidueField.map φ.toRingHom).toAlgebra
  have : IsScalarTower (Localization.AtPrime P) (IsLocalRing.ResidueField (Localization.AtPrime P))
      (IsLocalRing.ResidueField T) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalRing.ResidueField.map_residue φ.toRingHom x).symm
  have : IsScalarTower K (IsLocalRing.ResidueField (Localization.AtPrime P))
      (IsLocalRing.ResidueField T) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      have h1 : algebraMap K (IsLocalRing.ResidueField T) c =
          IsLocalRing.residue T (φ (algebraMap K (Localization.AtPrime P) c)) := by
        rw [φ.commutes]
        rfl
      exact h1.trans (IsLocalRing.ResidueField.map_residue φ.toRingHom _).symm
  have : Algebra.FormallyUnramified (Localization.AtPrime P) (IsLocalRing.ResidueField T) :=
    Algebra.FormallyUnramified.comp (Localization.AtPrime P) T (IsLocalRing.ResidueField T)
  have : Algebra.FormallyUnramified (IsLocalRing.ResidueField (Localization.AtPrime P))
      (IsLocalRing.ResidueField T) :=
    Algebra.FormallyUnramified.of_restrictScalars (Localization.AtPrime P)
      (IsLocalRing.ResidueField (Localization.AtPrime P)) (IsLocalRing.ResidueField T)
  have : Algebra.EssFiniteType (Localization.AtPrime P) (IsLocalRing.ResidueField T) :=
    Algebra.EssFiniteType.comp (Localization.AtPrime P) T (IsLocalRing.ResidueField T)
  have : Algebra.EssFiniteType (IsLocalRing.ResidueField (Localization.AtPrime P))
      (IsLocalRing.ResidueField T) :=
    Algebra.EssFiniteType.of_comp (Localization.AtPrime P)
      (IsLocalRing.ResidueField (Localization.AtPrime P)) (IsLocalRing.ResidueField T)
  have : Algebra.FormallyUnramified K (IsLocalRing.ResidueField (Localization.AtPrime P)) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId K _) hK_locP
  have : Algebra.FormallyUnramified K (IsLocalRing.ResidueField T) :=
    Algebra.FormallyUnramified.comp K (IsLocalRing.ResidueField (Localization.AtPrime P))
      (IsLocalRing.ResidueField T)
  have : Algebra.EssFiniteType K (IsLocalRing.ResidueField T) :=
    Algebra.EssFiniteType.comp K (IsLocalRing.ResidueField (Localization.AtPrime P))
      (IsLocalRing.ResidueField T)
  have : Algebra.FormallyEtale K (IsLocalRing.ResidueField T) :=
    Algebra.FormallyEtale.of_formallyUnramified_of_field K (IsLocalRing.ResidueField T)
  have : Algebra.IsFiniteSplit K (IsLocalRing.ResidueField T) := inferInstance
  have hK_resT : Function.Surjective (algebraMap K (IsLocalRing.ResidueField T)) := by
    have hbij := Algebra.IsFiniteSplit.bijective_algebraMap_quotient
      (k := K) (R := IsLocalRing.ResidueField T) ⊥
    intro y
    obtain ⟨c, hc⟩ := hbij.2 (Ideal.Quotient.mk ⊥ y)
    refine ⟨c, ?_⟩
    have : Ideal.Quotient.mk (⊥ : Ideal (IsLocalRing.ResidueField T)) (algebraMap K _ c) =
        Ideal.Quotient.mk ⊥ y := hc
    rwa [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at this
  -- Step 4: Both residue field maps are field homs whose precompositions with `K` are surjective!
  constructor
  · refine ⟨(IsLocalRing.ResidueField.map φ.toRingHom).injective, fun y => ?_⟩
    obtain ⟨c, rfl⟩ := hK_resT y
    refine ⟨algebraMap K _ c, ?_⟩
    change IsLocalRing.ResidueField.map φ.toRingHom
      (IsLocalRing.residue _ (algebraMap K _ c)) = IsLocalRing.residue T (algebraMap K T c)
    rw [IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue T) (φ.commutes c)
  · refine ⟨(IsLocalRing.ResidueField.map ψ.toRingHom).injective, fun y => ?_⟩
    obtain ⟨c, rfl⟩ := hK_resT y
    refine ⟨algebraMap K _ c, ?_⟩
    change IsLocalRing.ResidueField.map ψ.toRingHom
      (IsLocalRing.residue _ (algebraMap K _ c)) = IsLocalRing.residue T (algebraMap K T c)
    rw [IsLocalRing.ResidueField.map_residue]
    exact congrArg (IsLocalRing.residue T) (ψ.commutes c)

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
