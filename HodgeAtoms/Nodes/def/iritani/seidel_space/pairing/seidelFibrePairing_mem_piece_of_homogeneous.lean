module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_separating
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A class whose pairings with all homogeneous classes are supported on the line
`2 (m_true + m_false) = w + v - 2 dim` has pure degree `w`. -/
theorem seidelFibrePairing_mem_piece_of_homogeneous (k : ℤ)
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : IsRankOneTorusAction Y) (w : ℤ)
    (u : SeidelFibreCohomology k (ComplexPoint Y.over))
    (hdeg : ∀ (v : ℤ) (aInf : SeidelFibreCohomology k (ComplexPoint Y.over)),
      aInf ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece v →
      ∀ (m : Bool →₀ ℕ),
        (seidelFibrePairing k Y action u aInf).coeff m ≠ 0 →
        (2 * (m true + m false) : ℤ) =
          w + v - 2 * (TopologicalSpace.dim Y.scheme : ℤ)) :
    u ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece w := by
  classical
  letI : MulAction (Bool → ℂˣ) (ComplexPoint Y.over) :=
    seidelFibreAction k (ComplexPoint Y.over)
  letI : ContinuousSMul (Bool → ℂˣ) (ComplexPoint Y.over) :=
    seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
  have hpiece_neg (z : ℤ) (hz : z < 0) :
      (seidelFibreGrading k (ComplexPoint Y.over)).piece z = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxdeg : x ∈ torusBorelDegree Bool (ComplexPoint Y.over) z := by
      rw [← torusBorelGrading_piece]
      exact hx
    rw [torusBorelDegree_mem_iff] at hxdeg
    apply Subtype.ext
    funext n
    apply DirectSum.ext
    intro j
    simpa using hxdeg n j (by omega)
  have hpair_deg (w' v : ℤ) (x aInf : SeidelFibreCohomology k (ComplexPoint Y.over))
      (hx : x ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece w')
      (ha : aInf ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece v)
      (m : Bool →₀ ℕ)
      (hm : (seidelFibrePairing k Y action x aInf).coeff m ≠ 0) :
      (2 * (m true + m false) : ℤ) =
        w' + v - 2 * (TopologicalSpace.dim Y.scheme : ℤ) := by
    by_cases hw : 0 ≤ w'
    · by_cases hv : 0 ≤ v
      · have hw' : ((w'.toNat : ℕ) : ℤ) = w' := Int.toNat_of_nonneg hw
        have hv' : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv
        have hx' : x ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece
            ((w'.toNat : ℕ) : ℤ) := by rwa [hw']
        have ha' : aInf ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece
            ((v.toNat : ℕ) : ℤ) := by rwa [hv']
        have h := seidelFibrePairing_coeff_degree k Y action w'.toNat v.toNat
          x aInf hx' ha' m hm
        have hdim : TopologicalSpace.dim ↥Y.over.left =
            TopologicalSpace.dim ↥Y.scheme := rfl
        rw [hw', hv', hdim] at h
        exact h
      · have hbot := hpiece_neg v (by omega)
        have ha0 : aInf = 0 := by
          have : aInf ∈ (⊥ : Submodule ℂ
              (SeidelFibreCohomology k (ComplexPoint Y.over))) := by
            rw [← hbot]
            exact ha
          simpa using this
        subst ha0
        simp at hm
    · have hbot := hpiece_neg w' (by omega)
      have hx0 : x = 0 := by
        have : x ∈ (⊥ : Submodule ℂ
            (SeidelFibreCohomology k (ComplexPoint Y.over))) := by
          rw [← hbot]
          exact hx
        simpa using this
      subst hx0
      simp at hm
  letI : DirectSum.Decomposition
      (seidelFibreGrading k (ComplexPoint Y.over)).piece :=
    DirectSum.IsInternal.chooseDecomposition
      (seidelFibreGrading k (ComplexPoint Y.over)).piece
      (seidelFibreGrading k (ComplexPoint Y.over)).isInternal
  set dec := DirectSum.decompose
    (seidelFibreGrading k (ComplexPoint Y.over)).piece u with hdec
  have hu_sum : u = ∑ b ∈ dec.support,
      (dec b : SeidelFibreCohomology k (ComplexPoint Y.over)) := by
    rw [← DirectSum.sum_support_decompose
      (seidelFibreGrading k (ComplexPoint Y.over)).piece u]
  have hterm_zero (w' : ℤ) (hw' : w' ≠ w) :
      (dec w' : SeidelFibreCohomology k (ComplexPoint Y.over)) = 0 := by
    apply seidelFibrePairing_separating k Y action
    intro aInf
    apply MvPolynomial.ext
    intro m
    set decA := DirectSum.decompose
      (seidelFibreGrading k (ComplexPoint Y.over)).piece aInf with hdecA
    have haInf_sum : aInf = ∑ v ∈ decA.support,
        (decA v : SeidelFibreCohomology k (ComplexPoint Y.over)) := by
      rw [← DirectSum.sum_support_decompose
        (seidelFibreGrading k (ComplexPoint Y.over)).piece aInf]
    have hpairA : seidelFibrePairing k Y action
        (dec w' : SeidelFibreCohomology k (ComplexPoint Y.over)) aInf =
        ∑ v ∈ decA.support, seidelFibrePairing k Y action
          (dec w' : SeidelFibreCohomology k (ComplexPoint Y.over))
          (decA v : SeidelFibreCohomology k (ComplexPoint Y.over)) := by
      conv_lhs => rw [haInf_sum]
      rw [map_sum]
    rw [hpairA, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hline : (2 * (m true + m false) : ℤ) =
        w' + v - 2 * (TopologicalSpace.dim Y.scheme : ℤ)
    · by_contra hcoeff
      have hw'_mem : w' ∈ dec.support := by
        by_contra hnot
        have hzw' : (dec w' : SeidelFibreCohomology k (ComplexPoint Y.over)) = 0 := by
          have h : dec w' = 0 := by
            by_contra hne
            exact hnot ((DFinsupp.mem_support_iff (f := dec)).mpr hne)
          rw [h]
          rfl
        rw [hzw'] at hcoeff
        simp at hcoeff
      have hpairU : seidelFibrePairing k Y action u
          (decA v : SeidelFibreCohomology k (ComplexPoint Y.over)) =
          ∑ b ∈ dec.support, seidelFibrePairing k Y action
            (dec b : SeidelFibreCohomology k (ComplexPoint Y.over))
            (decA v : SeidelFibreCohomology k (ComplexPoint Y.over)) := by
        conv_lhs => rw [hu_sum]
        rw [map_sum, LinearMap.sum_apply]
      have hcoeffU : (seidelFibrePairing k Y action u
          (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))).coeff m =
          ∑ b ∈ dec.support, (seidelFibrePairing k Y action
            (dec b : SeidelFibreCohomology k (ComplexPoint Y.over))
            (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))).coeff m := by
        rw [hpairU, MvPolynomial.coeff_sum]
      have hsum_single : (∑ b ∈ dec.support, (seidelFibrePairing k Y action
            (dec b : SeidelFibreCohomology k (ComplexPoint Y.over))
            (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))).coeff m) =
          (seidelFibrePairing k Y action
            (dec w' : SeidelFibreCohomology k (ComplexPoint Y.over))
            (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))).coeff m :=
        Finset.sum_eq_single w'
          (fun b _ hbw => by
            by_contra hne
            have hdeg_b := hpair_deg b v
              (dec b : SeidelFibreCohomology k (ComplexPoint Y.over))
              (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))
              (dec b).2 (decA v).2 m hne
            have hb_eq : b = w' := by omega
            exact hbw hb_eq)
          (fun hnot => absurd hw'_mem hnot)
      have hnonzero : (seidelFibrePairing k Y action u
          (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))).coeff m ≠ 0 := by
        rw [hcoeffU, hsum_single]
        exact hcoeff
      have hdeg_u := hdeg v
        (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))
        (decA v).2 m hnonzero
      have hw_eq : w' = w := by omega
      exact hw' hw_eq
    · by_contra hne
      have hdeg_b := hpair_deg w' v
        (dec w' : SeidelFibreCohomology k (ComplexPoint Y.over))
        (decA v : SeidelFibreCohomology k (ComplexPoint Y.over))
        (dec w').2 (decA v).2 m hne
      exact hline hdeg_b
  have hu_eq : u = (dec w : SeidelFibreCohomology k (ComplexPoint Y.over)) := by
    rw [hu_sum]
    by_cases hwmem : w ∈ dec.support
    · exact Finset.sum_eq_single w
        (fun b _ hbw => hterm_zero b hbw)
        (fun hnot => absurd hwmem hnot)
    · have hsum0 : (∑ b ∈ dec.support,
          (dec b : SeidelFibreCohomology k (ComplexPoint Y.over))) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hbw : b ≠ w := by
          rintro rfl
          exact hwmem hb
        exact hterm_zero b hbw
      have hwzero : (dec w : SeidelFibreCohomology k (ComplexPoint Y.over)) = 0 := by
        by_contra hne
        have hne' : dec w ≠ 0 := by
          intro h0
          exact hne (by rw [h0]; rfl)
        exact hwmem ((DFinsupp.mem_support_iff (f := dec)).mpr hne')
      rw [hsum0, hwzero]
  rw [hu_eq]
  exact (dec w).2

end HodgeAtoms
