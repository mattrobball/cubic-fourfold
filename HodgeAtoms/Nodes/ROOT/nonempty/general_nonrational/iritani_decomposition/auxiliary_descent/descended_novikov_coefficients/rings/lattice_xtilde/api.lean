module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.embedding.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_embeddings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_embeddings

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The coefficients of the exceptional-cone embedding into the Laurent target, read under any
presentation of that embedding. -/
theorem blowupLatticeEmbedXtilde_coefficient
    {A : Type} [AddCommGroup A]
    (R : Type) [CommRing R]
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW_coord2 : ∀ q ∈ QW, q.2 2 = 0)
    (hfib : (0, ![1, -1, 0]) ∈ QW ∧ (0, ![0, 1, 0]) ∈ QW)
    (degL : (A × (Fin 3 → ℤ)) →+ ℤ)
    (r : ℕ) (hr : 2 ≤ r)
    (s : ℕ) (hs_pos : 0 < (s : ℤ)) (degA : ℤ) (hdegA : degA < 0)
    (hdeg_compat : ∀ v : A × (Fin 3 → ℤ),
      degL ((blowupSubstitutionCoordinates A s).1 v) +
        (blowupSubstitutionCoordinates A s).2 v * degA = degL v)
    (hdeg_g1 : degL (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1))
    (hdeg_g2 : degL (0, ![0, 0, 1]) = 2)
    (eQW : QW →+ ℝ)
    (heQW_pos : ∀ q : QW, q ≠ 0 → 0 < eQW q)
    (heQW_nonneg : ∀ q : QW, 0 ≤ eQW q)
    (hfin_QW : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
    (d : {a : ℕ // 0 < a} → ℕ)
    (CXtilde : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hCXtilde : CXtilde = QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])})
    (φXtilde : (A × (Fin 3 → ℤ)) →+ ℝ)
    (laur : LaurentGradedCompletionData R 2 degA)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ (w : ℤ) (p : Polynomial R),
      p ∈ GPoly w ↔ ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly CXtilde
      (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra R laur.1 := laur.2.2.1
    let tgtA := @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d
    ∀ (T : Σ (Q : AddSubmonoid (A × (Fin 3 → ℤ))) (degQ : Q →+ ℤ) (eQ : Q →+ ℝ),
        ConeBulkCompletionData R laur.1 laur.2.2.2.1 Q degQ eQ d),
      T = ⟨QW, degL.comp QW.subtype, eQW, tgtA⟩ →
    ∀ (a b : AlgCat R) (f : a ⟶ b),
      (⟨a, b, f⟩ : Σ a b : AlgCat R, (a ⟶ b)) =
        ⟨src.algebra, tgtA.algebra, (blowupLatticeEmbedXtilde R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA hdeg_compat hdeg_g1 hdeg_g2
          eQW heQW_pos heQW_nonneg hfin_QW d CXtilde hCXtilde φXtilde laur GPoly hGPoly src).1⟩ →
    ∀ (x : a) (y : degreewiseBulkCoordinateCompletion src.quotData), HEq x y →
      ∀ (y' : degreewiseBulkCoordinateCompletion T.2.2.2.quotData), HEq (f.hom x) y' →
      ∀ (q : T.1) (mb : BulkIndex[d]) (j : ℕ) (k : ℤ),
        (∀ c : CXtilde, (blowupSubstitutionCoordinates A s).1 c.1 = q.1 →
            (blowupSubstitutionCoordinates A s).2 c.1 = k →
          laur.2.2.2.2.coefficient j k (coneBulkCoefficient T.2.2.2 q mb y') =
            (coneBulkCoefficient src c mb y).coeff j) ∧
        ((∀ c : CXtilde, (blowupSubstitutionCoordinates A s).1 c.1 = q.1 →
            (blowupSubstitutionCoordinates A s).2 c.1 ≠ k) →
          laur.2.2.2.2.coefficient j k (coneBulkCoefficient T.2.2.2 q mb y') = 0) := by
  intro tgtA T hT a b f hf x y hy y' hy' q mb j k
  subst hT
  cases hf
  dsimp only at y' hy' ⊢
  unfold blowupLatticeEmbedXtilde at hy'
  let : CommRing laur.1 := laur.2.1
  let : Algebra R laur.1 := laur.2.2.1
  have h := coneToLaurentEmbedding_coefficient R 2 (by omega) degA hdegA _ laur.2.2.2.1
    laur.2.2.2.2 d GPoly hGPoly _ _ _ _ _ _ src tgtA hfin_QW _ _ _ _ _ x y hy y' hy' q mb j k
  exact ⟨fun c h1 h2 => h.1 c (Subtype.ext h1) h2,
    fun hno => h.2 (fun c hc => hno c (congrArg Subtype.val hc))⟩

unseal blowupLatticeEmbeds in
/-- The exceptional embedding of the lattice coefficient rings is the named lattice embedding. -/
theorem blowupLatticeCoefficientRings_embedXtilde
    {A : Type} [AddCommGroup A]
    (R : Type) [CommRing R]
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW_coord2 : ∀ q ∈ QW, q.2 2 = 0)
    (hfib : (0, ![1, -1, 0]) ∈ QW ∧ (0, ![0, 1, 0]) ∈ QW)
    (degL : (A × (Fin 3 → ℤ)) →+ ℤ)
    (r : ℕ) (hr : 2 ≤ r)
    (s : ℕ) (hs_pos : 0 < (s : ℤ)) (degA : ℤ) (hdegA : degA < 0)
    (hdeg_compat : ∀ v : A × (Fin 3 → ℤ),
      degL ((blowupSubstitutionCoordinates A s).1 v) +
        (blowupSubstitutionCoordinates A s).2 v * degA = degL v)
    (hdeg_g1 : degL (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1))
    (hdeg_g2 : degL (0, ![0, 0, 1]) = 2)
    (eQW : QW →+ ℝ)
    (heQW_pos : ∀ q : QW, q ≠ 0 → 0 < eQW q)
    (heQW_nonneg : ∀ q : QW, 0 ≤ eQW q)
    (hfin_QW : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
    (d : {a : ℕ // 0 < a} → ℕ)
    (φX : (A × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])}, x ≠ 0 → 0 < φX x)
    (φXt : (A × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])}, x ≠ 0 → 0 < φXt x)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPolyEq : GPoly = AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
    (hGPoly : ∀ (w : ℤ) (p : Polynomial R),
      p ∈ GPoly w ↔ ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w)
    (CXt : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hCXt : CXt = QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])})
    (src : ConeBulkCompletionData R (Polynomial R) GPoly CXt
      (degL.comp CXt.subtype) (φXt.comp CXt.subtype) d)
    (hsrc : ∀ (hwt : ∀ c : CXt, 0 ≤ (φXt.comp CXt.subtype) c),
      HEq src (coneBulkGradedCompletion R (Polynomial R)
        (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
        (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
        (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
        (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
        CXt (degL.comp CXt.subtype) (φXt.comp CXt.subtype) hwt d))
    (laur : LaurentGradedCompletionData R 2 degA)
    (hlaur : laur = laurentGradedCompletion R 2 (by omega) degA hdegA)
    (hwt : ∀ c : CXt, 0 ≤ (φXt.comp CXt.subtype) c) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra R laur.1 := laur.2.2.1
    let tgtA := @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d
    let packed := blowupLatticeCoefficientRings A R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA
      hdeg_compat hdeg_g1 hdeg_g2 eQW heQW_pos heQW_nonneg hfin_QW d φX hφX φXt hφXt
    (⟨packed.1.2.2.1, packed.1.2.2.2.1, packed.1.2.2.2.2.2.1⟩ : Σ a b : AlgCat R, (a ⟶ b)) =
      ⟨src.algebra, tgtA.algebra, (blowupLatticeEmbedXtilde R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA hdeg_compat hdeg_g1 hdeg_g2
        eQW heQW_pos heQW_nonneg hfin_QW d CXt hCXt φXt laur GPoly hGPoly src).1⟩ := by
  intro tgtA packed
  subst hlaur
  subst hGPolyEq
  subst hCXt
  obtain rfl := eq_of_heq (hsrc hwt)
  rfl

end HodgeAtoms.BlowupCoefficientRings
