module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_x_cone_substitution_cutoff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_xtilde_cone_substitution_cutoff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_properties
public import Mathlib.Algebra.Group.Nat.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_embeddings

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- The two injective coefficient embeddings of the base-cone and exceptional-cone
completions into the Laurent target. Named so a projection of the base algebra does not
reduce these proofs. -/
noncomputable def blowupLatticeEmbeds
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
    (CX : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hCX : CX = QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])})
    (CXtilde : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hCXtilde : CXtilde = QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])})
    (φX : (A × (Fin 3 → ℤ)) →+ ℝ)
    (φXtilde : (A × (Fin 3 → ℤ)) →+ ℝ)
    (laur : LaurentGradedCompletionData R 2 degA)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ (w : ℤ) (p : Polynomial R),
      p ∈ GPoly w ↔ ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w)
    (srcX : ConeBulkCompletionData R (Polynomial R) GPoly CX
      (degL.comp CX.subtype) (φX.comp CX.subtype) d)
    (srcXtilde : ConeBulkCompletionData R (Polynomial R) GPoly CXtilde
      (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) d) :=
  let tgtA := @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
    laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
    QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d
  show
      { f : srcX.algebra ⟶ tgtA.algebra // Function.Injective f } ×
      { f : srcXtilde.algebra ⟶ tgtA.algebra // Function.Injective f } from
    ⟨blowupLatticeEmbedX R QW hQW_coord2 hfib degL s hs_pos degA hdegA hdeg_compat
        eQW heQW_pos heQW_nonneg hfin_QW d CX hCX φX laur GPoly hGPoly srcX,
      blowupLatticeEmbedXtilde R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA hdeg_compat
        hdeg_g1 hdeg_g2 eQW heQW_pos heQW_nonneg hfin_QW d CXtilde hCXtilde φXtilde laur
        GPoly hGPoly srcXtilde⟩

attribute [irreducible] blowupLatticeEmbeds

end HodgeAtoms.BlowupCoefficientRings

end

@[expose] public section

namespace HodgeAtoms.BlowupCoefficientRings

-- Retain the dependent lets in the quotient and algebra packages.
set_option cleanup.letToHave false in
/-- Assemble the Laurent scalar algebra, the two cone completions, and their
embeddings from the weighted and graded blowup lattice. -/
@[blueprint "blowup_lattice_coefficient_rings"]
noncomputable def blowupLatticeCoefficientRings
    (A : Type) [AddCommGroup A]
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
    (d : {a : ℕ // 0 < a} → ℕ) :
    let CX := QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])}
    let CXtilde := QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])}
    ∀ (φX : (A × (Fin 3 → ℤ)) →+ ℝ), (∀ x ∈ CX, x ≠ 0 → 0 < φX x) →
      ∀ (φXtilde : (A × (Fin 3 → ℤ)) →+ ℝ), (∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x) →
        { s : Σ (L R_X R_Xtilde T : AlgCat R),
              { f : R_X ⟶ T // Function.Injective f } ×
              { f : R_Xtilde ⟶ T // Function.Injective f } //
          ∃ hw : ∀ c : CX, 0 ≤ (φX.comp CX.subtype) c,
            s.2.1 =
              (coneBulkGradedCompletion R (Polynomial R)
                (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
                (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
                (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
                (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
                CX (degL.comp CX.subtype) (φX.comp CX.subtype) hw d).algebra } := by
  classical
  intro CX CXtilde φX hφX φXtilde hφXtilde
  -- Laurent graded completion L = R[z]((a)) with deg z = 2 and deg a = degA
  let laur := laurentGradedCompletion R 2 (by omega) degA hdegA
  let L_ring : AlgCat R := @AlgCat.of R _ laur.1 laur.2.1.toRing laur.2.2.1
  -- Nonnegative weights on CX and CXtilde
  have hφX_nonneg : ∀ c : CX, 0 ≤ φX c.1 := by
    intro c
    by_cases h0 : c.1 = 0
    · rw [h0, map_zero]
    · exact le_of_lt (hφX c.1 c.2 h0)
  have hφXtilde_nonneg : ∀ c : CXtilde, 0 ≤ φXtilde c.1 := by
    intro c
    by_cases h0 : c.1 = 0
    · rw [h0, map_zero]
    · exact le_of_lt (hφXtilde c.1 c.2 h0)
  let GPoly : ℤ → Submodule R (Polynomial R) :=
    AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)
  have hGPoly (w : ℤ) (p : Polynomial R) :
      p ∈ GPoly w ↔ ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w := by
    change (∀ j, j ∈ p.coeff.support → multiplesHom ℤ 2 j = w) ↔ _
    simp only [Finsupp.mem_support_iff, multiplesHom_apply, nsmul_eq_mul]
  have hPoly_int : DirectSum.IsInternal GPoly :=
    AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2)
  have hPoly_one : (1 : Polynomial R) ∈ GPoly 0 :=
    SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
  have hPoly_mul (u v : ℤ) (p : GPoly u) (q : GPoly v) :
      (p : Polynomial R) * q ∈ GPoly (u + v) := SetLike.mul_mem_graded p.2 q.2
  -- Assemble R_X, R_Xtilde, and A via coneBulkGradedCompletion
  let srcX := coneBulkGradedCompletion R (Polynomial R) GPoly hPoly_int hPoly_one hPoly_mul
    CX (degL.comp CX.subtype) (φX.comp CX.subtype) hφX_nonneg d
  let srcXtilde := coneBulkGradedCompletion R (Polynomial R) GPoly hPoly_int hPoly_one hPoly_mul
    CXtilde (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) hφXtilde_nonneg d
  let tgtA := @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
    laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
    QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d
  let embeds := blowupLatticeEmbeds R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA
    hdeg_compat hdeg_g1 hdeg_g2 eQW heQW_pos heQW_nonneg hfin_QW d
    CX rfl CXtilde rfl φX φXtilde laur GPoly hGPoly srcX srcXtilde
  exact ⟨⟨L_ring, srcX.algebra, srcXtilde.algebra, tgtA.algebra,
      embeds.1, embeds.2⟩, ⟨hφX_nonneg, rfl⟩⟩

end HodgeAtoms.BlowupCoefficientRings
