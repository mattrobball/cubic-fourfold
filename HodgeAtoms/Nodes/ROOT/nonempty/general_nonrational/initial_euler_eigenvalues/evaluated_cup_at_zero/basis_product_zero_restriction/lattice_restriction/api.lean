module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_embeddings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.embedding_restriction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api

public section

open CategoryTheory
open scoped DirectSum TensorProduct


namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
unseal BlowupCoefficientRings.blowupLatticeEmbeds in
/-- The base-cone coefficient embedding is the embedding of a cone-bulk completion into a Laurent
completion along some projection of curve classes, whose zero classes are those killed by the
substitution. -/
theorem blowupLatticeEmbeds_exists_projection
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
      (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) d) :
    ∃ (π : CX →+ QW) (ν : CX →+ ℤ),
      (∀ c : CX, π c = 0 → (blowupSubstitutionCoordinates A s).1 c.1 = 0) ∧
      ∃ (hinj : _) (hdeg : _) (hcut : _),
        (blowupLatticeEmbeds R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA hdeg_compat
          hdeg_g1 hdeg_g2 eQW heQW_pos heQW_nonneg hfin_QW d CX hCX CXtilde hCXtilde φX φXtilde
          laur GPoly hGPoly srcX srcXtilde).1 =
        @coneToLaurentEmbedding R inferInstance 2 (by omega) degA hdegA laur.1 laur.2.1 laur.2.2.1
          laur.2.2.2.1 laur.2.2.2.2 d GPoly hGPoly
          CX inferInstance (degL.comp CX.subtype) (φX.comp CX.subtype)
          QW inferInstance (degL.comp QW.subtype) eQW srcX
          (@coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
        QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d) hfin_QW π ν hinj hdeg hcut := by
  refine ⟨?π, ?ν, ?_, ?_, ?_, ?_, ?h⟩
  case h =>
    unfold blowupLatticeEmbeds blowupLatticeEmbedX
    exact rfl
  exact fun c hc => congrArg Subtype.val hc

set_option cleanup.letToHave false in
/-- The vanishing of the restriction for any map equal to the embedding of a cone-bulk completion into
a Laurent completion. -/
theorem zeroRestriction_eq_zero_of_eq_coneToLaurentEmbedding
    (R : Type) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [instTgt : AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hinj : Function.Injective (fun c => (π c, ν c)))
    (hdeg : ∀ c : M_src, degTgt (π c) + ν c * degA = degSrc c)
    (hcutoff : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : M_src)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
              Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (j : ℤ) * degZ + degSrc c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        wtTgt (π c) < ((N + 1 : ℕ) : ℝ) →
        ν c < (M : ℤ) →
        wtSrc c < ((K + 1 : ℕ) : ℝ))
    (f : { f : src.algebra ⟶ tgt.algebra // Function.Injective f })
    (hf : f = coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc
      wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff)
    (y : src.algebra)
    (hy : ∀ (w : ℤ) (n : ℕ), ∃ z,
      (∀ c, π c = 0 → coneTensorCoefficient (S := Polynomial R) d c (0, ∅) z = 0) ∧
      (src.quotData.quotientTower w).limπ n (degreewiseCompletionComponent src.quotData
          ((eqToIso src.algebra_eq).toAlgEquiv y) w) =
        (src.quotData.quotientTower w).limπ n (degreewiseCompletionComponent src.quotData
          (degreewiseCompletionCanonicalMap src.quotData z) w)) :
    coneBulkZeroRestriction tgt ((eqToIso tgt.algebra_eq).toAlgEquiv (f.1.hom y)) = 0 := by
  subst hf
  exact coneToLaurentEmbedding_zeroRestriction R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff y hy

set_option cleanup.letToHave false in
/-- The restriction to `Q = b = 0` of the image of `y` under the base-cone coefficient embedding
vanishes if at every level `y` is represented by cone tensors with no coefficient at a curve class
killed by the substitution. -/
theorem blowupLatticeEmbeds_zeroRestriction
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
      (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) d)
    (y : srcX.algebra)
    (hy : ∀ (w : ℤ) (n : ℕ), ∃ z,
      (∀ c : CX, (blowupSubstitutionCoordinates A s).1 c.1 = 0 →
        coneTensorCoefficient (S := Polynomial R) d c (0, ∅) z = 0) ∧
      (srcX.quotData.quotientTower w).limπ n (degreewiseCompletionComponent srcX.quotData
          ((eqToIso srcX.algebra_eq).toAlgEquiv y) w) =
        (srcX.quotData.quotientTower w).limπ n (degreewiseCompletionComponent srcX.quotData
          (degreewiseCompletionCanonicalMap srcX.quotData z) w)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra R laur.1 := laur.2.2.1
    coneBulkZeroRestriction (@coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d)
      ((eqToIso (@coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d).algebra_eq).toAlgEquiv
        ((blowupLatticeEmbeds R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA hdeg_compat
          hdeg_g1 hdeg_g2 eQW heQW_pos heQW_nonneg hfin_QW d CX hCX CXtilde hCXtilde φX φXtilde
          laur GPoly hGPoly srcX srcXtilde).1.1.hom y)) = 0 := by
  obtain ⟨π, ν, hker, hinj, hdeg, hcut, h⟩ := blowupLatticeEmbeds_exists_projection
    R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA hdeg_compat
          hdeg_g1 hdeg_g2 eQW heQW_pos heQW_nonneg hfin_QW d CX hCX CXtilde hCXtilde φX φXtilde
          laur GPoly hGPoly srcX srcXtilde
  have hy' : ∀ (w : ℤ) (n : ℕ), ∃ z,
      (∀ c : CX, π c = 0 → coneTensorCoefficient (S := Polynomial R) d c (0, ∅) z = 0) ∧
      (srcX.quotData.quotientTower w).limπ n (degreewiseCompletionComponent srcX.quotData
          ((eqToIso srcX.algebra_eq).toAlgEquiv y) w) =
        (srcX.quotData.quotientTower w).limπ n (degreewiseCompletionComponent srcX.quotData
          (degreewiseCompletionCanonicalMap srcX.quotData z) w) := fun w n => by
    obtain ⟨z, hz, hz'⟩ := hy w n
    exact ⟨z, fun c hc => hz c (hker c hc), hz'⟩
  have H := @zeroRestriction_eq_zero_of_eq_coneToLaurentEmbedding R inferInstance 2 (by omega) degA hdegA
    laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2 d GPoly hGPoly
    CX inferInstance (degL.comp CX.subtype) (φX.comp CX.subtype)
    QW inferInstance (degL.comp QW.subtype) eQW srcX (@coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
        QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d)
    hfin_QW π ν hinj hdeg hcut
  have H3 := H _ h y hy'
  refine Eq.trans ?_ H3
  apply congrArg
  apply congrArg
  apply congrArg
  rfl

end HodgeAtoms
