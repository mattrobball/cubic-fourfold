module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_x_cone_substitution_cutoff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_xtilde_cone_substitution_cutoff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_properties
public import Mathlib.Algebra.Group.Nat.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- The injective coefficient embedding of the base-cone completion into the Laurent target. -/
noncomputable def blowupLatticeEmbedX
    {A : Type} [AddCommGroup A]
    (R : Type) [CommRing R]
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW_coord2 : ∀ q ∈ QW, q.2 2 = 0)
    (hfib : (0, ![1, -1, 0]) ∈ QW ∧ (0, ![0, 1, 0]) ∈ QW)
    (degL : (A × (Fin 3 → ℤ)) →+ ℤ)
    (s : ℕ) (hs_pos : 0 < (s : ℤ)) (degA : ℤ) (hdegA : degA < 0)
    (hdeg_compat : ∀ v : A × (Fin 3 → ℤ),
      degL ((blowupSubstitutionCoordinates A s).1 v) +
        (blowupSubstitutionCoordinates A s).2 v * degA = degL v)
    (eQW : QW →+ ℝ)
    (heQW_pos : ∀ q : QW, q ≠ 0 → 0 < eQW q)
    (heQW_nonneg : ∀ q : QW, 0 ≤ eQW q)
    (hfin_QW : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
    (d : {a : ℕ // 0 < a} → ℕ)
    (CX : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hCX : CX = QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])})
    (φX : (A × (Fin 3 → ℤ)) →+ ℝ)
    (laur : LaurentGradedCompletionData R 2 degA)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ (w : ℤ) (p : Polynomial R),
      p ∈ GPoly w ↔ ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w)
    (srcX : ConeBulkCompletionData R (Polynomial R) GPoly CX
      (degL.comp CX.subtype) (φX.comp CX.subtype) d) :
  let tgtA := @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
    laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
    QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d
  { f : srcX.algebra ⟶ tgtA.algebra // Function.Injective f } :=
  -- Substitution S = y / 𝔮 = y a^𝔰 sends (d, k, l, m) ↦ (d, k, l + m, 0) · a^{𝔰 m}
  let πC : CX →+ QW :=
    { toFun := fun c => ⟨(blowupSubstitutionCoordinates A s).1 c.1,
        (blowupSubstitutionProperties s hs_pos QW hQW_coord2 hfib.1 hfib.2).2.1 c.1 (hCX ▸ c.2)⟩
      map_zero' := Subtype.ext (map_zero (blowupSubstitutionCoordinates A s).1)
      map_add' := fun a b => Subtype.ext
        (map_add (blowupSubstitutionCoordinates A s).1 a.1 b.1) }
  let νC : CX →+ ℤ := (blowupSubstitutionCoordinates A s).2.comp CX.subtype
  let hcut : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : CX)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
              Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (j : ℤ) * 2 + (degL.comp CX.subtype) c +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        eQW (πC c) < ((N + 1 : ℕ) : ℝ) →
        νC c < (M : ℤ) →
        (φX.comp CX.subtype) c < ((K + 1 : ℕ) : ℝ) := by
    intro w N M
    have he1_ne : (⟨(0, ![1, -1, 0]), hfib.1⟩ : QW) ≠ 0 := by
      intro h0
      have hval := congrArg (fun q : QW => q.1.2 0) h0
      simp at hval
    have hπ_CX := (blowupSubstitutionProperties s hs_pos QW hQW_coord2 hfib.1 hfib.2).2.1
    obtain ⟨K, hK⟩ := cxConeSubstitutionCutoff QW hQW_coord2 hfib.1 eQW heQW_nonneg
      (heQW_pos _ he1_ne) hfin_QW φX s hs_pos N M
    exact ⟨K, fun _ c _ _ _ hwt hν => hK c.1 (hCX ▸ c.2) (hπ_CX c.1 (hCX ▸ c.2)) hwt hν⟩
  @coneToLaurentEmbedding R inferInstance 2 (by omega) degA hdegA laur.1 laur.2.1 laur.2.2.1
    laur.2.2.2.1 laur.2.2.2.2 d GPoly hGPoly
    CX inferInstance (degL.comp CX.subtype) (φX.comp CX.subtype)
    QW inferInstance (degL.comp QW.subtype) eQW srcX
    (@coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d)
    hfin_QW πC νC
    (fun a b h => Subtype.ext
      ((blowupSubstitutionProperties s hs_pos QW hQW_coord2 hfib.1 hfib.2).1
        (congrArg (fun pair : QW × ℤ => (pair.1.1, pair.2)) h)))
    (fun c => hdeg_compat c.1) hcut

/-- The injective coefficient embedding of the exceptional-cone completion into the Laurent
target. -/
noncomputable def blowupLatticeEmbedXtilde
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
    (srcXtilde : ConeBulkCompletionData R (Polynomial R) GPoly CXtilde
      (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype) d) :
  let tgtA := @coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
    laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
    QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d
  { f : srcXtilde.algebra ⟶ tgtA.algebra // Function.Injective f } :=
  let πC : CXtilde →+ QW :=
    { toFun := fun c => ⟨(blowupSubstitutionCoordinates A s).1 c.1,
        (blowupSubstitutionProperties s hs_pos QW hQW_coord2 hfib.1 hfib.2).2.2 c.1
          (hCXtilde ▸ c.2)⟩
      map_zero' := Subtype.ext (map_zero (blowupSubstitutionCoordinates A s).1)
      map_add' := fun a b => Subtype.ext
        (map_add (blowupSubstitutionCoordinates A s).1 a.1 b.1) }
  let νC : CXtilde →+ ℤ := (blowupSubstitutionCoordinates A s).2.comp CXtilde.subtype
  let hcut : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : CXtilde)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
              Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (j : ℤ) * 2 + (degL.comp CXtilde.subtype) c +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        eQW (πC c) < ((N + 1 : ℕ) : ℝ) →
        νC c < (M : ℤ) →
        (φXtilde.comp CXtilde.subtype) c < ((K + 1 : ℕ) : ℝ) := by
    intro w N _
    have he2_ne : (⟨(0, ![0, 1, 0]), hfib.2⟩ : QW) ≠ 0 := by
      intro h0
      have hval := congrArg (fun q : QW => q.1.2 1) h0
      simp at hval
    have hπ_CXtilde := (blowupSubstitutionProperties s hs_pos QW hQW_coord2 hfib.1 hfib.2).2.2
    obtain ⟨K, hK⟩ := cxTildeConeSubstitutionCutoff QW hQW_coord2 hfib.2 eQW heQW_nonneg
      (heQW_pos _ he2_ne) hfin_QW degL r hr hdeg_g1 hdeg_g2 φXtilde d w N
    exact ⟨K, fun j c mb hdeg hmb hwt _ =>
      hK j c.1 mb (hCXtilde ▸ c.2) (hπ_CXtilde c.1 (hCXtilde ▸ c.2)) hdeg hmb hwt⟩
  @coneToLaurentEmbedding R inferInstance 2 (by omega) degA hdegA laur.1 laur.2.1 laur.2.2.1
    laur.2.2.2.1 laur.2.2.2.2 d GPoly hGPoly
    CXtilde inferInstance (degL.comp CXtilde.subtype) (φXtilde.comp CXtilde.subtype)
    QW inferInstance (degL.comp QW.subtype) eQW srcXtilde
    (@coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      QW inferInstance (degL.comp QW.subtype) eQW heQW_nonneg d)
    hfin_QW πC νC
    (fun a b h => Subtype.ext
      ((blowupSubstitutionProperties s hs_pos QW hQW_coord2 hfib.1 hfib.2).1
        (congrArg (fun pair : QW × ℤ => (pair.1.1, pair.2)) h)))
    (fun c => hdeg_compat c.1) hcut

end HodgeAtoms.BlowupCoefficientRings
