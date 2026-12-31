module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.quotient_matching.api

public section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The cone-to-Laurent embedding is the map of degreewise completions induced by degreewise maps
whose level-zero coefficients at the zero curve class are those of the curve substitution. -/
theorem coneToLaurentEmbedding_exists_degreewise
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
        wtSrc c < ((K + 1 : ℕ) : ℝ)) :
    ∃ (f : ∀ w : ℤ, (src.quotData.quotientTower w).lim →ₗ[R]
        (tgt.quotData.quotientTower w).lim)
      (hscalar : ∀ c : R, f 0 (src.quotData.scalarSequence c) = tgt.quotData.scalarSequence c)
      (hmul : ∀ (u v : ℤ) (x : (src.quotData.quotientTower u).lim)
        (y : (src.quotData.quotientTower v).lim),
        f (u + v) (src.quotData.coordinatewiseProduct u v x y) =
          tgt.quotData.coordinatewiseProduct u v (f u x) (f v y)),
      (∀ (w : ℤ) (j : ℕ) (k : ℤ),
        quotientTowerCoefficientMatches src.quotData tgt.quotData w (f w) 0
          (fun a : src.grading w =>
            ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d (0 : M_tgt) (0, ∅)
              (coneToLaurentPolyMap R π ν _ a.1)).coeff k).coeff j)
          (fun b : tgt.grading w =>
            laur.1.2.2 j k (coneTensorCoefficient (S := S) d (0 : M_tgt) (0, ∅) b.1))) ∧
      ∀ y : src.algebra,
        (eqToIso tgt.algebra_eq).toAlgEquiv
          ((coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc
            wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff).1.hom y) =
          (degreewiseCompletionAlgHom src.quotData tgt.quotData f hscalar hmul).hom
            ((eqToIso src.algebra_eq).toAlgEquiv y) := by
  classical
  have hext := coneToLaurentExtension R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
    M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hdeg hcutoff
  have hspec := Classical.choose_spec hext
  refine ⟨Classical.choose hext, hspec.1, hspec.2.1, fun w j k =>
    hspec.2.2 w 0 j k (0 : M_tgt) (0, ∅) (by simp)
      ⟨fun a => ⟨fun _ => by simp, fun _ => by simp⟩, by simp⟩, fun y => ?_⟩
  have gen : ∀ (s : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
      (t : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d) (y : s.algebra),
      (eqToIso t.algebra_eq).toAlgEquiv
        ((coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc
          wtSrc M_tgt degTgt wtTgt s t hfin_tgt π ν hinj hdeg hcutoff).1.hom y) =
        (degreewiseCompletionAlgHom s.quotData t.quotData
          (Classical.choose (coneToLaurentExtension R degZ hdegZ degA hdegA S GS laur d GPoly
            hGPoly M_src degSrc wtSrc M_tgt degTgt wtTgt s t hfin_tgt π ν hdeg hcutoff))
          (Classical.choose_spec (coneToLaurentExtension R degZ hdegZ degA hdegA S GS laur d
            GPoly hGPoly M_src degSrc wtSrc M_tgt degTgt wtTgt s t hfin_tgt π ν hdeg hcutoff)).1
          (Classical.choose_spec (coneToLaurentExtension R degZ hdegZ degA hdegA S GS laur d
            GPoly hGPoly M_src degSrc wtSrc M_tgt degTgt wtTgt s t hfin_tgt π ν hdeg
            hcutoff)).2.1).hom ((eqToIso s.algebra_eq).toAlgEquiv y) := by
    intro s t y
    obtain ⟨g1, J1, am1, hm1, q1, alg1, aeq1, je1, ge1⟩ := s
    obtain ⟨g2, J2, am2, hm2, q2, alg2, aeq2, je2, ge2⟩ := t
    subst aeq1
    subst aeq2
    unfold coneToLaurentEmbedding
    rfl
  exact gen src tgt y

end HodgeAtoms
