module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public noncomputable section

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits

/-- In an abelian category, a cochain complex concentrated in degrees `-1` and `0`
with vanishing homology in degree `-1` and degree `0` homology isomorphic to `V`
admits a short exact sequence `E⁻¹ → E⁰ → V`. -/
theorem qrrTwoTermShortExact {C : Type*} [Category C] [Abelian C]
    (E : CochainComplex C ℤ) (h1 : E.IsStrictlyGE (-1)) (h0 : E.IsStrictlyLE 0)
    (hz : IsZero (E.homology (-1))) (V : C) (e : E.homology 0 ≅ V) :
    ∃ (p : E.X 0 ⟶ V) (w : E.d (-1) 0 ≫ p = 0), (ShortComplex.mk _ _ w).ShortExact := by
  haveI : E.IsStrictlyGE (-1) := h1
  haveI : E.IsStrictlyLE 0 := h0
  have hz2 : IsZero (E.X (-2)) :=
    CochainComplex.isZero_of_isStrictlyGE E (-1) (-2) (by norm_num)
  have hz1 : IsZero (E.X 1) :=
    CochainComplex.isZero_of_isStrictlyLE E 0 1 (by norm_num)
  have hrel1 : (ComplexShape.up ℤ).Rel (-1) 0 := by norm_num [ComplexShape.up]
  have hrel2 : (ComplexShape.up ℤ).Rel (-2) (-1) := by norm_num [ComplexShape.up]
  have hrel3 : (ComplexShape.up ℤ).Rel 0 1 := by norm_num [ComplexShape.up]
  have hprev1 : (ComplexShape.up ℤ).prev (-1) = -2 := (ComplexShape.up ℤ).prev_eq' hrel2
  have hnext1 : (ComplexShape.up ℤ).next (-1) = 0 := (ComplexShape.up ℤ).next_eq' hrel1
  have hprev0 : (ComplexShape.up ℤ).prev 0 = -1 := (ComplexShape.up ℤ).prev_eq' hrel1
  have hnext0 : (ComplexShape.up ℤ).next 0 = 1 := (ComplexShape.up ℤ).next_eq' hrel3
  have hex : (E.sc (-1)).Exact :=
    (ShortComplex.exact_iff_isZero_homology (E.sc (-1))).2 hz
  have hf0 : (E.sc (-1)).f = 0 := by
    change E.d ((ComplexShape.up ℤ).prev (-1)) (-1) = 0
    rw [hprev1]
    exact hz2.eq_zero_of_src _
  have hmono : Mono (E.d (-1) 0) := by
    have h := (ShortComplex.exact_iff_mono (E.sc (-1)) hf0).1 hex
    change Mono (E.d (-1) ((ComplexShape.up ℤ).next (-1))) at h
    rwa [hnext1] at h
  have hg0 : (E.sc 0).g = 0 := by
    change E.d 0 ((ComplexShape.up ℤ).next 0) = 0
    rw [hnext0]
    exact hz1.eq_zero_of_tgt _
  haveI : IsIso (E.iCycles 0) := ShortComplex.isIso_iCycles (E.sc 0) hg0
  have hcomp : E.toCycles (-1) 0 ≫ E.iCycles 0 = E.d (-1) 0 := by
    simp [HomologicalComplex.toCycles]
  have hw : E.d (-1) 0 ≫ (inv (E.iCycles 0) ≫ E.homologyπ 0 ≫ e.hom) = 0 := by
    calc E.d (-1) 0 ≫ (inv (E.iCycles 0) ≫ E.homologyπ 0 ≫ e.hom)
        = E.toCycles (-1) 0 ≫ E.homologyπ 0 ≫ e.hom := by
          rw [← hcomp, Category.assoc, IsIso.hom_inv_id_assoc]
      _ = 0 := by
          rw [← Category.assoc, E.toCycles_comp_homologyπ (-1) 0, Limits.zero_comp]
  haveI : Epi (E.homologyπ 0) := inferInstance
  have hc := E.homologyIsCokernel (-1) 0 hprev0
  have hcol : IsColimit (CokernelCofork.ofπ (inv (E.iCycles 0) ≫ E.homologyπ 0 ≫ e.hom) hw) :=
    IsCokernel.ofIso (E.toCycles (-1) 0) hc _ (Iso.refl _) (asIso (E.iCycles 0)) e
      (by simp [hcomp]) (by simp)
  have hepi : Epi (inv (E.iCycles 0) ≫ E.homologyπ 0 ≫ e.hom) := by infer_instance
  refine ⟨inv (E.iCycles 0) ≫ E.homologyπ 0 ≫ e.hom, hw, ?_⟩
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ hw) hcol) hmono hepi

end HodgeAtoms
