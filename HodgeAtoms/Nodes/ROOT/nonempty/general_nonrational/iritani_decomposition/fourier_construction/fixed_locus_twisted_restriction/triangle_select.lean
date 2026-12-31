module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_adjust

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A pair of character summands on the last two vertices lifts to a summand of the
triangle for the squared action difference. No splitting of the first vertex is assumed. -/
theorem bigJFixed_triangle_select {L T : Triangle C} (hL : L ∈ distTriang C)
    (hT : T ∈ distTriang C) (d : T ⟶ T) (f : L ⟶ T) (p : T ⟶ L)
    (P : Retract L.obj₂ T.obj₂) (Q : Retract L.obj₃ T.obj₃)
    (hf₂ : f.hom₂ = P.i) (hf₃ : f.hom₃ = Q.i) (hp₂ : p.hom₂ = P.r) (hp₃ : p.hom₃ = Q.r)
    (hP : bigJFixed_spectral_retract d.hom₂ P) (hQ : bigJFixed_spectral_retract d.hom₃ Q) :
    ∃ R : Retract L T, R.i.hom₂ = P.i ∧ R.r.hom₂ = P.r ∧ R.i.hom₃ = Q.i ∧
      R.r.hom₃ = Q.r ∧ bigJFixed_spectral_retract (d ≫ d) R := by
  obtain ⟨hi, hr, isoP⟩ := (bigJFixed_spectral_retract_iff ..).mp hP
  obtain ⟨hj, hs, isoQ⟩ := (bigJFixed_spectral_retract_iff ..).mp hQ
  have hu : IsIso (d + p ≫ f) := by
    have h₂ : IsIso (d + p ≫ f).hom₂ := by
      rw [Triangle.add_hom₂, comp_hom₂, hp₂, hf₂]
      exact isoP
    have h₃ : IsIso (d + p ≫ f).hom₃ := by
      rw [Triangle.add_hom₃, comp_hom₃, hp₃, hf₃]
      exact isoQ
    exact Triangle.isIso_of_isIsos _ (isIso₁_of_isIso₂₃ _ hT hT h₂ h₃) h₂ h₃
  obtain ⟨i,r,ei,ej,er,es,zi,zr⟩ := bigJFixed_triangle_adjust hT d f p
    (hf₂.symm ▸ hi) (hf₃.symm ▸ hj) (hp₂.symm ▸ hr) (hp₃.symm ▸ hs) hu
  obtain ⟨R,ri,rr,rj,rs,ki,kr⟩ := bigJFixed_triangle_retract hL (d ≫ d) i r
    (by rw [ei, er, hf₂, hp₂, P.retract]) (by rw [ej, es, hf₃, hp₃, Q.retract]) zi zr
  have u := ri.trans (ei.trans hf₂)
  have v := rr.trans (er.trans hp₂)
  have w := rj.trans (ej.trans hf₃)
  have z := rs.trans (es.trans hp₃)
  refine ⟨R,u,v,w,z,(bigJFixed_spectral_retract_iff ..).mpr ⟨ki,kr,?_⟩⟩
  have h₂ : IsIso ((d ≫ d) + R.r ≫ R.i).hom₂ := by
    rw [Triangle.add_hom₂, comp_hom₂, comp_hom₂, v, u]
    exact ((bigJFixed_spectral_retract_iff ..).mp (bigJFixed_spectral_iterate hP 1)).2.2
  have h₃ : IsIso ((d ≫ d) + R.r ≫ R.i).hom₃ := by
    rw [Triangle.add_hom₃, comp_hom₃, comp_hom₃, z, w]
    exact ((bigJFixed_spectral_retract_iff ..).mp (bigJFixed_spectral_iterate hQ 1)).2.2
  exact Triangle.isIso_of_isIsos _ (isIso₁_of_isIso₂₃ _ hT hT h₂ h₃) h₂ h₃

end HodgeAtoms.Stack
