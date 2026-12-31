module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_select
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For a triangle carrying a weight difference and chosen weight retracts on the last
two vertices, construct a retract on the first for the squared difference. The restricted
triangle has the actual restricted arrows, including the first comparison on the chosen part. -/
theorem bigJFixed_spectral_triangle {A B Z X Y : C} {a : A ⟶ B} {b : B ⟶ Z}
    {δ : Z ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk a b δ ∈ distTriang C)
    (x : A ⟶ A) (d : B ⟶ B) (e : Z ⟶ Z)
    (ha : x ≫ a = a ≫ d) (hb : d ≫ b = b ≫ e) (hc : e ≫ δ = δ ≫ x⟦(1 : ℤ)⟧')
    (P : Retract X B) (Q : Retract Y Z)
    (hP : bigJFixed_spectral_retract d P) (hQ : bigJFixed_spectral_retract e Q) :
    ∃ (W : C) (M : Retract W A) (w : Y ⟶ W⟦(1 : ℤ)⟧),
      bigJFixed_spectral_retract (x ≫ x) M ∧ M.i ≫ a = (M.i ≫ a ≫ P.r) ≫ P.i ∧
      Triangle.mk (M.i ≫ a ≫ P.r) (P.i ≫ b ≫ Q.r) w ∈ distTriang C := by
  obtain ⟨hi,hr,ip⟩ := (bigJFixed_spectral_retract_iff ..).mp hP
  obtain ⟨hj,hs,iq⟩ := (bigJFixed_spectral_retract_iff ..).mp hQ
  have hproj := bigJFixed_projector_compatibility P Q d e hi hr hj hs ip iq b hb
  obtain ⟨W,u,w,hw,f,p,hf,hg,hp,hq⟩ := bigJFixed_triangle_lift h P Q hproj
  let t := Triangle.homMk (Triangle.mk a b δ) (Triangle.mk a b δ) x d e ha.symm hb.symm hc.symm
  obtain ⟨R,ri,_,_,_,hR⟩ := bigJFixed_triangle_select hw h t f p P Q hf hg hp hq hP hQ
  let M : Retract W A := ⟨R.i.hom₁, R.r.hom₁, congrArg TriangleMorphism.hom₁ R.retract⟩
  have hm : M.i ≫ a = u ≫ P.i := by
    rw [← ri]
    exact R.i.comm₁.symm
  have h₁ : M.i ≫ a ≫ P.r = u := by
    rw [← Category.assoc, hm, Category.assoc, P.retract, Category.comp_id]
  refine ⟨W,M,w,?_,by rw [h₁, hm],by rw [h₁]; exact hw⟩
  obtain ⟨i,r,s⟩ := (bigJFixed_spectral_retract_iff ..).mp hR
  refine (bigJFixed_spectral_retract_iff ..).mpr ⟨congrArg TriangleMorphism.hom₁ i,
    congrArg TriangleMorphism.hom₁ r, ?_⟩
  exact (inferInstance : IsIso ((t ≫ t) + R.r ≫ R.i).hom₁)

end HodgeAtoms.Stack
