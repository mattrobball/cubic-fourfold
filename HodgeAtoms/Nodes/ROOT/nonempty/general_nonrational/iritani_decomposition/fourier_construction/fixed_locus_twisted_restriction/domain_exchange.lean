module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_complement
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D T M : C}

/-- Transport the moving complement when the comparison of the two fixed
summands is invertible. The new splitting uses the prescribed projector. -/
theorem bigJFixed_domain_exchange (P : Retract D T) (j : D ⊞ M ≅ T)
    (h : IsIso (biprod.inl ≫ j.hom ≫ P.r)) :
    ∃ k : D ⊞ M ≅ T, biprod.inl ≫ k.hom = P.i ∧ k.inv ≫ biprod.fst = P.r := by
  obtain ⟨M',k,hi,hr,_⟩ := bigJFixed_domain_complement P (𝟙 _ - P.r ≫ P.i)
    (by simp [Preadditive.comp_sub]) (by simp [Preadditive.sub_comp])
    (by rw [sub_add_cancel]; infer_instance)
  let u := j ≪≫ k.symm
  have : IsIso (biprod.inl ≫ u.hom ≫ biprod.fst) := by
    simpa only [u,Iso.trans_hom,Iso.symm_hom,Category.assoc,hr] using h
  let a := Biprod.isoElim u
  refine ⟨biprod.mapIso (Iso.refl _) a ≪≫ k,?_,?_⟩
  · simp [hi]
  · simp [hr]

/-- For the cotangent triangle, lift the moving summand belonging to the
given arm presentation even when the normalized projector was chosen
independently. The boundary is invariant and hence kills this complement. -/
theorem bigJFixed_moving_lift (P : Retract D T) (j : D ⊞ M ≅ T)
    (h : IsIso (biprod.inl ≫ j.hom ≫ P.r))
    {X Y : C} {p : X ⟶ Y} {q : Y ⟶ T} {d : T ⟶ X⟦(1 : ℤ)⟧}
    (lower : Triangle.mk p q d ∈ distTriang C)
    (t : T ⟶ T) (hr : t ≫ P.r = 0) (hu : IsIso (t + P.r ≫ P.i))
    (hd : t ≫ d = 0) :
    ∃ (k : D ⊞ M ≅ T) (w : M ⟶ Y), biprod.inl ≫ k.hom = P.i ∧
      k.inv ≫ biprod.fst = P.r ∧ w ≫ q = biprod.inr ≫ k.hom := by
  obtain ⟨k,hi,hk⟩ := bigJFixed_domain_exchange P j h
  have factor : P.r ≫ P.i ≫ d = d := by
    apply (cancel_epi (t + P.r ≫ P.i)).mp
    simp only [Preadditive.add_comp, Category.assoc, hd, reassoc_of% hr, zero_comp, zero_add, P.retract_assoc]
  have hz : (biprod.inr ≫ k.hom) ≫ d = 0 := by
    rw [← factor,← hk]
    simp
  obtain ⟨w,hw⟩ := Triangle.coyoneda_exact₃ _ lower _ hz
  exact ⟨k,w,hi,hk,hw.symm⟩

end HodgeAtoms.Stack
