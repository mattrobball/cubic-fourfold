module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complement_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D T M : C}

/-- The moving complement of a compatible cone can be used in any
other completion of the same first arrow with the same projectors. -/
theorem bigJFixed_cone_exchange {A B U V D' T' : C} {a : U ⟶ V}
    {b : V ⟶ T} {d : T ⟶ U⟦(1 : ℤ)⟧} {b' : V ⟶ T'} {d' : T' ⟶ U⟦(1 : ℤ)⟧}
    (h : Triangle.mk a b d ∈ distTriang C) (h' : Triangle.mk a b' d' ∈ distTriang C)
    (P : Retract A U) (L : Retract B V) (N : Retract D T) (R : Retract D' T')
    (ha : a ≫ L.r ≫ L.i = P.r ≫ P.i ≫ a)
    (hb : b ≫ N.r ≫ N.i = L.r ≫ L.i ≫ b)
    (hd : d ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ d)
    (hb' : b' ≫ R.r ≫ R.i = L.r ≫ L.i ≫ b')
    (hd' : d' ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = R.r ≫ R.i ≫ d')
    (j : D ⊞ M ≅ T) (hj : biprod.inl ≫ j.hom = N.i) :
    ∃ k : D' ⊞ M ≅ T', biprod.inl ≫ k.hom = R.i ∧ k.inv ≫ biprod.fst = R.r := by
  obtain ⟨u,hu,hv⟩ := complete_distinguished_triangle_morphism _ _ h h' (𝟙 U) (𝟙 V)
    (by change a ≫ 𝟙 _ = 𝟙 _ ≫ a; simp)
  have iu : IsIso u := isIso₃_of_isIso₁₂ (Triangle.homMk _ _ (𝟙 U) (𝟙 V) u
    (by change a ≫ 𝟙 _ = 𝟙 _ ≫ a; simp) hu hv) h h' (IsIso.id _) (IsIso.id _)
  change b ≫ u = 𝟙 V ≫ b' at hu
  change d ≫ (𝟙 U)⟦(1 : ℤ)⟧' = u ≫ d' at hv
  simp only [CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp] at hu hv
  have left := bigJFixed_retract_triangle h P L N ha hb hd
  have right := bigJFixed_retract_triangle h' P L R ha hb' hd'
  refine bigJFixed_complement_change (j ≪≫ asIso u) R ?_
  rw [Iso.trans_hom,asIso_hom,← Category.assoc,← Category.assoc,hj,Category.assoc]
  refine isIso₃_of_isIso₁₂ (Triangle.homMk
    (Triangle.mk (P.i ≫ a ≫ L.r) (L.i ≫ b ≫ N.r) (N.i ≫ d ≫ P.r⟦(1 : ℤ)⟧'))
    (Triangle.mk (P.i ≫ a ≫ L.r) (L.i ≫ b' ≫ R.r) (R.i ≫ d' ≫ P.r⟦(1 : ℤ)⟧'))
    (𝟙 A) (𝟙 B) (N.i ≫ u ≫ R.r) ?_ ?_ ?_)
    left right (IsIso.id _) (IsIso.id _)
  · simp
  · change (L.i ≫ b ≫ N.r) ≫ N.i ≫ u ≫ R.r = 𝟙 B ≫ L.i ≫ b' ≫ R.r
    have eq : (L.i ≫ b ≫ N.r) ≫ N.i = L.i ≫ b := by
      rw [Category.assoc,Category.assoc,hb,L.retract_assoc]
    rw [← Category.assoc,eq,Category.id_comp,Category.assoc,← Category.assoc b,hu]
  · have hr : d' ≫ P.r⟦(1 : ℤ)⟧' = R.r ≫ R.i ≫ d' ≫ P.r⟦(1 : ℤ)⟧' := by
      rw [← Category.assoc R.i,← Category.assoc,← hd',Category.assoc,Category.assoc,
        ← Functor.map_comp,P.retract,CategoryTheory.Functor.map_id,Category.comp_id]
    change (N.i ≫ d ≫ P.r⟦(1 : ℤ)⟧') ≫ (𝟙 A)⟦(1 : ℤ)⟧' =
      (N.i ≫ u ≫ R.r) ≫ R.i ≫ d' ≫ P.r⟦(1 : ℤ)⟧'
    rw [CategoryTheory.Functor.map_id,Category.comp_id,Category.assoc,Category.assoc,
      ← hr,← Category.assoc u,← hv]

end HodgeAtoms.Stack
