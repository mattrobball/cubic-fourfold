module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_binary

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
open scoped Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- An endpoint and a finite tuple of evaluations into varying targets admit a simultaneous
smooth projective target with a smooth proper endpoint projection of constant relative dimension. -/
theorem bigJFixed_eval_family (F : SmoothProjectiveComplexVariety) (k : ℕ)
    (Z : Fin k → SmoothProjectiveComplexVariety)
    {X : StackOver S} (c : StackOver.Hom X (schemeOverStack F.over))
    (f : ∀ i, StackOver.Hom X (schemeOverStack (Z i).over)) :
    ∃ (L : SmoothProjectiveComplexVariety) (D : ℕ) (a : L.over ⟶ F.over)
      (p : ∀ i, L.over ⟶ (Z i).over) (g : StackOver.Hom X (schemeOverStack L.over)),
      Flat a.left ∧ (∃ l, SmoothOfRelativeDimension l a.left) ∧ IsProper a.left ∧ SmoothOfRelativeDimension D L.over.hom ∧
      ∀ V z, (pt(g,V).obj z).down.as ≫ a.left = (pt(c,V).obj z).down.as ∧
        ∀ i, (pt(g,V).obj z).down.as ≫ (p i).left = (pt(f i,V).obj z).down.as := by
  induction k with
  | zero =>
    refine ⟨F,TopologicalSpace.dim F.over.left,𝟙 _,fun i => Fin.elim0 i,c,?_,⟨0,?_⟩,?_,inferInstance,
      fun V z => ⟨Category.comp_id _,fun i => Fin.elim0 i⟩⟩
    · change Flat (𝟙 F.over.left)
      infer_instance
    · change SmoothOfRelativeDimension 0 (𝟙 F.over.left)
      infer_instance
    · change IsProper (𝟙 F.over.left)
      infer_instance
  | succ k ih =>
    obtain ⟨L,D,a,p,g,ha,⟨l,hl⟩,hp,_,hg⟩ := ih (fun i => Z i.succ) (fun i => f i.succ)
    obtain ⟨R,b,s,h,hb,hr,sq,hd,hh⟩ :=
      bigJFixed_eval_binary L (Z 0) (m := TopologicalSpace.dim (Z 0).over.left) g (f 0)
    have hs : SmoothOfRelativeDimension (TopologicalSpace.dim (Z 0).over.left) b.left :=
      (smoothOfRelativeDimension_isStableUnderBaseChange
        (n := TopologicalSpace.dim (Z 0).over.left)).of_isPullback sq.flip inferInstance
    refine ⟨R,_,b ≫ a,Fin.cons (α := fun i => R.over ⟶ (Z i).over) s (fun i => b ≫ p i),h,?_,⟨_,smoothOfRelativeDimension_comp (TopologicalSpace.dim (Z 0).over.left) l b.left a.left⟩,?_,hd,fun V z => ⟨?_,?_⟩⟩
    · change Flat (b.left ≫ a.left)
      infer_instance
    · change IsProper (b.left ≫ a.left)
      infer_instance
    · erw [Over.comp_left,← Category.assoc,(hh V z).1,(hg V z).1]
    · intro i
      cases i using Fin.cases with
      | zero => exact (hh V z).2
      | succ i =>
        erw [Fin.cons_succ,Over.comp_left,← Category.assoc,(hh V z).1,(hg V z).2 i]
end HodgeAtoms
