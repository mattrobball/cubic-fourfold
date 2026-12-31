module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_path

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
open HodgeAtoms.BigJAssembly

variable {C : Type*} [Category* C] [Preadditive C]
variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- On the domain term of a transitivity triangle, any map killed by the
transitivity arrow is fixed by the domain operator if the boundary is fixed. -/
theorem bigJFixed_boundary_fixed
    {A B S T : C} {f : A ⟶ B} {b : B ⟶ S} {m : S ⟶ A⟦(1 : ℤ)⟧}
    (U : Triangle.mk f b m ∈ distTriang C) {u : S ⟶ S} (hm : u ≫ m = m)
    (e : S ⟶ T) (he : b ≫ e = 0) : u ≫ e = e := by
  obtain ⟨r,hr⟩ := Triangle.yoneda_exact₃ _ U e he
  change e = m ≫ r at hr
  rw [hr,← Category.assoc,hm]

/-- The difference between the induced operator on the cut domains and
their diagonal action is fixed on the source by both actions. In particular
its square vanishes, even when the induced operator mixes summands. -/
theorem bigJFixed_path_error
    {A B S T : C} {f : A ⟶ B} {b : B ⟶ S} {m : S ⟶ A⟦(1 : ℤ)⟧}
    (U : Triangle.mk f b m ∈ distTriang C) {u : S ⟶ S} (hm : u ≫ m = m)
    (d : S ⟶ T) (cancel : ∀ k : T ⟶ T, d ≫ k = 0 → k = 0)
    (t y : T ⟶ T) (hd : u ≫ d = d ≫ t)
    (hb : b ≫ d ≫ (t - y) = 0)
    {ι : Type*} (X : ι → C) (j : ∀ i, X i ⟶ T)
    (ext : ∀ p q : T ⟶ T, (∀ i, j i ≫ p = j i ≫ q) → p = q)
    (comp : ∀ i, ∃ (A' B' : C) (f' : A' ⟶ B') (b' : B' ⟶ X i)
      (m' : X i ⟶ A'⟦(1 : ℤ)⟧) (y' : X i ⟶ X i),
      Triangle.mk f' b' m' ∈ distTriang C ∧ y' ≫ m' = m' ∧ j i ≫ y = y' ≫ j i ∧
      b' ≫ j i ≫ (t - y) = 0) :
    t ≫ (t - y) = t - y ∧ y ≫ (t - y) = t - y ∧ (t - y) ≫ (t - y) = 0 := by
  have ht : t ≫ (t - y) = t - y := by
    apply sub_eq_zero.mp
    apply cancel
    rw [Preadditive.comp_sub,← Category.assoc d t,← hd,Category.assoc]
    exact sub_eq_zero.mpr (bigJFixed_boundary_fixed U hm _ hb)
  have hy : y ≫ (t - y) = t - y := by
    apply ext
    intro i
    obtain ⟨A',B',f',b',m',y',tri,hm',hj,hb'⟩ := comp i
    rw [← Category.assoc,hj,Category.assoc]
    exact bigJFixed_boundary_fixed tri hm' _ hb'
  exact ⟨ht,hy,by rw [Preadditive.sub_comp,ht,hy,sub_self]⟩

end HodgeAtoms.Stack
