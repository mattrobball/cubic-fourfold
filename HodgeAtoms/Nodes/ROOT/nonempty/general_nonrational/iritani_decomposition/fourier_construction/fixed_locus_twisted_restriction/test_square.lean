module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Limits

/-- Two isomorphisms of arrows determine a comparison on their products, respecting both projections. -/
theorem bigJFixed_test_square {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A B D E A' B' D' E' P Q P' Q' : C}
    {a : A ⟶ B} {b : D ⟶ E} {a' : A' ⟶ B'} {b' : D' ⟶ E'}
    (f : P ⟶ Q) (g : P' ⟶ Q')
    (i : P ⟶ A) (j : P ⟶ D) (k : Q ⟶ B) (l : Q ⟶ E)
    (i' : P' ⟶ A') (j' : P' ⟶ D') (k' : Q' ⟶ B') (l' : Q' ⟶ E')
    (hi : IsIso (biprod.lift i j)) (hk : IsIso (biprod.lift k l))
    (hi' : IsIso (biprod.lift i' j')) (hk' : IsIso (biprod.lift k' l'))
    (u : A ≅ A') (v : D ≅ D') (w : B ≅ B') (z : E ≅ E')
    (hf : f ≫ k = i ≫ a) (hf₂ : f ≫ l = j ≫ b)
    (hg : g ≫ k' = i' ≫ a') (hg₂ : g ≫ l' = j' ≫ b')
    (ha : a ≫ w.hom = u.hom ≫ a') (hb : b ≫ z.hom = v.hom ≫ b') :
    ∃ (s : P ≅ P') (t : Q ≅ Q'), f ≫ t.hom = s.hom ≫ g ∧
      k ≫ w.hom = t.hom ≫ k' ∧ l ≫ z.hom = t.hom ≫ l' := by
  have pair {R S T U V W : C} (p : R ⟶ S) (q : R ⟶ T) (m : U ⟶ V) (n : U ⟶ W)
      (hp : IsIso (biprod.lift p q)) (hm : IsIso (biprod.lift m n)) (x : S ≅ V) (y : T ≅ W) :
      ∃ e : R ≅ U, p ≫ x.hom = e.hom ≫ m ∧ q ≫ y.hom = e.hom ≫ n := by
    let e := asIso (biprod.lift p q) ≪≫ biprod.mapIso x y ≪≫ (asIso (biprod.lift m n)).symm
    have h : e.hom ≫ biprod.lift m n = biprod.lift p q ≫ biprod.map x.hom y.hom := by
      simp [e]
    exact ⟨e, by simpa using (congrArg (· ≫ biprod.fst) h).symm,
      by simpa using (congrArg (· ≫ biprod.snd) h).symm⟩
  obtain ⟨s,hs,hs₂⟩ := pair i j i' j' hi hi' u v
  obtain ⟨t,ht,ht₂⟩ := pair k l k' l' hk hk' w z
  refine ⟨s,t,?_,ht,ht₂⟩
  apply (cancel_mono (biprod.lift k' l')).mp
  apply biprod.hom_ext
  · simp only [Category.assoc,biprod.lift_fst,← ht,hg,reassoc_of% hf,ha,reassoc_of% hs]
  · simp only [Category.assoc,biprod.lift_snd,← ht₂,hg₂,reassoc_of% hf₂,hb,reassoc_of% hs₂]

end HodgeAtoms
