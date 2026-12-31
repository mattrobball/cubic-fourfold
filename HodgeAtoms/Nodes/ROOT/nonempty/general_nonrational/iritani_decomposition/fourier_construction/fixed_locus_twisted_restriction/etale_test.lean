module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- On a test scheme over the refined base, the base change of an étale
total-space chart maps étale to the original pulled-back family. -/
theorem bigJFixed_etale_test {C S T A D R U : Scheme.{0}}
    (p : C ⟶ S) (b : A ⟶ S) [Etale b] (g : T ⟶ C) [Etale g]
    (q : T ⟶ A) (h : g ≫ p = q ≫ b)
    (r : R ⟶ A) (d : D ⟶ C) (s : D ⟶ R) (hd : IsPullback d s p (r ≫ b))
    (u : U ⟶ T) (v : U ⟶ R) (hu : IsPullback u v q r) :
    ∃ k : U ⟶ D, Etale k ∧ k ≫ d = u ≫ g ∧ k ≫ s = v := by
  let a := pullback.lift g q h
  have ha : a ≫ pullback.fst p b = g := pullback.lift_fst _ _ _
  have hc : a ≫ pullback.snd p b = q := pullback.lift_snd _ _ _
  have : Etale (a ≫ pullback.fst p b) := ha.symm ▸ (inferInstance : Etale g)
  have : Etale a := Etale.of_comp a (pullback.fst p b)
  have he := hd.of_right' (IsPullback.of_hasPullback p b)
  rw [← hc] at hu
  have hf := hu.of_bot' he
  refine ⟨_, MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Etale) hf inferInstance, ?_, he.lift_snd _ _ _⟩
  have eq := (IsPullback.of_hasPullback p b).lift_fst d (s ≫ r) (by simpa using hd.w)
  refine (congrArg (fun z => _ ≫ z) eq.symm).trans ?_
  rw [he.lift_fst_assoc, Category.assoc, ha]

end HodgeAtoms
