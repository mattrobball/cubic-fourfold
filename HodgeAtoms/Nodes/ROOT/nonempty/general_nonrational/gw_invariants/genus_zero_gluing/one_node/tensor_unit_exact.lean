module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.normalization_short_exact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- Transport a pullback presentation of a short exact sequence by a functor
preserving that pullback and epimorphisms, and identify all four objects by
isomorphisms. Used for tensoring the normalization sequence by a bundle. -/
theorem tensorPullbackUnitExact {C : Type*} [Category* C] [Abelian C]
    {P X Y Z : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {c : P ⟶ Z}
    (h : IsPullback a b f g) (hf : a ≫ f = c) (hg : b ≫ g = c)
    (ha : Epi a) (hb : Epi b) (he : Epi f)
    (F : C ⥤ C) [F.PreservesEpimorphisms] [PreservesLimit (cospan f g) F]
    {P' X' Y' Z' : C} (i : F.obj P ≅ P') (j : F.obj X ≅ X') (k : F.obj Y ≅ Y') (l : F.obj Z ≅ Z')
    {a' : P' ⟶ X'} {b' : P' ⟶ Y'} {c' : P' ⟶ Z'}
    (ea : a' = i.inv ≫ F.map a ≫ j.hom) (eb : b' = i.inv ≫ F.map b ≫ k.hom)
    (ec : c' = i.inv ≫ F.map c ≫ l.hom) :
    Epi a' ∧ Epi b' ∧ ∃ (u : X' ⟶ Z') (v : Y' ⟶ Z') (_ : a' ≫ u = c') (_ : b' ≫ v = c')
      (w : biprod.lift a' b' ≫ biprod.desc u (-v) = 0), (ShortComplex.mk _ _ w).ShortExact := by
  subst a' b' c'
  let u := j.inv ≫ F.map f ≫ l.hom
  let v := k.inv ≫ F.map g ≫ l.hom
  have hp : IsPullback (i.inv ≫ F.map a ≫ j.hom) (i.inv ≫ F.map b ≫ k.hom) u v :=
    (h.map F).of_iso' i.symm j.symm k.symm l.symm (by simp) (by simp) (by simp [u]) (by simp [v])
  have : Epi u := by unfold u; infer_instance
  refine ⟨inferInstance, inferInstance, u, v, ?_, ?_, hp.shortComplex'.zero, trr_normalization_shortExact hp⟩
  · simp [u]
    rw [← Category.assoc, ← F.map_comp, hf]
  · simp [v]
    rw [← Category.assoc, ← F.map_comp, hg]

end HodgeAtoms.Stack
