module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PresentationUnderFullyFaithful

public section

universe u v w

open CategoryTheory Limits SheafOfModules

namespace HodgeAtoms

/-- Local generators restrict to any slice. Refine the cover by all spans to
the base and a member of the cover, so products on the site are unnecessary. -/
theorem localGeneratorsData_over
    {C : Type u} [Category.{v} C] [∀ X : C, EssentiallySmall.{w} (Over X)]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} R) (d : LocalGeneratorsData.{u} M) (U : C)
    [∀ X : Over U, HasSheafify ((J.over U).over X) AddCommGrpCat.{w}]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    Nonempty (LocalGeneratorsData.{max u v} (M.over U)) := by
  refine ⟨{ I := Σ (W : Over U) (i : d.I), W.left ⟶ d.X i
            X := fun j => j.1
            coversTop := ?_
            generators := ?_ }⟩
  · intro V
    refine (J.over U).superset_covering ?_ (J.overEquiv_symm_mem_over V _ (d.coversTop V.left))
    intro W f hf
    obtain ⟨i, ⟨g⟩⟩ := (Sieve.overEquiv_symm_iff _ f).mp hf
    exact ⟨⟨W, i, g⟩, ⟨𝟙 W⟩⟩
  · rintro ⟨W, i, g⟩
    haveI := Stacks.SheafOfModules.preservesColimitsOfSize_overMap R g
    let s : (M.over W.left).GeneratingSections :=
      (d.generators i).mapIso (overMap R g) (overMapUnitIso (R := R) g).symm
        ((overFunctorMap R g).app M)
    exact s.mapIso (overOverEquivalence (R := R) U W).functor
      (overOverEquivalenceUnitIso U W).symm (overOverEquivalenceObjIso M U W)

end HodgeAtoms
