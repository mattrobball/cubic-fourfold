module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v₁ u₁

/-- On every ringed site a zero sheaf of modules is finite locally free: it is free on the empty
family over every object. -/
@[blueprint "zero_module_sheaf_is_finite_locally_free"]
theorem isFiniteLocallyFree_of_isZero {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {Z : SheafOfModules.{u} R} (hZ : IsZero Z) : SheafOfModules.isFiniteLocallyFree R Z := by
  have hover : ∀ X : C, IsZero (Z.over X) := fun X => by
    have : (SheafOfModules.overFunctor R X).PreservesZeroMorphisms :=
      ⟨fun _ _ => by ext U x; rfl⟩
    exact (SheafOfModules.overFunctor R X).map_isZero hZ
  have hiso : ∀ (X : C) (f : SheafOfModules.free (R := R.over X) PEmpty.{u + 1} ⟶ Z.over X),
      IsIso f := fun X f =>
    ⟨0, (TauCeti.SheafOfModules.isZero_free PEmpty).eq_of_src _ _, (hover X).eq_of_src _ _⟩
  let q : Z.LocalGeneratorsData :=
    { I := C
      X := id
      coversTop := fun _ => GrothendieckTopology.covering_of_eq_top J (by simp)
      generators := fun X =>
        { I := PEmpty.{u + 1}
          s := PEmpty.elim
          epi := by
            have := hiso X ((Z.over X).freeHomEquiv.symm PEmpty.elim)
            infer_instance } }
  have hq : q.IsLocallyFreeData := ⟨fun X => hiso X _⟩
  have hf : q.IsFiniteType := ⟨fun _ => ⟨inferInstanceAs (Finite PEmpty)⟩⟩
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

end HodgeAtoms.Stack
