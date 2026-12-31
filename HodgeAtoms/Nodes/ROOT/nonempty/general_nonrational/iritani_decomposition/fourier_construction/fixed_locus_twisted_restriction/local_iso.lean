module
public import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijective
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe u

/-- To test the frame morphism on the chart site one can use covering
families of affine tests where both marked lines are trivial. -/
theorem bigJFixed_local_iso {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ U : C, ∃ S : Presieve U, Sieve.generate S ∈ J U ∧
      ∀ {V : C} (i : V ⟶ U), S i → Function.Bijective (f.val.app (op V))) : IsIso f := by
  refine @Stacks.SheafOfModules.isIso_of_isLocallyBijective _ _ _ _ _ _ f ?_ ?_
  · constructor
    intro U x y e
    obtain ⟨S,hS,hb⟩ := h U.unop
    refine J.superset_covering ?_ hS
    rw [Sieve.generate_le_iff]
    intro V i hi
    apply (hb i hi).injective
    let g := (PresheafOfModules.toPresheaf R.obj).map f.val
    exact (ConcreteCategory.congr_hom (g.naturality i.op) x).trans
      ((congrArg (((PresheafOfModules.toPresheaf R.obj).obj N.val).map i.op) e).trans
        (ConcreteCategory.congr_hom (g.naturality i.op) y).symm)
  · constructor
    intro U x
    obtain ⟨S,hS,hb⟩ := h U
    refine J.superset_covering ?_ hS
    rw [Sieve.generate_le_iff]
    intro V i hi
    exact (hb i hi).surjective (N.val.map i.op x)
end HodgeAtoms.Stack
