module

public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import all HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

/-!
# API for the composite fibre object of the space-representation comparison

The three components of `spaceRepCompObj` and the first projection of `spaceRepComparison`,
for use outside their defining file.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {U T : Scheme.{u}}
  {π : (schemeStack U).toSchPseudofunctor.StrongTrans X}
  {a b : (schemeStack T).toSchPseudofunctor.StrongTrans X}

/-- The object `schemePt w` of the scheme stack of `T` over `d` equals `ULift.up (Discrete.mk w)`. -/
theorem schemePt_eq_mk {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} (w : d.unop ⟶ T) :
    schemePt w = ULift.up (Discrete.mk w) := by
  rfl

/-- The composite fibre object at `(r, x)` is the triple with first leg that of `A.objOf x`,
second leg that of `R.objOf r`, and structure isomorphism the composite of the two structure
isomorphisms across the identification of the middle legs. -/
theorem spaceRepCompObj_eq (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    {d : Scheme.{u}ᵒᵖ} (r : R.isomSpace.obj d) (x : A.space.obj d)
    (hp : R.isomToBase.app d r = A.toBase.app d x)
    (hmid : (A.objOf x).snd = (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).fst) :
    spaceRepCompObj A B R r x hp =
      ⟨(A.objOf x).fst, (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).snd,
        (A.objOf x).iso ≪≫ (a.app ⟨d⟩).toFunctor.mapIso (eqToIso hmid) ≪≫
          (R.objOf ((equalizer.ι R.toSource R.toBase).app d r)).iso⟩ := by
  unfold spaceRepCompObj
  rfl

/-- The first projection of the comparison morphism is `spaceRepComparisonFst`. -/
theorem spaceRepComparison_fst (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b) :
    spaceRepComparison A B R ≫ pullback.fst B.toBase A.toBase = spaceRepComparisonFst A B R := by
  unfold spaceRepComparison
  exact pullback.lift_fst _ _ _

end HodgeAtoms.Stack
