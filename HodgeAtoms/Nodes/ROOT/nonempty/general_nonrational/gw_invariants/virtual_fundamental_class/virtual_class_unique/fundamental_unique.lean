module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

/-- The closed substack used to represent the whole stack in a fundamental
class is unique, since its inclusion has a strict inverse. -/
theorem IsFundamentalRationalClass.unique
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X}
    {n : ℤ} {c c' : rationalChowGroup X.X n}
    (hc : IsFundamentalRationalClass X hX n c)
    (hc' : IsFundamentalRationalClass X hX n c') : c = c' := by
  obtain ⟨W, hW, _, rfl⟩ := hc
  obtain ⟨V, hV, _, rfl⟩ := hc'
  have full (Z : ClosedSubstack X.X) (hz : IsIso (Z.inclusionOver X).left)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T) :
      Z.objects.prop T x := by
    let j := (Z.inclusionOver X).left
    have : IsIso j := hz
    let y : Z.objects.Obj T := ((inv j).app T).toFunctor.obj x
    have e : y.obj = x := congrArg
      (fun f : StackInGroupoids.Hom X.X X.X => (f.app T).toFunctor.obj x)
      (IsIso.inv_hom_id j)
    exact e ▸ y.property
  have h : W = V := by
    apply ClosedSubstack.ext
    have e : W.objects.prop = V.objects.prop := by
      funext T x
      exact propext ⟨fun _ => full V hV T x, fun _ => full W hW T x⟩
    exact congrArg Pseudofunctor.ObjectProperty.mk e
  rw [h]

end HodgeAtoms.Stack
