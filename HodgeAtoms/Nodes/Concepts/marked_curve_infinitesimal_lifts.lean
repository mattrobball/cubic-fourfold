module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Relative lifts of the ith marked section to a split square-zero extension
of its affine test base, with arbitrary coefficient module. -/
@[blueprint "marked_curve_infinitesimal_lifts"]
def markedCurveInfinitesimalLifts {R : CommRingCat.{u}} {n : ℕ}
    (C : MarkedCurveFamily (Spec R) n) (i : Fin n) (N : ModuleCat.{u} R) :=
  letI : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let thick := Spec (CommRingCat.of (TrivSqZeroExt R N))
  let zero : Spec R ⟶ thick := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
  let pr : thick ⟶ Spec R := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
  {v : C.space.left.obj.obj (op thick) //
    C.space.hom.hom.app (op thick) v = pr ∧
    C.space.left.obj.map zero.op v = (C.marking i).hom.app (op (Spec R)) (𝟙 _)}

end HodgeAtoms.Stack
