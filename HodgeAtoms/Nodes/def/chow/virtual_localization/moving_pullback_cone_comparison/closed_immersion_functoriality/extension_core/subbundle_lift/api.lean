module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import all HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
import StacksFrontier.RingTheory.BaseChangeAlongSurjection
import StacksFrontier.AlgebraicGeometry.Thickenings.PicardSequence
import StacksFrontier.AlgebraicGeometry.Topologies.CartesianFlatAffineSiteWeakSerre

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A section of a quotient bundle over an affine thickening can be lifted
with a prescribed value on the closed subscheme. -/
theorem coneSpecialization_liftSections {W : StackInGroupoids.{u}}
    (Q U A : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (h : j ≫ p = 0) (hs : Limits.IsLimit (Limits.KernelFork.ofι j h))
    (surj : ∀ x : W.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (p.val.app (op x)))
    {x y : W.toSchPseudofunctor.CoGrothendieck} (t : x ⟶ y)
    [IsAffine x.base] [IsAffine y.base] (ht : IsClosedImmersion t.base)
    (a : A.carrier.val.obj (op x)) (q : Q.carrier.val.obj (op y))
    (e : p.val.app (op x) a = Q.carrier.val.map t.op q) :
    ∃ v : A.carrier.val.obj (op y), p.val.app (op y) v = q ∧
      A.carrier.val.map t.op v = a := by
  have hu : Function.Surjective (U.carrier.val.map t.op) := by
    let : Algebra Γ(y.base, ⊤) Γ(x.base, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
    let : Module Γ(y.base, ⊤) (U.carrier.val.obj (op x)) :=
      Module.compHom (U.carrier.val.obj (op x)) (Scheme.Γ.map t.base.op).hom
    let : IsScalarTower Γ(y.base, ⊤) Γ(x.base, ⊤) (U.carrier.val.obj (op x)) :=
      IsScalarTower.of_compHom _ _ _
    have hbc := stackFiniteLocallyFree_carrier_map_isBaseChange U t
    have hr := Stacks.IsBaseChange.surjective_of_surjective_algebraMap (M := U.carrier.val.obj (op y)) (N := U.carrier.val.obj (op x)) (A := Γ(y.base, ⊤)) (S := Γ(x.base, ⊤))
      hbc
      (Stacks.Thickenings.app_surjective_of_isClosedImmersion t.base ht ⟨⊤, isAffineOpen_top _⟩)
    exact hr
  obtain ⟨v, hv⟩ := surj y inferInstance q
  have ex (z) : Function.Exact (j.val.app z) (p.val.app z) :=
    Stacks.SheafOfModules.exact_app_of_isLimit hs z
  let av : A.carrier.val.obj (op x) := A.carrier.val.map t.op v
  have hn : p.val.app (op x) av =
      Q.carrier.val.map t.op (p.val.app (op y) v) :=
    congrArg (fun m => m v) (p.val.naturality t.op)
  obtain ⟨u, he⟩ := (ex (op x) (a - av)).mp (by
    rw [map_sub (p.val.app (op x)).hom, hn, hv, e, sub_self])
  obtain ⟨w, hw⟩ := hu u
  refine ⟨j.val.app (op y) w + v, ?_, ?_⟩
  · rw [map_add (p.val.app (op y)).hom, (ex (op y) _).mpr ⟨w, rfl⟩, zero_add, hv]
  · have hj : A.carrier.val.map t.op (j.val.app (op y) w) =
        j.val.app (op x) (U.carrier.val.map t.op w) :=
      congrArg (fun m => m w) (j.val.naturality t.op).symm
    rw [map_add (A.carrier.val.map t.op).hom, hj, hw, he]
    exact sub_add_cancel a av
end HodgeAtoms.Stack
