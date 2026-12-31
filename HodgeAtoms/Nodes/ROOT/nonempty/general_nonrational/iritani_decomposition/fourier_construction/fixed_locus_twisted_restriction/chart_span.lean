module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.carrier_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)

open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped TensorProduct

/-- Mixed generators of the two section modules persist along the actual
restriction arrows between affine tests. -/
theorem bigJFixed_chart_span {Y : StackInGroupoids.{0}} (M N : StackFiniteLocallyFreeModule Y)
    {R A : CommRingCat.{0}}
    (x : Y.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
    (y : Y.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
    (t : (⟨Spec A, x⟩ : Y.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩) :
    let L := fun (P : StackFiniteLocallyFreeModule Y) {B : CommRingCat.{0}}
      (z : Y.toSchPseudofunctor.obj ⟨op (Spec B)⟩) =>
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso B).inv.hom).obj
        (P.carrier.val.obj (op ⟨Spec B, z⟩))
    let res := fun (P : StackFiniteLocallyFreeModule Y) (a : L P y) =>
      id (α := ↥(L P x)) (P.carrier.val.map t.op a)
    ∀ (a b : L M y) (c d : L N y) (E : R ≃ₗ[R] (L M y ⊗[R] L N y)),
      E 1 = a ⊗ₜ[R] d + b ⊗ₜ[R] c →
      ∀ v : L M x ⊗[A] L N x, ∃ r : A,
        v = r • (res M a ⊗ₜ[A] res N d +
          res M b ⊗ₜ[A] res N c) := by
  intro L res a b c d E h v
  obtain ⟨f,hf⟩ := Spec.map_surjective (R := R) (S := A) t.base
  let : Algebra R A := f.hom.toAlgebra
  let (P : StackFiniteLocallyFreeModule Y) : Module R (L P x) := Module.compHom (L P x) f.hom
  let (P : StackFiniteLocallyFreeModule Y) : IsScalarTower R A (L P x) :=
    IsScalarTower.of_compHom _ _ _
  obtain ⟨p,hp,ep⟩ := bigJFixed_carrier_baseChange M f x y t hf.symm
  obtain ⟨q,hq,eq⟩ := bigJFixed_carrier_baseChange N f x y t hf.symm
  obtain ⟨r,hr⟩ := bigJFixed_tensor_span hp hq a b c d E h v
  rw [ep,ep,eq,eq] at hr
  exact ⟨r,hr⟩
end HodgeAtoms.Stack
