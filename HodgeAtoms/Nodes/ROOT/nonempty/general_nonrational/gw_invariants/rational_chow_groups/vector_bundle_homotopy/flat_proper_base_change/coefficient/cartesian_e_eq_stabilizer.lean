module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_point_fiber_degree_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Transport of the finite point fibre degree along a 2-Cartesian chart square:
the common finite point fibre degree `e` of the chart map `rC`, read at a fibre
point `x0`, equals the generic stabilizer order of `T`. The 2-Cartesian square
identifies the fibre of `rC` over the residue-field point at `x0` with the fibre
of `rA` over the same point of `Y'`, and base change of the finite point fibre
degree from `Spec kappa(a)` to `Spec kappa(c)` (at the image point `c` of `x0`)
identifies the latter with the degree at `a`, which is the stabilizer order by
`hAdeg`. Tested on the identity chart (`e = 1 = stab`) and on the blow-up of
`A^2` at `0` with `g = id`, `Z = X`, `T = Y` (`e = 1 = stab`). -/
@[blueprint "cartesian_e_eq_stabilizer"]
theorem cartesianChart_e_eq_stabilizer {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (T : IntegralClosedSubstack Y')
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A)
    (e : ℕ) (x0 : f.fiber a)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (hcart : IsTwoCartesian rC (HodgeAtoms.schemeStackMap f)
      (StackOver.twoFibreProductSnd p g).left rA)
    (hdegree : finitePointFiberDegree rC
      ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x0))).vcomp rC) = e)
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        genericStabilizerOrder Y' T) :
    e = genericStabilizerOrder Y' T := by
  classical
  set c : C := f.fiberι a x0 with hc
  have hfc : f c = a := by
    have h := congrArg (fun φ : f.fiber a ⟶ A => φ x0) (Scheme.Hom.fiber_fac f a)
    simp only [Scheme.Hom.comp_apply, Scheme.Hom.fiberToSpecResidueField_apply] at h
    rw [hc, h]
    exact Scheme.fromSpecResidueField_apply a _
  have hne : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) ≠ 0 := by
    rw [hAdeg]
    exact (genericStabilizerOrder_pos Y' T).ne'
  let s : Spec (CommRingCat.of (C.residueField c)) ⟶
      Spec (CommRingCat.of (A.residueField a)) :=
    hfc ▸ Spec.map (f.residueFieldMap c)
  have hmap : s ≫ A.fromSpecResidueField a = C.fromSpecResidueField c ≫ f := by
    have huniv : ∀ (a' : A) (h : f c = a'),
        (h ▸ Spec.map (f.residueFieldMap c)) ≫ A.fromSpecResidueField a' =
          C.fromSpecResidueField c ≫ f := by
      intro a' h
      subst h
      simpa using Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f c
    exact huniv a hfc
  have hbc := finitePointFiberDegree_baseChange rA
    (Iso.refl (Spec (CommRingCat.of (C.residueField c)))) s
    ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) hne
  have hpoint : (HodgeAtoms.schemeStackMap
        ((Iso.refl (Spec (CommRingCat.of (C.residueField c)))).inv ≫ s)).vcomp
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
      (HodgeAtoms.schemeStackMap (C.fromSpecResidueField c ≫ f)).vcomp rA := by
    have hassoc : ∀ {P Q R S : StackInGroupoids.{u}}
        (a1 : StackInGroupoids.Hom P Q) (b1 : StackInGroupoids.Hom Q R)
        (c1 : StackInGroupoids.Hom R S),
        (a1.vcomp b1).vcomp c1 = a1.vcomp (b1.vcomp c1) := by
      intro P Q R S a1 b1 c1
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      congr 1
      funext a b f
      apply Iso.ext
      ext X
      simp
    rw [← hassoc, ← schemeStackMap_comp_eq]
    congr 2
  have htrans := finitePointFiberDegree_isTwoCartesian rC (HodgeAtoms.schemeStackMap f)
    (StackOver.twoFibreProductSnd p g).left rA hcart
    (HodgeAtoms.schemeStackMap (C.fromSpecResidueField c))
  calc e = finitePointFiberDegree rC
        ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x0))).vcomp rC) :=
      hdegree.symm
    _ = finitePointFiberDegree rA
        (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField c)).vcomp
          (HodgeAtoms.schemeStackMap f)).vcomp rA) := htrans
    _ = finitePointFiberDegree rA
        ((HodgeAtoms.schemeStackMap (C.fromSpecResidueField c ≫ f)).vcomp rA) := by
      rw [← schemeStackMap_comp_eq]
    _ = finitePointFiberDegree rA
        ((HodgeAtoms.schemeStackMap
          ((Iso.refl (Spec (CommRingCat.of (C.residueField c)))).inv ≫ s)).vcomp
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)) :=
      congrArg (finitePointFiberDegree rA) hpoint.symm
    _ = finitePointFiberDegree rA
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) := hbc.symm
    _ = genericStabilizerOrder Y' T := hAdeg

end HodgeAtoms.Stack
