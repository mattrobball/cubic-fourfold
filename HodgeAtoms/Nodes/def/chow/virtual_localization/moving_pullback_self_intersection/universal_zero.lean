module

public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A test object at which the universal section vanishes is isomorphic to the zero
section of its projection. -/
theorem bundle_iso_zero_of_universal_zero {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {S : Scheme.{u}} (y : V.total.toSchPseudofunctor.obj ⟨op S⟩)
    (hy : let a : V.total.toSchPseudofunctor.CoGrothendieck := ⟨S, y⟩
      V.universal.1 (op a) = (0 : E.carrier.val.obj
        (op ((Pseudofunctor.CoGrothendieck.map V.proj).obj a)))) :
    Nonempty (y ≅ (V.zero.app ⟨op S⟩).toFunctor.obj
      ((V.proj.app ⟨op S⟩).toFunctor.obj y)) := by
  let a : V.total.toSchPseudofunctor.CoGrothendieck := ⟨S, y⟩
  let x := (Pseudofunctor.CoGrothendieck.map V.proj).obj a
  let b := (Pseudofunctor.CoGrothendieck.map V.zero).obj x
  have h : (Pseudofunctor.CoGrothendieck.map V.proj).obj b = x :=
    congrArg (fun f : StackInGroupoids.Hom X X =>
      (Pseudofunctor.CoGrothendieck.map f).obj x) V.proj_zero
  refine fibre_iso_of_bundleTotal_universal_eq hX V y _ (eqToIso h.symm) ?_ ?_
  · exact (coGrothendieck_eqToHom_base h.symm).trans (eqToHom_refl S _)
  · have hz : V.universal.1 (op b) =
        (0 : E.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map V.proj).obj b))) :=
      V.zero_universal x
    let f := (E.carrier.val.presheaf.map (eqToIso h.symm).hom.op).hom
    exact hy.trans ((congrArg f hz).trans (map_zero f)).symm

end HodgeAtoms.Stack
