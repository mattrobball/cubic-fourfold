module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber

/-!
# The composite atlas is representable with the same properties

Step of `finite_inertia_slice_splitting`: if `a : h_U ⟶ X` is representable by algebraic
spaces that are flat, locally of finite presentation and locally quasi-finite on some
etale presentation, and `g : U' ⟶ U` is etale, then the composite `h_U' ⟶ X` is
representable with the same properties, since flatness, local finite presentation and
local quasi-finiteness are stable under composition and etale morphisms have all three.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- For `a : h_U ⟶ X` representable by algebraic spaces that are flat, locally of finite
presentation and locally quasi-finite on some etale presentation, and an etale
`g : U' ⟶ U`, the composite `h_U' ⟶ X` is representable by algebraic spaces that are flat,
locally of finite presentation and locally quasi-finite on some etale presentation. -/
@[blueprint "finite_inertia_slice_splitting_composite"]
theorem finiteInertia_sliceSplittingComposite (X : StackInGroupoids.{u})
    (U : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a)
    (U' : Scheme.{u}) (g : U' ⟶ U) (hg : Etale g) :
    IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite))
      ((schemeStackMap g).vcomp a) := by
  have hgP : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap g) :=
    schemeMap_isRepresentableWith g hg
  exact compositionRepresentable_of_comp
    (P₁ := @Etale)
    (P₂ := @Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)
    (P₃ := @Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)
    (fun {X Y Z} k l hk hl => by
      haveI : Etale k := hk
      haveI : LocallyQuasiFinite k := Stacks.AlgebraicGeometry.LocallyQuasiFinite.of_etale k
      haveI : Flat l := hl.1.1
      haveI : LocallyOfFinitePresentation l := hl.1.2
      haveI : LocallyQuasiFinite l := hl.2
      exact ⟨⟨inferInstance, inferInstance⟩,
        (LocallyQuasiFinite.comp_iff k l).mpr inferInstance⟩)
    (schemeStackMap g) a hgP ha

end HodgeAtoms.Stack
