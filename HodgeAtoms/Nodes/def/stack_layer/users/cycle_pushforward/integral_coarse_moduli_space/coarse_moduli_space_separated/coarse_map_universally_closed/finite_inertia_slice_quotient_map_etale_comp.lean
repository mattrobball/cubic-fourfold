module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

/-!
# Representability of the composite with the quotient atlas

Step of `finite_inertia_slice_quotient_map_etale`: the invertible modification
identifying `a0 ≫ f0` with `a'` transports representability by algebraic spaces that
are flat, locally of finite presentation and locally quasi-finite on some etale
presentation from `a'` to the composite.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The composite `a0 ≫ f0` is representable by algebraic spaces that are flat, locally
of finite presentation and locally quasi-finite on some etale presentation: it is
identified with `a'` by the invertible modification `η`, whose components are
isomorphisms by `hηiso`, and representability transfers across an isomorphism of
strong transformations. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_comp"]
theorem finiteInertia_sliceQuotientMapEtaleComp (X : StackInGroupoids.{u})
    (U' : Scheme.{u}) (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (ha' : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a')
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a)) :
    IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite))
      (a0.vcomp f0) := by
  have : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ), IsIso (η.app a) := by
    intro a
    obtain ⟨T⟩ := a
    obtain ⟨T⟩ := T
    have hpt : ∀ (x : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
        IsIso ((η.app (.mk (op T))).toNatTrans.app x) := fun x => hηiso T x
    exact Cat.Hom₂.isIso_of_isIso_app _
  exact isRepresentableWith_of_iso
    (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (η.app a)) (fun f => η.naturality f)).symm
    ha'

end HodgeAtoms.Stack
