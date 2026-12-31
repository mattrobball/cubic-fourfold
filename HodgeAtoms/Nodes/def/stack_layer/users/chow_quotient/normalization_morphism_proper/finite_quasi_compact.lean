module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact.qc_stack_hom_intrinsic
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact.finite_base_changes_quasi_compact
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `normalization_morphism_proper`: a morphism `p : X ⟶ Y` over `B` of separated
finite-type Deligne–Mumford stacks, representable with every base change a scheme finite over the
base-change scheme, is intrinsically relatively quasi-compact (condition (1) of
`IsProperMorphismDMStacks`). -/
@[blueprint "normalization_morphism_proper.finite_quasi_compact"]
theorem isProperMorphismDMStacks_of_representable_finite_qc {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack p.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) := by
  have hqc : dmFiniteTypeProperStacks.IsQuasiCompactStackHom p.left :=
    isRepresentable_finite_isQuasiCompactStackHom p.left hp
  exact isQuasiCompactStackHom_intrinsicallyRelativelyQuasiCompact hX hY p hqc

end HodgeAtoms.Stack
