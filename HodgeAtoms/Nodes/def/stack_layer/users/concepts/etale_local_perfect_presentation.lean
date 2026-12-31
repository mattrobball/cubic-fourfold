module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.slice_restriction_inverts_quasi_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object

/-!
# Étale-local perfect presentations of derived objects on a stack

New-layer restatement (pseudofunctors on all schemes of a universe `u`, no base) of the old
`etaleLocalPerfectPresentation` (stated there for stacks over `Spec ℂ`; nothing in it uses the
complex numbers).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Étale locally, the derived object `K` on the small étale site of `X` is represented by a
complex of finite locally free modules concentrated in the cohomological interval `[a, b]`: some
covering family of affine étale objects `U i` has, for each `i`, a complex `E` of finite locally
free modules on the slice over `U i`, zero outside `[a, b]`, with the restriction of `K` to the
slice isomorphic to `E` in the derived category of the slice. The presenting complexes may differ
from chart to chart. -/
@[blueprint "def.stack_layer.users.concepts.etale_local_perfect_presentation"]
def etaleLocalPerfectPresentation (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X))) (a b : ℤ) : Prop :=
  ∃ (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X),
    (etaleTopology X).CoversTop U ∧
    ∀ i, IsAffineEtaleObject (U i) ∧
      ∃ E : CochainComplex (SheafOfModules.{u + 1} ((structureSheaf X).over (U i))) ℤ,
        (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
        (∀ n : ℤ, a ≤ n → n ≤ b →
          SheafOfModules.isFiniteLocallyFree ((structureSheaf X).over (U i)) (E.X n)) ∧
        Nonempty ((Localization.lift
            (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X) (U i)).mapHomologicalComplex
              (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
            (sliceRestriction_inverts_quasiIso X (U i)) DerivedCategory.Q).obj K ≅
          (DerivedCategory.Q (C := SheafOfModules.{u + 1} ((structureSheaf X).over (U i)))).obj E)

end HodgeAtoms.Stack
