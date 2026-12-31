module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.slice_restriction_inverts_quasi_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry (SchPseudofunctor)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- An object property on `D_qc(X)`: some family of objects of the small étale site covers
`X`, every chart satisfies `IsAffineEtaleObject`, and on each chart the restriction has a
bounded finite locally free presentation. The bounds and complexes may vary by chart. -/
@[blueprint "etale_locally_perfect"]
def etaleLocallyPerfect (X : SchPseudofunctor.{u}) :
    ObjectProperty (qcDerivedSubcategory X).FullSubcategory :=
  fun P =>
    ∃ (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X),
      (etaleTopology X).CoversTop U ∧
      ∀ i, IsAffineEtaleObject (U i) ∧
        ∃ (a b : ℤ)
          (E : CochainComplex (SheafOfModules.{u + 1} ((structureSheaf X).over (U i))) ℤ),
          (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
          (∀ n : ℤ, a ≤ n → n ≤ b →
            SheafOfModules.isFiniteLocallyFree ((structureSheaf X).over (U i)) (E.X n)) ∧
          Nonempty ((Localization.lift
              (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X) (U i)).mapHomologicalComplex
                (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
              (sliceRestriction_inverts_quasiIso X (U i)) DerivedCategory.Q).obj P.obj ≅
            DerivedCategory.Q.obj E)

end HodgeAtoms.Stack
