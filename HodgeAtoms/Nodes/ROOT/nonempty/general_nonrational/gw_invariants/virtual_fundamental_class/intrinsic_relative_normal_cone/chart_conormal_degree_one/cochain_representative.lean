module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison

/-!
# Maps from a derived image to an object in one degree, on cochains
-/

public section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HodgeAtoms.Stack

universe w w' v v' u u'

variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

/-- Let `F` be an additive functor, let `L` be a functor on derived categories with a comparison `α` from
`L` to `F` on cochain complexes, let `K` be a complex and `M` an object. A map `γ` from the image under `F`
of the term of `K` in degree `n` to `M` represents a map `χ` from `L K` to `M` in degree `n`, if `γ` is the
component in degree `n` of a map of complexes from the termwise image of `K` to `M` in degree `n` whose
composite with the comparison is `χ`. -/
@[blueprint "cochain_representative_in_degree"]
def RepresentsInDegree (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (n : ℤ) (K : CochainComplex A ℤ) (M : B)
    (χ : L.obj (DerivedCategory.Q.obj K) ⟶ (DerivedCategory.singleFunctor B n).obj M)
    (γ : F.obj (K.X n) ⟶ M) : Prop :=
  ∃ Γ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ (CochainComplex.singleFunctor B n).obj M,
    χ = α.app K ≫ DerivedCategory.Q.map Γ ≫ (DerivedCategory.singleFunctorIsoCompQ B n).inv.app M ∧
      γ = Γ.f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n M).hom

end HodgeAtoms.Stack
