module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack_public.NormalConeFactors_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.exports
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O



/-- The conormal presentations and chain map used by one smooth-ambient pushforward. -/
structure SmoothAmbientConeQuotientPresentation
    (X : Scheme.{0})
    (source target : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1}) where
  V' : X.Modules
  I' : X.Modules
  V : X.Modules
  I : X.Modules
  A' : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{0}
  B' : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{0}
  A : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{0}
  B : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{0}
  formsA' : A'.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' (UnitModule X)
  formsB' : B'.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' (UnitModule X)
  formsA : A.obj ⋙ forget AddCommGrpCat ≅ LinearForms V (UnitModule X)
  formsB : B.obj ⋙ forget AddCommGrpCat ≅ LinearForms I (UnitModule X)
  δ' : A' ⟶ B'
  δ : A ⟶ B
  tangent : A' ⟶ A
  conormal : B' ⟶ B
  commutes : δ' ≫ conormal = tangent ≫ δ
  sourceCone : (Over X)ᵒᵖ ⥤ Type 0
  sourceConeMap : ∀ T : Over X,
    sourceCone.obj (op T) → B'.obj.obj (op T)
  sourceIsConeQuotient :
    source = normalConeQuotientSubstack (Scheme.fppfTopology.over X)
      A' B' δ' sourceCone sourceConeMap
  targetCone : (Over X)ᵒᵖ ⥤ Type 0
  targetConeMap : ∀ T : Over X,
    targetCone.obj (op T) → B.obj.obj (op T)
  targetIsConeQuotient :
    target = normalConeQuotientSubstack (Scheme.fppfTopology.over X)
      A B δ targetCone targetConeMap
  sourceInclusion : source ⟶ abelianQuotientStack (Scheme.fppfTopology.over X) A' B' δ'
  sourceInclusionIsCanonical :
    let J := Scheme.fppfTopology.over X
    let property := normalConeObjectProperty J A' B' δ' sourceCone sourceConeMap
    letI : property.IsClosedUnderMapObj :=
      ⟨fun {V U x} hx m =>
        (normalConeObjectProperty_prop J A' B' δ' sourceCone sourceConeMap _ _).mpr
          (NormalConeFactors_pullback J A' B' δ' sourceCone sourceConeMap m.as.unop x
            ((normalConeObjectProperty_prop J A' B' δ' sourceCone sourceConeMap _ _).mp hx))⟩
    sourceInclusion = eqToHom sourceIsConeQuotient ≫
      property.ι
  targetInclusion : target ⟶ abelianQuotientStack (Scheme.fppfTopology.over X) A B δ
  targetInclusionIsCanonical :
    let J := Scheme.fppfTopology.over X
    let property := normalConeObjectProperty J A B δ targetCone targetConeMap
    letI : property.IsClosedUnderMapObj :=
      ⟨fun {V U x} hx m =>
        (normalConeObjectProperty_prop J A B δ targetCone targetConeMap _ _).mpr
          (NormalConeFactors_pullback J A B δ targetCone targetConeMap m.as.unop x
            ((normalConeObjectProperty_prop J A B δ targetCone targetConeMap _ _).mp hx))⟩
    targetInclusion = eqToHom targetIsConeQuotient ≫
      property.ι
  sheafify : ∀ T : Over X, HasWeakSheafify ((Scheme.fppfTopology.over X).over T) (Type 0)
  locallyBijective : ∀ T : Over X, ((Scheme.fppfTopology.over X).over T).WEqualsLocallyBijective (Type 0)




end HodgeAtoms.Stack
