module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.Graded
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeProj
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

/-! # Cone-stack presentations over a scheme chart

A presentation over a scheme chart by the action of a vector group on a relative cone,
with the action groupoid identified with the Čech groupoid of a smooth surjective atlas.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory DirectSum TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u




/-- A smooth surjective presentation of the fppf stack in groupoids `E ×_X h_U` by a
graded cone. The cone is the graded relative spectrum of its coordinate algebra. The
additive vector group of a finite locally free module acts on that cone, and the action
groupoid identifies with the Čech groupoid of the atlas. -/
@[blueprint "def.stack_layer.users.concepts.cone_stack_presentation"]
structure ConeStackPresentation {X E : SchPseudofunctor.{u}} (p : E ⟶ X) (U : Scheme.{u})
    (u : (schemeStack U).toSchPseudofunctor ⟶ X) where
  /-- The finite locally free `𝒪_U`-module of the acting vector bundle. -/
  F₁ : U.Modules
  /-- Finite local freeness of `F₁`. -/
  isFiniteLocallyFree_F₁ : Scheme.Modules.isFiniteLocallyFree U F₁
  /-- The degree-one component of the graded coordinate algebra of the presenting cone. -/
  M : U.Modules
  /-- The cone module is quasi-coherent. -/
  isQuasicoherent_M : M.IsQuasicoherent
  /-- The cone module is of finite type. -/
  isFiniteType_M : M.IsFiniteType
  /-- The actual graded coordinate algebra of the presenting cone. -/
  B : HodgeAtoms.Cones.GradedConeAlgebra U
  /-- The named degree-one module is the degree-one component of the coordinate algebra. -/
  M_is_degreeOne : M = B.B.obj.X 1
  /-- The action of the canonical additive vector group on the graded relative spectrum. -/
  action :
    let G := (MorphismProperty.Over.forget _ _ U).obj
      ((totalSpaceScheme U).obj ⟨F₁, isFiniteLocallyFree_F₁⟩)
    letI : AddGrpObj G := addGrpObjTotalSpaceScheme ⟨F₁, isFiniteLocallyFree_F₁⟩
    AddModObj G (Over.mk (gradedConeProj B))
  /-- The smooth presentation morphism from `h_{C₁}` to `E`. -/
  π : (schemeStack (gradedConeScheme B)).toSchPseudofunctor ⟶ E
  /-- The presentation morphism `π` is representable and smooth. -/
  isSmooth_π : IsRepresentableWith (HoldsViaSome @Smooth) π
  /-- Compatibility of `π` with the projections to `X`. -/
  π_over : Nonempty (π ≫ p ≅
    (show (schemeStack (gradedConeScheme B)).toSchPseudofunctor ⟶
        (schemeStack U).toSchPseudofunctor from
      CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (gradedConeProj B))) ≫ u)
  /-- Every fibre of the restriction is a groupoid. -/
  isGroupoid_restriction : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} p u)
  /-- The restriction satisfies fppf descent. -/
  isStack_restriction : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p u).IsStack Scheme.fppfTopology
  /-- The induced presentation morphism from `h_{C₁}` to the restricted cone stack `E|_U`. -/
  π_pullback : (schemeStack (gradedConeScheme B)).toSchPseudofunctor ⟶
    TauCeti.Stack.twoFiberProduct.{u + 1, u} p u
  /-- The induced presentation morphism `π_pullback` to `E|_U` is representable and smooth. -/
  isSmooth_π_pullback : IsRepresentableWith (HoldsViaSome @Smooth) π_pullback
  /-- The induced presentation morphism `π_pullback` to `E|_U` is representable and surjective. -/
  isSurjective_π_pullback : IsRepresentableWith (HoldsViaSome @Surjective) π_pullback
  /-- Compatibility of `π_pullback` with the first projection to `E`. -/
  π_pullback_fst : Nonempty (π_pullback ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u ≅ π)
  /-- Compatibility of `π_pullback` with the second projection to `h_U`. -/
  π_pullback_snd :
    Nonempty (π_pullback ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p u ≅
      (show (schemeStack (gradedConeScheme B)).toSchPseudofunctor ⟶
          (schemeStack U).toSchPseudofunctor from
        CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map (gradedConeProj B))))
  /-- The action groupoid identifies with the Čech groupoid of the induced atlas, including
  identities and composition. -/
  actionGroupoid :
    let G := (MorphismProperty.Over.forget _ _ U).obj
      ((totalSpaceScheme U).obj ⟨F₁, isFiniteLocallyFree_F₁⟩)
    letI : AddGrpObj G := addGrpObjTotalSpaceScheme ⟨F₁, isFiniteLocallyFree_F₁⟩
    letI : AddModObj G (Over.mk (gradedConeProj B)) := action
    IsAddActionGroupoidPresentation G (Over.mk (gradedConeProj B))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p u)
      ((π_pullback.app (.mk (op (gradedConeScheme B)))).toFunctor.obj ⟨⟨𝟙 (gradedConeScheme B)⟩⟩)




-- `toQuasicoherentAlgebra` is not exposed, so the chart comparison is type-correct only
-- once semireducible projections of that direct-sum algebra are unfolded.

-- The affine gluing diagram has morphisms only for principal open inclusions.
-- Such inclusions inside both charts cover the smaller chart.


end HodgeAtoms.Stack
