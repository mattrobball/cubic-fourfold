module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor





namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)




end RelativeDmCotangentPresentationMap









set_option maxHeartbeats 1800000 in
/-- For a commutative square with `j : U ⟶ U'` on the left and `b : U' ⟶ T'` along
the bottom, pull back an isomorphism class of lifts over `i` to one over `j`. -/
def squareZeroLiftClassesRestriction
    {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'} {a : U ⟶ T} {b : U' ⟶ T'}
    (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S)
    (g : Fibre X T) (h' : Fibre S T')
    (γ : (component p T).obj g ≅ (restrict S i).obj h') :
    let d := (squareZeroLiftingDiagramRestriction w p).obj ⟨g, h', γ⟩
    isomorphismClasses.obj (squareZeroLiftCategory i p g h' γ) →
      isomorphismClasses.obj (squareZeroLiftCategory j p d.fst d.snd d.iso) := by
  let R := squareZeroLiftingDiagramRestriction w p
  let d : CategoricalPullback (component p T) (restrict S i) := ⟨g, h', γ⟩
  let W : CatCospanTransform ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare i p)) ((Functor.const (Discrete PUnit.{1})).obj d)
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare j p)) ((Functor.const (Discrete PUnit.{1})).obj (R.obj d)) :=
    { left := restrict X b
      base := R
      right := 𝟭 _
      squareLeft := ⟨squareZeroLiftComparisonRestrictionIso w p⟩
      squareRight := ⟨NatIso.ofComponents (fun _ => Iso.refl _)⟩ }
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    (((CategoricalPullback.CatCommSqOver.transform _).obj W).obj
      ((CategoricalPullback.toCatCommSqOver _ _ _).obj (𝟭 _)))
  intro d₁ l
  exact isomorphismClasses.map
    (X := squareZeroLiftCategory i p g h' γ) (Y := squareZeroLiftCategory j p
      (R.obj d).fst (R.obj d).snd (R.obj d).iso) (Cat.Hom.ofFunctor F) l

section

universe w












end





section RingedIsoHelpers

universe w




end RingedIsoHelpers









section

universe w




end

section




end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
