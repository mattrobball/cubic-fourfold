module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.cotangent_stalk_at
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_exists
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.cech_point_exists

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

attribute [local instance] cechSiteHasDerivedCategory

/-- Let `B` be smooth of dimension `d` over `ℂ` and `g : X ⟶ B` a map from a Deligne-Mumford stack
with a geometric point. At some point of the Cech nerve of the etale chart of `X`, the stalk of the
pulled back cotangent model of `B` is a complex of finite free modules in degrees `0` and `1` with
rank difference `d`, and the stalk ring is not zero. -/
theorem exists_point_stalk_smoothRelativeCotangentOnCech
    {X : StackInGroupoids.{0}} {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d)
    (g : StackInGroupoids.Hom X B.X)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (pG : RelativeDmCotangentPresentation g)
    (aS : SmoothAtlas (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor)
    (k : pG.base.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ pG.base.map ≫ B.toBase)
    (hlift : IsSmoothAtlasLift B.toBase aS pG.base k comm)
    (x : GeometricPoint X) :
    ∃ q : (SimplicialSpaceEtaleSite.topology
        (representedSmoothCech X hX.isAlgebraicStack pG.source)).Point,
      Nontrivial ((q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj) ∧
      ∀ [HasDerivedCategory.{1} (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
        (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj))],
      ∃ (r₁ r₂ : ℕ) (F : CochainComplex (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf
            (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj)) ℤ),
        (r₁ : ℤ) - r₂ = d ∧
        Nonempty (F.X 0 ≅ ModuleCat.of _ (ULift.{1} (Fin r₁) →
          (q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
            (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj)) ∧
        Nonempty (F.X 1 ≅ ModuleCat.of _ (ULift.{1} (Fin r₂) →
          (q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
            (representedSmoothCech X hX.isAlgebraicStack pG.source)).obj)) ∧
        (∀ i, i ≠ 0 → i ≠ 1 → IsZero (F.X i)) ∧
        Nonempty ((Stacks.derivedModuleFiber q _).obj
          ((Sheaf.ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB pG))).obj
            (DerivedCategory.Q.obj
              (smoothRelativeCotangentOnCech B.toBase hB hS aS pG.base k comm))) ≅
          DerivedCategory.Q.obj F) := by
  let n : SemiSimplexCategoryᵒᵖ := op ⟨0⟩
  obtain ⟨ξ⟩ := exists_point_representedSmoothCech hX.isAlgebraicStack pG.source x n
  obtain ⟨q, hq, hlev⟩ := exists_isTotalSitePointOver _ n ξ
  exact ⟨q, stalk_smoothRelativeCotangentOnCech_at_point hsm g hX hB hS pG aS k comm hlift n rfl
    ξ q hq hlev⟩

end HodgeAtoms.Stack
