module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulGeneration.TruncationCriterion

public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack

universe t t'

/-- On maps from an object in degrees at most n, one can cancel the image
of an upper truncation inclusion under an exact functor. -/
theorem cancel_mapDerivedCategory_truncLE
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{t} A] [HasDerivedCategory.{t'} B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) {Y : DerivedCategory.{t} A} {Z : DerivedCategory.{t'} B} [Z.IsLE n]
    {g h : Z ⟶ F.mapDerivedCategory.obj ((DerivedCategory.TStructure.t.truncLE n).obj Y)}
    (e : g ≫ F.mapDerivedCategory.map ((DerivedCategory.TStructure.t.truncLEι n).app Y) =
         h ≫ F.mapDerivedCategory.map ((DerivedCategory.TStructure.t.truncLEι n).app Y)) :
    g = h := by
  let T := DerivedCategory.TStructure.t (C := B)
  let f := (DerivedCategory.TStructure.t.truncLEι n).app Y
  have hi : IsIso ((T.truncLE n).map (F.mapDerivedCategory.map f)) := by
    apply (Stacks.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap _ n).mpr
    intro i hi
    apply Stacks.CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map
    exact (Stacks.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap f n).mp
      (DerivedCategory.TStructure.t.isIso_truncLE_map_truncLEι_app n n le_rfl Y) i hi
  have hmap : (T.truncLE n).map g = (T.truncLE n).map h := by
    apply (cancel_mono ((T.truncLE n).map (F.mapDerivedCategory.map f))).mp
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ e
  apply (cancel_epi ((T.truncLEι n).app Z)).mp
  exact ((T.truncLEι n).naturality g).symm.trans
    ((congrArg (fun z => z ≫ (T.truncLEι n).app _) hmap).trans ((T.truncLEι n).naturality h))

end HodgeAtoms.Stack
