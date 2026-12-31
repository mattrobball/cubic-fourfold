module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cancelUpper

public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack

universe t t'
/-- After exact transport the signed map into a good truncation is determined
by its composite with the inclusion into the lower truncation. This composite
is evaluated using the original representative of the untruncated object. -/
theorem mappedLower_comparison
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{t} A] [HasDerivedCategory.{t'} B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {P X Y U L : DerivedCategory.{t} A}
    (rep : Y ≅ X) (π : Y ⟶ L) (i : U ⟶ L) (φ : P ⟶ U) (θ : P ⟶ X) :
    let T := DerivedCategory.TStructure.t (C := A)
    ∀ (lo : L ≅ (T.truncGE 0).obj X)
      (ν : U ≅ (T.truncLE 1).obj ((T.truncGE 0).obj X)),
    π ≫ lo.hom = rep.hom ≫ (T.truncGEπ 0).app X →
    i ≫ lo.hom = ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) →
    φ ≫ ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) =
      θ ≫ (T.truncGEπ 0).app X →
    ∀ {Z : DerivedCategory.{t'} B} [Z.IsLE 1]
      (x : Z ⟶ F.mapDerivedCategory.obj P) (y : Z ⟶ F.mapDerivedCategory.obj U),
    y = x ≫ F.mapDerivedCategory.map φ ↔
      y ≫ F.mapDerivedCategory.map i =
        x ≫ F.mapDerivedCategory.map (θ ≫ rep.inv ≫ π) := by
  intro T lo ν hπ hi hφ Z hZ x y
  have he : φ ≫ i = θ ≫ rep.inv ≫ π := by
    apply (cancel_mono lo.hom).mp
    simp only [Category.assoc, hi, hφ, hπ, Iso.inv_hom_id_assoc]
  rw [← he, Functor.map_comp, ← Category.assoc]
  refine ⟨fun e => congrArg (fun z => z ≫ _) e, fun e => ?_⟩
  apply (cancel_mono (F.mapDerivedCategory.map ν.hom)).mp
  apply cancel_mapDerivedCategory_truncLE F 1
  rw [Category.assoc y, Category.assoc (x ≫ _), ← Functor.map_comp, ← hi,
    Functor.map_comp, ← Category.assoc y, ← Category.assoc (x ≫ _), e]

end HodgeAtoms.Stack
