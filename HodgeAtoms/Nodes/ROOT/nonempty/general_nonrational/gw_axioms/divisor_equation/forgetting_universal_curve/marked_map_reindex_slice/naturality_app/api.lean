module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Explicit component formula for the naturality isomorphism of `markedMapReindexSlice`:
up to the fibre-functor identification `markedMapReindexSlice_app`, it is
`markedMapReindexSliceNatObj`. -/
theorem markedMapReindexSlice_naturality_hom_app
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S T : LocallyDiscrete (Over B)ᵒᵖ} (f : S ⟶ T)
    (η : P.fullsubcategory.obj S) :
    ((markedMapReindexSlice sY m P σ hP).naturality f).hom.toNatTrans.app η =
      eqToHom (congrArg (fun F : P.fullsubcategory.obj T ⥤ P.fullsubcategory.obj T =>
        F.obj ((P.fullsubcategory.map f).toFunctor.obj η))
        (markedMapReindexSlice_app sY m P σ hP T)) ≫
      (markedMapReindexSliceNatObj sY m P σ hP f η).hom ≫
      eqToHom (congrArg (fun F : P.fullsubcategory.obj S ⥤ P.fullsubcategory.obj S =>
        (P.fullsubcategory.map f).toFunctor.obj (F.obj η))
        (markedMapReindexSlice_app sY m P σ hP S).symm) := by
  unfold markedMapReindexSlice
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end HodgeAtoms.Stack
