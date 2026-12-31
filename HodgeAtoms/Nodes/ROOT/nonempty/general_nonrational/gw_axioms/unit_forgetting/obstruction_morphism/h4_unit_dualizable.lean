module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic
import StacksFrontier.CategoryTheory.Monoidal.ProjectionFormulaDualizable
import Mathlib.CategoryTheory.MorphismProperty.Basic
import HodgeAtoms.Nodes.def.SchemeDerivedStructureSheafUnit.etale.mate

public section

open CategoryTheory MonoidalCategory
open Stacks.CategoryTheory.MonoidalProjectionFormula

namespace HodgeAtoms.Stack

/-- A strong monoidal left adjoint whose adjunction unit is invertible on
the tensor unit has invertible adjunction unit on every right-dualizable object. -/
theorem isIso_unit_of_dualizable
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)
    (K K' : C) [ExactPairing K K'] (hu : IsIso (adj.unit.app (𝟙_ C))) :
    IsIso (adj.unit.app K) := by
  let E := F.obj (𝟙_ C)
  have ht : IsIso (F.map (adj.unit.app (𝟙_ C)) ≫ adj.counit.app E) := by
    exact (congrArg (fun k : E ⟶ E => IsIso k)
      (adj.left_triangle_components (𝟙_ C))).mpr (by infer_instance)
  have hc : IsIso (adj.counit.app E) :=
    IsIso.of_isIso_comp_left (F.map (adj.unit.app (𝟙_ C))) _
  let e : K ≅ K ⊗ G.obj E :=
    (ρ_ K).symm ≪≫ whiskerLeftIso K (asIso (adj.unit.app (𝟙_ C)))
  apply (NatTrans.isIso_app_iff_of_iso adj.unit e).mpr
  exact SchemeEtaleZariski.isIso_unit_app_of_eq adj _ (projectionFormulaMap adj E K)
    (map_projectionFormulaMap_comp_counit adj E K).symm (by infer_instance)
    (isIso_projectionFormulaMap_of_exactPairing adj K K' E)

end HodgeAtoms.Stack
