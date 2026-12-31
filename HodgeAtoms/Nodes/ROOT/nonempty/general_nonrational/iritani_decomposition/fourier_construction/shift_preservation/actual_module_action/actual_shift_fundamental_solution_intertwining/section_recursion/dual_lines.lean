module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.matrix_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.Modules.Reflexive
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.def.equivariant_normal_bundle.dual_weight_support
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry Opposite
namespace HodgeAtoms
/-- A contravariant additive functor sends a finite sum to the sum of its values. -/
theorem seidelOpSum {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (P : Cᵒᵖ ⥤ D) [P.Additive] {J : Type} [Fintype J] (L : J → C)
    [HasBiproduct L] [HasBiproduct (fun j => P.obj (op (L j)))] :
    Nonempty (P.obj (op (⨁ L)) ≅ ⨁ fun j => P.obj (op (L j))) := by
  classical
  let A := fun j => P.obj (op (L j))
  have ht : ∑ j, (biproduct.ι L j).op ≫ (biproduct.π L j).op = 𝟙 _ := by
    simp_rw [← op_comp, ← op_sum, biproduct.total, op_id]
  obtain ⟨hi,ho,hr⟩ := seidelMapBasis P (A := fun j => op (L j))
    (fun j => (biproduct.π L j).op) (fun j => (biproduct.ι L j).op)
    (fun j => by rw [← op_comp]; simp) (fun j k h => by rw [← op_comp]; simp [h.symm]) ht
  obtain ⟨e,_⟩ := seidelMatrixIso (A := A) _ _ hi ho hr (biproduct.ι A) (biproduct.π A)
    (fun j => by simp) (fun j k h => by simp [h]) biproduct.total (fun j => Iso.refl _)
  exact ⟨e⟩

/-- Dualizing a splitting of the pulled-back dual bundle gives a splitting
of the pulled-back bundle by the corresponding dual lines. -/
theorem seidelDualLines {X Y : Scheme.{0}} (b : X ⟶ Y) (V : FiniteLocallyFreeSheaf Y)
    {J : Type} [Fintype J] (L : J → InvertibleSheaf X)
    (e : (Scheme.Modules.pullback b).obj V.dual.obj ≅ ⨁ fun j => (L j).obj) :
    Nonempty ((Scheme.Modules.pullback b).obj V.obj ≅ ⨁ fun j => (L j).dual.obj) := by
  classical
  let W := (FiniteLocallyFreeSheaf.pullback b).obj V
  let P : X.Modulesᵒᵖ ⥤ X.Modules := (MonoidalClosed.internalHom (C := X.Modules)).flip.obj (𝟙_ X.Modules)
  have : P.Additive := by
    constructor
    intro A B f g
    exact pre_add_app_unit f.unop g.unop
  have d : W.obj ≅ P.obj (op W.dual.obj) := Scheme.Modules.IsReflexive.doubleDualIso W.obj
  let k := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso b V)
  have a : W.dual.obj ≅ ⨁ fun j => (L j).obj := by
    rw [← FiniteLocallyFreeSheaf.pullback_obj_obj] at e
    exact k.symm ≪≫ e
  refine ⟨?_ ≪≫ d ≪≫ P.mapIso a.symm.op ≪≫ ?_⟩
  · rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
  · let h := Classical.choice (seidelOpSum P (fun j => (L j).obj))
    simp_rw [InvertibleSheaf.dual_obj]
    exact h
end HodgeAtoms
