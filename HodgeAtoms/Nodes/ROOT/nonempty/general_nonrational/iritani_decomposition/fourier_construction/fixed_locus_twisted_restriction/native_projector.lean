module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public section
open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

/-- Transport a family of idempotents through a comparison with a finite
locally free module, using full faithfulness only on its endomorphisms. -/
theorem bigJFixed_native_projector {A : Type*} [Category* A] {B : Type*}
    {D : Scheme.{0}} (F : A ⥤ DifferentialStackModules (schemeStack D))
    {U : A} (P : B → (U ⟶ U)) (hp : ∀ b, P b ≫ P b = P b)
    {W : D.Modules} (hW : SheafOfModules.isFiniteLocallyFree D.ringCatSheaf W)
    (e : F.obj U ≅ (normalChartEtaleModule D).obj W) :
    ∃ Q : B → (W ⟶ W), (∀ b, Q b ≫ Q b = Q b) ∧
      ∀ b, F.map (P b) ≫ e.hom = e.hom ≫ (normalChartEtaleModule D).map (Q b) := by
  have h := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree D hW hW
  choose Q hQ using fun b => h.2 (e.inv ≫ F.map (P b) ≫ e.hom)
  refine ⟨Q, fun b => h.1 ?_, fun b => ?_⟩
  · rw [Functor.map_comp, hQ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (F.map _) (F.map _), ← F.map_comp, hp]
  · rw [hQ, Iso.hom_inv_id_assoc]

end HodgeAtoms
