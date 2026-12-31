module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- Tensoring a coproduct of units on the right gives copies of the right factor. -/
theorem tensorUnitCoproductIso {C : Type*} [Category* C] [MonoidalCategory C]
    (I : Type*) [HasCoproductsOfShape I C] (H : C)
    [PreservesColimit (Discrete.functor (fun _ : I => 𝟙_ C)) (tensorRight H)] :
    ∃ e : (∐ fun _ : I => H) ≅ (∐ fun _ : I => 𝟙_ C) ⊗ H,
      ∀ i, Sigma.ι (fun _ : I => H) i ≫ e.hom =
        (λ_ H).inv ≫ (Sigma.ι (fun _ : I => 𝟙_ C) i ▷ H) := by
  let V := fun _ : I => 𝟙_ C
  let u : (∐ fun _ : I => H) ≅ ∐ fun i => (tensorRight H).obj (V i) :=
    Sigma.mapIso (fun _ => (λ_ H).symm)
  refine ⟨u ≪≫ (PreservesCoproduct.iso (tensorRight H) V).symm,fun i => ?_⟩
  simp only [u, Iso.trans_hom, Iso.symm_hom, Sigma.ι_mapIso_hom_assoc,
    PreservesCoproduct.iso_inv, ι_comp_sigmaComparison]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The free group-algebra module tensored with H is the coproduct of copies of H,
with the canonical monomial inclusions. -/
theorem dmOrbitTensorCofan (r : ℕ) (X : StackInGroupoids.{0})
    (H : DifferentialStackModules X) :
    let I : Type := TauCeti.SplitTorus.characterGroup (Fin r)
    ∃ e : (∐ fun _ : ULift.{1} I => H) ≅ groupAlgebraSheaf X r ⊗ H,
      ∀ i : I, Sigma.ι (fun _ : ULift.{1} I => H) ⟨i⟩ ≫ e.hom =
        (λ_ H).inv ≫ (groupAlgebraCoordIncl X r i ▷ H) := by
  intro I
  let : MonoidalClosed (DifferentialStackModules X) :=
    TauCeti.SheafOfModules.monoidalClosed (structureSheafCommRing X.toSchPseudofunctor)
  let eRL : tensorRight H ≅ tensorLeft H :=
    NatIso.ofComponents (fun A => β_ A H) (fun g => BraidedCategory.braiding_naturality_left g H)
  have : PreservesColimitsOfSize.{1,1} (tensorLeft H) :=
    (ihom.adjunction H).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{1,1} (tensorRight H) :=
    preservesColimits_of_natIso eRL.symm
  have hc := tensorUnitCoproductIso (ULift.{1} I) H
  refine ⟨hc.choose,fun i => ?_⟩
  rw [groupAlgebraCoordIncl_def]
  exact hc.choose_spec ⟨i⟩

end HodgeAtoms
