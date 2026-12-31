module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.affine_projection_chart_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.chart_projection.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open scoped SymmetricAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Affine charts for the expansion in any presentation of its module.
A generating pair gives two charts covering the bundle. -/
theorem expansionSheaf_affineCharts {X : Scheme.{u}} [IsAffine X]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    {M : Type u} [AddCommGroup M] [Module Γ(X, ⊤) M]
    (e : M ≃ₗ[Γ(X, ⊤)] expansionModule Γ(X, ⊤) (I.sections ⊤) (J.sections ⊤)) :
    let R := Γ(X, ⊤)
    let B := fun s : M => SymmetricAlgebra R M ⧸ Ideal.span {SymmetricAlgebra.ι R M s - 1}
    ∃ j : ∀ s : M, Spec (CommRingCat.of (B s)) ⟶ projectiveBundle X (expansionSheaf X I J),
      (∀ s, IsOpenImmersion (j s)) ∧
      (∀ s, j s ≫ projectiveBundle.projection X (expansionSheaf X I J) ≫ X.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (algebraMap R (B s)))) ∧
      ∀ a b : M, Submodule.span R ({a, b} : Set M) = ⊤ →
        ∀ x, x ∈ Set.range (j a) ∨ x ∈ Set.range (j b) := by
  obtain ⟨_, _, c, _⟩ := expansionSheafSections_affine I J
  obtain ⟨i, hi⟩ := affineProjectionChart_grading (expansionSheaf X I J) (e.trans c)
  let U := fun s : M =>
    Proj.basicOpen (SymmetricAlgebra.grading Γ(X, ⊤) M) (SymmetricAlgebra.ι Γ(X, ⊤) M s)
  let k := fun s : M => symmetricAlgebraChartIsoSpec (R := Γ(X, ⊤)) s
  let j := fun s : M => (k s).inv ≫ (U s).ι ≫ i.inv
  refine ⟨j, fun s => ?_, fun s => ?_, ?_⟩
  · unfold j
    infer_instance
  · unfold j
    rw [Category.assoc, Category.assoc, ← hi, i.inv_hom_id_assoc]
    exact symmetricAlgebraChartIsoSpec_inv_proj (R := Γ(X, ⊤)) s
  · intro a b hab x
    have cover : U a ⊔ U b = ⊤ := twoGenerator_basicOpen_sup_eq_top a b hab
    have hx : i.hom x ∈ U a ⊔ U b := by rw [cover]; trivial
    have lift (s : M) (hs : i.hom x ∈ U s) : x ∈ Set.range (j s) := by
      have hyRange : i.hom x ∈ Set.range (U s).ι := by rw [(U s).range_ι]; exact hs
      obtain ⟨y, hy⟩ := hyRange
      refine ⟨(k s).hom y, ?_⟩
      change ((k s).hom ≫ (k s).inv ≫ (U s).ι ≫ i.inv) y = x
      rw [Iso.hom_inv_id_assoc, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply,
        i.hom_inv_id]
      rfl
    exact (TopologicalSpace.Opens.mem_sup.mp hx).imp (lift a) (lift b)

end HodgeAtoms.Stack
