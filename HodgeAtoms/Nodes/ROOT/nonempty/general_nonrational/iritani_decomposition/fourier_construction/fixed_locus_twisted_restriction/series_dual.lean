module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_dual_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public import Mathlib.Data.Fin.Rev
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Dualize the normalization triangle with the given restrictions and undo
the backwards indexing on the nodes. -/
theorem bigJFixed_series_dual {Q : StackInGroupoids.{0}} {n : ℕ}
    {W : D[Q]} {F : Fin (n+1) → D[Q]} {N : Fin n → D[Q]}
    (s : ∀ i, W ⟶ F i) {b : ⨁ F ⟶ ⨁ N} {δ : ⨁ N ⟶ W⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biproduct.lift s) b δ ∈ distTriang D[Q]) :
    Nonempty (complexDual (⨁ N) ≅ ⨁ fun j => complexDual (N (Fin.revPerm j))) ∧
    ∃ (a : complexDual (⨁ N) ⟶ ⨁ (fun i => complexDual (F i)))
      (v : complexDual W ⟶ (complexDual (⨁ N))⟦(1 : ℤ)⟧),
      Triangle.mk a (biproduct.desc (fun i => complexDualMap (s i))) v ∈ distTriang D[Q] := by
  obtain ⟨e,he,-⟩ := bigJFixed_complexDual_sum F
  obtain ⟨k,-,-⟩ := bigJFixed_complexDual_sum N
  refine ⟨⟨k.symm ≪≫ (biproduct.reindex Fin.revPerm (fun i => complexDual (N i))).symm⟩,?_⟩
  have eq : biproduct.desc (fun i => complexDualMap (s i)) =
      e.hom ≫ complexDualMap (biproduct.lift s) := by
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc,← Category.assoc,he,← complexDualMap_comp,biproduct.lift_π]
  obtain ⟨v,hv⟩ := (derivedSheaf_dual_triangle Ret[Q] (𝟙_ D[Q])).2 _ h
  rw [eq]
  refine ⟨complexDualMap b ≫ e.inv,v,?_⟩
  change Triangle.mk (complexDualMap b) (complexDualMap (biproduct.lift s)) v ∈ distTriang D[Q] at hv
  refine isomorphic_distinguished _ hv _ (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_)
  all_goals simp

end HodgeAtoms.Stack
