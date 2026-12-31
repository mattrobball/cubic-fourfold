module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.Concepts.fixed_full_obstruction_weight_zero_morphism_public.fixedFullObstructionWeightZeroMorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

variable {X F S B : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hS : IsAlgebraicStack S} {hB : IsAlgebraicStack B}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom F B}
    (i : StackInGroupoids.Hom F X) (b : StackInGroupoids.Hom B S)
    (cell : (i ≫ f : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ g ≫ b)
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation g)
    {K : DerivedCategory (DifferentialStackModules X)}
    (φ : K ⟶ A.cotangentObject hX hS)
    {r : ℕ} {projector : TauCeti.SplitTorus.characterGroup (Fin r) →
      ((dmStackDerivedPullback i hX hF).obj K ⟶ (dmStackDerivedPullback i hX hF).obj K)}
    (W : SplitTorusWeightProjectorSplitting r hF ((dmStackDerivedPullback i hX hF).obj K)
      projector)


/-- Projecting the full fixed morphism to the truncation agrees with first
truncating the ambient obstruction morphism and then taking the fixed map. -/
@[blueprint "fixed_full_obstruction_truncation"]
theorem fixedFullObstructionTruncation :
    fixedObstructionWeightZeroMorphism (hB := hB) i b cell A C
      (φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) W =
      fixedFullObstructionWeightZeroMorphism (hB := hB) i b cell A C φ W ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ := by
  let pull := dmStackDerivedPullback i hX hF
  let t := DerivedCategory.TStructure.t (C := DifferentialStackModules F)
  let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app (A.cotangentObject hX hS)
  let _ : IsIso ((t.truncGE (-1)).map (pull.map π)) :=
    dmDerivedPullbackTruncatedProjection i hX hF _ (-1)
  let cot := (RelativeDmCotangentDescent hX hF hS hB f g i b cell A C).val
  change (W.split 1).i ≫ pull.map (φ ≫ π) ≫ (t.truncGEπ (-1)).app _ ≫
    inv ((t.truncGE (-1)).map (pull.map π)) ≫ (t.truncGE (-1)).map cot =
      ((W.split 1).i ≫ pull.map φ ≫ cot) ≫ (t.truncGEπ (-1)).app _
  rw [pull.map_comp]
  simp only [Category.assoc]
  rw [← t.truncGEπ_naturality_assoc (-1) (pull.map π)]
  simp only [IsIso.hom_inv_id_assoc, t.truncGEπ_naturality]
  let ε := (t.truncGEπ (-1)).app (C.cotangentObject hF hB)
  exact ((Category.assoc (W.split 1).i (pull.map φ ≫ cot) ε).trans
    (congrArg (fun h => (W.split 1).i ≫ h) (Category.assoc (pull.map φ) cot ε))).symm

end HodgeAtoms
