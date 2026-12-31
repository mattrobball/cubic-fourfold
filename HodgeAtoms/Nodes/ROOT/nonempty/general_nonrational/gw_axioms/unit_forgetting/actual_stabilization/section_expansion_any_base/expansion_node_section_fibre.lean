module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import StacksFrontier.AlgebraicGeometry.Smooth.SmoothAtSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_coord_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_node_pullback

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti Stacks.InfinitesimalLifting

/-- The expansion sheaf on the model is free of rank two after pulling
back along any field-valued point of the section at a node. -/
theorem expansionSheaf_nodeSection_fibre (A : Type u) [CommRing A] (a b : A)
    [(nodeAlgebraSectionSpec A a b).ker.sheaf.IsFinitePresentation]
    [(⊤ : (Spec (.of (NodeAlgebra A (a * b)))).IdealSheafData).sheaf.IsFinitePresentation]
    {K : Type u} [Field K] (y : Spec (.of K) ⟶ Spec (.of A))
    (hn : ¬ SmoothAt (Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b)))))
      ((y ≫ nodeAlgebraSectionSpec A a b) (IsLocalRing.closedPoint K))) :
    Nonempty ((Scheme.Modules.pullback (y ≫ nodeAlgebraSectionSpec A a b)).obj
      (expansionSheaf _ (nodeAlgebraSectionSpec A a b).ker ⊤) ≅
        Scheme.Modules.unit (Spec (.of K)) ⊞ Scheme.Modules.unit (Spec (.of K))) := by
  let R := NodeAlgebra A (a * b)
  let σ := NodeAlgebra.lift (a * b) a b (by simp)
  let φ : R →+* K := (Spec.preimage y).hom.comp σ.toRingHom
  have he : y ≫ nodeAlgebraSectionSpec A a b = Spec.map (CommRingCat.ofHom φ) := by
    rw [nodeAlgebraSectionSpec_eq]
    change y ≫ _ = Spec.map (CommRingCat.ofHom σ.toRingHom ≫ Spec.preimage y)
    rw [Spec.map_comp, Spec.map_preimage]
  rw [he] at hn ⊢
  have h := nodeChart_coord_eq_zero (a * b) φ hn
  have hs (c : A) : φ (algebraMap A R c) = (Spec.preimage y).hom c := by
    change (Spec.preimage y).hom (σ (algebraMap A R c)) = _
    rw [σ.commutes, Algebra.algebraMap_self_apply]
  apply expansionSheaf_node_pullback A a b φ (h 0) (h 1)
  · rw [hs, ← h 0]
    exact congrArg (Spec.preimage y).hom (NodeAlgebra.lift_coord_zero (a * b) a b
      (by simp)).symm
  · rw [hs, ← h 1]
    exact congrArg (Spec.preimage y).hom (NodeAlgebra.lift_coord_one (a * b) a b
      (by simp)).symm

end HodgeAtoms.Stack
