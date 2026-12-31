module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.total_q_bijection_from_degreewise

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- For every smooth connected projective complex variety `X` and every smooth
connected closed subvariety `Z ⊂ X` of codimension `r ≥ 2`, with blowup
`φ : X̃ = Bl_Z X → X`, the total rational blowup decomposition map
`dec : H*(X;ℚ) ⊕ ⊕_{l=0}^{r-2} H*(Z;ℚ) → H*(X̃;ℚ)` is a Q-linear bijection
whose complexification preserves every Hodge bidegree, with the `l`-th copy of
`H*(Z;ℚ)` given the Tate twist `(-l-1)`. Hence `dec` is an isomorphism of
rational Hodge structures; its degreewise restrictions `dec_k` are the
corresponding isomorphisms in each cohomological degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism"]
theorem blowupHodgeStructureIsomorphism
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    letI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
    letI : IsProjective YX.hom := by
      dsimp [YX]
      infer_instance
    letI : Smooth YZ.hom :=
      SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
    letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ fX I.subschemeι
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    let HX := smoothProjectiveBettiHodgeStructure YX
    let HZ := smoothProjectiveBettiHodgeStructure YZ
    let HB := smoothProjectiveBettiHodgeStructure YB
    let V (Y : Over (Spec (CommRingCat.of ℂ))) :=
      ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)
    letI : FiniteDimensional ℚ (V YZ) := (componentwiseBettiHodgeFacts YZ).1
    let baseProj := LinearMap.fst ℚ (V YX) (Fin (r - 1) → V YZ)
    let excProj (l : Fin (r - 1)) :=
      LinearMap.proj l ∘ₗ LinearMap.snd ℚ (V YX) (Fin (r - 1) → V YZ)
    Function.Bijective (blowupDecompositionMap fX n r I hr hrn) ∧
    ∀ (pq : ℤ × ℤ) (ξ : ℂ ⊗[ℚ] (V YX × (Fin (r - 1) → V YZ))),
      baseProj.baseChange ℂ ξ ∈ HX.piece pq →
      (∀ l, (excProj l).baseChange ℂ ξ ∈ (tateTwist HZ (-(l.val : ℤ) - 1)).piece pq) →
      (blowupDecompositionMap fX n r I hr hrn).baseChange ℂ ξ ∈ HB.piece pq := by
  intro YX YZ YB HX HZ HB V baseProj excProj
  refine ⟨?bij, ?piece⟩
  · exact blowupDecompositionMap_bijective fX n r I hr hrn hcodim
  · exact decompositionHodgeMap fX n r I hr hrn hcodim

end HodgeAtoms
