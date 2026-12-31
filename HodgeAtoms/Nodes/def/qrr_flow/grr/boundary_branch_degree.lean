module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The Euler degree of the pullback of the target line bundle along a branch map of a geometric
fibre equals the fibre Euler degree of the corresponding branch family at the pulled-back point. -/
theorem qrrFibreBranchDegree
    (A : SmoothProjectiveComplexVariety) {n m k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {P : Fam(A.structureMap,n)} {Q : Fam(A.structureMap,m)} {D : Fam(A.structureMap,k)}
    {X : Fam(A.structureMap,k)} (g : OneNodeGlued a b e P Q D) (f : X ⟶ D)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X.base.left)
    (H : InvertibleSheaf A.scheme) :
    let t := s ≫ f.base.left
    let u := t ≫ g.baseLeft.inv.left
    let C := (X.fiber.of.obj.pullback s).curve
    let P₀ := (P.fiber.of.obj.pullback u).curve
    let π := pullback.fst X.fiber.of.obj.curve.toBase s
    let p := pullback.fst P.fiber.of.obj.curve.toBase u
    let L := (InvertibleSheaf.pullback
      (π ≫ X.fiber.of.obj.map ≫ pullback.fst A.structureMap X.base.hom)).obj H
    letI : P₀.total.Over (Spec (.of K)) := ⟨P₀.toBase⟩
    ∀ l : P₀.total ⟶ C.total, l ≫ π ≫ markedMapCurveMap f = p ≫ g.left →
      ((InvertibleSheaf.pullback l).obj L).eulerDegree K =
        HilbertGraph.fiberEulerDegree P.fiber.of.obj.curve.toBase
          (P.fiber.of.obj.map ≫ pullback.fst A.structureMap P.base.hom) H K u := by
  refine fun l hl => ?_
  have hcart := (markedMapCurveMap_cartesian f).2.2
  have key : l ≫ pullback.fst X.fiber.of.obj.curve.toBase s ≫
        X.fiber.of.obj.map ≫ pullback.fst A.structureMap X.base.hom =
      pullback.fst P.fiber.of.obj.curve.toBase
          ((s ≫ f.base.left) ≫ g.baseLeft.inv.left) ≫
        P.fiber.of.obj.map ≫ pullback.fst A.structureMap P.base.hom := by
    have h := congrArg
      (· ≫ D.fiber.of.obj.map ≫ pullback.fst A.structureMap D.base.hom) hl
    simp only [Category.assoc] at h
    rw [hcart, g.left_map] at h
    exact h
  rw [HilbertGraph.fiberEulerDegree_def]
  simp only [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp]
  rw [key]

end HodgeAtoms
