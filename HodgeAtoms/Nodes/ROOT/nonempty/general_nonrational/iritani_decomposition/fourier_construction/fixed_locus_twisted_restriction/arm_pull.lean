module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import TauCeti.Topology.ConnectedComponents
public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack Pseudofunctor.CoGrothendieck
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The singleton condition at an attaching point is preserved on
passing to a further chart through the same point. -/
theorem bigJFixed_arm_pull {S Y : Scheme.{0}} {f : Y ⟶ S}
    {U V W : Over S} {n : ℕ} (F : MarkedMapObject f U.hom n)
    (v : V ⟶ U) (s : W ⟶ V) (r : W ⟶ U) (h : s ≫ v = r)
    (Z : Set Y) (a : Fin n) (y : W.left) :
    let single := fun (X : MarkedMapObject f W.hom n) =>
      let t := X.of.obj.curve.marking a y
      connectedComponentIn ((X.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z) t = {t}
    single ((markedMapPull f n r).obj F) →
    single ((markedMapPull f n s).obj ((markedMapPull f n v).obj F)) := by
  subst r
  intro single hx
  let X := (markedMapPull f n (s ≫ v)).obj F
  let M := (markedMapPull f n s).obj ((markedMapPull f n v).obj F)
  let φ : M ⟶ X := (markedMapPullComp f n v s).inv.app F
  let u : M.of.obj.curve.total ≅ X.of.obj.curve.total :=
    { hom := φ.iso.hom.hom.curve.hom
      inv := φ.iso.inv.hom.curve.hom
      hom_inv_id := congrArg (fun t => t.hom.curve.hom) φ.iso.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom.curve.hom) φ.iso.inv_hom_id }
  let g := X.of.obj.map ≫ pullback.fst _ _
  let x := X.of.obj.curve.marking a y
  let z := M.of.obj.curve.marking a y
  have hz : u.hom z = x :=
    congrArg (fun k : W.left ⟶ X.of.obj.curve.total => k y)
      (φ.iso.hom.hom.curve.marking_comp_hom a)
  have eq : M.of.obj.map ≫ pullback.fst _ _ = u.hom ≫ g := by
    unfold g
    rw [← Category.assoc,show u.hom ≫ X.of.obj.map = M.of.obj.map from
      φ.iso.hom.hom.hom_comp_map]
  change connectedComponentIn (g ⁻¹' Z) x = {x} at hx
  change connectedComponentIn ((M.of.obj.map ≫ pullback.fst _ _) ⁻¹' Z) z = {z}
  rw [eq]
  change connectedComponentIn (u.hom ⁻¹' (g ⁻¹' Z)) z = {z}
  apply Set.image_injective.mpr u.hom.isClosedEmbedding.injective
  rw [u.hom.isClosedEmbedding.isInducing.image_connectedComponentIn_preimage,
    Set.image_singleton,hz,hx]
  rw [hz,hx]
  exact Set.singleton_subset_iff.mpr ⟨z,hz⟩
end HodgeAtoms
