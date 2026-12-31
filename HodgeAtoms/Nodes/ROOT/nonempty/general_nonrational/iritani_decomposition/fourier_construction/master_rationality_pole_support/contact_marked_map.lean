module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_base_change
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The marked contact condition is unchanged by a family pullback followed by an
action preserving the target divisor and an isomorphism of marked maps. -/
theorem contactOrderGe_markedMap {S : Scheme.{u}} {Y U V : Over S} {n : ℕ}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}} (A : TargetPresheafAction Y.hom G)
    (D : Y.left.IdealSheafData) (hD : D.IsEffectiveCartier) (a : V ⟶ U)
    (g : G.obj (op V))
    (hg : D.comap ((A.act V g).hom ≫ pullback.fst Y.hom V.hom) =
      D.comap (pullback.fst Y.hom V.hom))
    (z : MarkedMapObject Y.hom U.hom n) (w : MarkedMapObject Y.hom V.hom n)
    (i : (markedMapPull Y.hom n a ⋙ markedMapPostcompAct A n V g).obj z ⟶ w)
    (idx : Fin n) (j : ℕ) (t : V.left) :
    HasContactOrderGe w.of.obj.curve idx (w.of.obj.map ≫ pullback.fst Y.hom V.hom) D j t ↔
      HasContactOrderGe z.of.obj.curve idx (z.of.obj.map ≫ pullback.fst Y.hom U.hom) D j
        (a.left t) := by
  let z' := (markedMapPull Y.hom n a).obj z
  let e := (ObjectProperty.ι _ ⋙ PrestableMap.toCurve).mapIso i.iso
  have hi : e.hom.hom ≫ w.of.obj.map = z'.of.obj.map ≫ (A.act V g).hom :=
    i.iso.hom.hom.hom_comp_map
  refine Iff.trans ?_ (contactOrderGe_baseChange z.of.obj.curve idx
    (z.of.obj.map ≫ pullback.fst Y.hom U.hom) D hD j a.left t)
  rw [← HilbertGraph.markedMapPull_map_fst Y.hom n a z]
  refine (contactOrderGe_invariant e idx (z'.of.obj.map ≫ pullback.fst Y.hom V.hom)
    (w.of.obj.map ≫ pullback.fst Y.hom V.hom) D hD ?_ j t).symm
  rw [← Category.assoc, hi, Category.assoc, Scheme.IdealSheafData.comap_comp D z'.of.obj.map,
    Scheme.IdealSheafData.comap_comp D z'.of.obj.map, hg]

end HodgeAtoms
