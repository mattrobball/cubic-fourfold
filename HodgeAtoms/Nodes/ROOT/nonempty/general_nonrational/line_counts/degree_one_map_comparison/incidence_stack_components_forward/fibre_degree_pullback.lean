module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

noncomputable section

/-- If the source curve of a marked map `η` over `Spec ℂ` is the pullback of the source curve
of a marked map `ξ` over `T` along a complex point `s` of `T`, and the induced map to the
target commutes, then the fibre degree of the pullback of `ξ` along `s` equals the fibre degree
of `η`. -/
theorem markedMapFibreDegree_of_cartesian {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ))
    {n m : ℕ} {T : Over (Spec (.of ℂ))} (ξ : MarkedMapObject sY T.hom n)
    (s : ComplexPoint T) (η : MarkedMapObject sY (𝟙 (Spec (.of ℂ))) m)
    (k : η.of.obj.curve.total ⟶ ξ.of.obj.curve.total)
    (hp : IsPullback k η.of.obj.curve.toBase ξ.of.obj.curve.toBase s.left)
    (hf : k ≫ ξ.of.obj.map ≫ pullback.fst sY T.hom = η.of.obj.map ≫ pullback.fst sY _) :
    markedMapFibreDegree Y sY n ((markedMapPull sY n s).obj ξ) =
      markedMapFibreDegree Y sY m η := by
  symm
  refine markedMapFibreDegree_eq_of_source_curve_iso Y sY m n (η := η)
    (η' := (markedMapPull sY n s).obj ξ) (Over.isoMk hp.isoPullback hp.isoPullback_hom_snd)
    ?_
  ext1
  change hp.isoPullback.hom ≫ ((markedMapPull sY n s).obj ξ).of.obj.map ≫
      pullback.fst sY (𝟙 (Spec (.of ℂ))) =
    η.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ)))
  have hmap := HilbertGraph.markedMapPull_map_fst (sY := sY) (n := n) s ξ
  have hmap' :
      ((markedMapPull sY n s).obj ξ).of.obj.map ≫
          pullback.fst sY (𝟙 (Spec (.of ℂ))) =
        pullback.fst ξ.of.obj.curve.toBase s.left ≫ ξ.of.obj.map ≫
          pullback.fst sY T.hom :=
    hmap
  have hfst :
      hp.isoPullback.hom ≫ pullback.fst ξ.of.obj.curve.toBase s.left = k :=
    hp.isoPullback_hom_fst
  calc
    hp.isoPullback.hom ≫ ((markedMapPull sY n s).obj ξ).of.obj.map ≫
        pullback.fst sY (𝟙 (Spec (.of ℂ)))
        = hp.isoPullback.hom ≫
            (pullback.fst ξ.of.obj.curve.toBase s.left ≫ ξ.of.obj.map ≫
              pullback.fst sY T.hom) :=
          congrArg (fun g => hp.isoPullback.hom ≫ g) hmap'
    _ = (hp.isoPullback.hom ≫ pullback.fst ξ.of.obj.curve.toBase s.left) ≫
            ξ.of.obj.map ≫ pullback.fst sY T.hom :=
          (Category.assoc _ _ _).symm
    _ = k ≫ ξ.of.obj.map ≫ pullback.fst sY T.hom :=
          congrArg (fun g => g ≫ (ξ.of.obj.map ≫ pullback.fst sY T.hom)) hfst
    _ = η.of.obj.map ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))) := hf

end

end HodgeAtoms.Stack
