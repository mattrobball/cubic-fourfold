module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The frame scheme of the universal marked Hilbert graph. Its points are actual
line isomorphisms from the graph hyperplane bundle to the stable-map polarization. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme"]
def hilbertGraphFrameScheme (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n) :
    Over Base :=
  let overCut
    {W S : Scheme.{0}} {w : W ⟶ Base} {s : S ⟶ Base}
    {I : (pullback s w).IdealSheafData} {n d e : ℕ}
    {q : W ⟶ (relativeProjectiveE Base e).left}
    {hq : q ≫ (relativeProjectiveE Base e).hom = w}
    (D : Loci w s I n (relativeProjectiveE Base e).hom (relativeProjectiveO1 Base e) q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    {Y : Over Base} {r : W ⟶ Y.left} {hr : r ≫ Y.hom = w}
    {H : InvertibleSheaf Y.left} (cut : HilbertGraphRigidifiedCut D Y r hr H d) :
      Over Base :=
    let U := (frameTorsor D cut).choose
    let B := Over.mk (testBase D cut.toMarked)
    let p := U.iso.hom ≫ Limits.pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
    let L := (InvertibleSheaf.pullback p).obj (relativeProjectiveO1 Base e)
    let f := U.F.map ≫ Limits.pullback.fst Y.hom B.hom
    let A := stableMapPolarization U.F.curve f H
    let π := U.F.curve.toBase
    let rep := relativeLineIsomorphismRepresentingData U.F.curve.total cut.space π L A
    Over.mk (rep.1.hom ≫ B.hom)
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  have geom : IsGrothendieckProjective Y.over.hom ∧ (LineBundleClass.mk H).IsAmple := by
    as_aux_lemma =>
      obtain ⟨hY, hA, _⟩ := framedModuli Y N j n d hd
      exact ⟨hY, hA⟩
  letI := geom.1
  let D := hilbertGraphLoci Y.over H geom.2 n d hd
  letI := D.unmarked.locallyOfFinitePresentation
  let cut := hilbertGraphRigidifiedCut Y.over N j.left j.w geom.2 n d hd
  overCut D cut

/-- The frame scheme is the relative line-isomorphism representing scheme over the
test base of the rigidified cut, as in `framedModuli`. -/
theorem hilbertGraphFrameScheme_eq (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (hY : IsGrothendieckProjective Y.over.hom)
    (hA : (LineBundleClass.mk
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)).IsAmple) :
    letI := hY
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let D := hilbertGraphLoci Y.over H hA n d hd
    letI := D.unmarked.locallyOfFinitePresentation
    let cut := hilbertGraphRigidifiedCut Y.over N j.left j.w hA n d hd
    let U := (frameTorsor D cut).choose
    let B := Over.mk (testBase D cut.toMarked)
    let p := U.iso.hom ≫ Limits.pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
    let L := (InvertibleSheaf.pullback p).obj (relativeProjectiveO1 Base (3 * d + n - 2))
    let f := U.F.map ≫ pullback.fst Y.over.hom B.hom
    let A := stableMapPolarization U.F.curve f H
    let π := U.F.curve.toBase
    let rep := relativeLineIsomorphismRepresentingData U.F.curve.total cut.space π L A
    hilbertGraphFrameScheme Y N j n d hd = Over.mk (rep.1.hom ≫ B.hom) := by
  unfold hilbertGraphFrameScheme
  rfl

end HodgeAtoms.HilbertGraph
