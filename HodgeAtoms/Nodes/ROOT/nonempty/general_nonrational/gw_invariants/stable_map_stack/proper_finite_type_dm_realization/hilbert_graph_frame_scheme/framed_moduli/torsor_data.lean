module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_hilbert_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.family_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_isomorphism_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.torsor_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_data
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_curve_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.curve_projection_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.torsor_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.torsor_coordinates
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false in
/-- The universal stable map over a rigidified cut of the marked Hilbert graph, pulled back to the
frame torsor, with the frame obtained from the universal line isomorphism, is the universal pair of
fine moduli data for framed stable maps. -/
theorem exists_fineModuliData_of_frame (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] {n d : ℕ}
    (hd : 3 ≤ 3 * d + n) {H : InvertibleSheaf Y.over.left}
    (hHi : H = (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
    (pol : StableMapPolarizationData Y.over H hH n d hd)
    {W : Scheme.{0}}
    {q : W ⟶ (relativeProjectiveE Base (3 * d + n - 2)).left} {r : W ⟶ Y.over.left} {w : W ⟶ Base} {hq : q ≫ (relativeProjectiveE Base (3 * d + n - 2)).hom = w}
    (hWp : IsPullback q r (relativeProjectiveE Base (3 * d + n - 2)).hom Y.over.hom)
    {hwP : IsGrothendieckProjective w} {hwF : LocallyOfFinitePresentation w}
    {hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2))) ((InvertibleSheaf.pullback r).obj H))}
    {D : Loci w (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2)))
        ((InvertibleSheaf.pullback r).obj H) hA (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).hom
      (universalIdeal W w ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2)))
        ((InvertibleSheaf.pullback r).obj H) hA
        (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val n (relativeProjectiveE Base (3 * d + n - 2)).hom (relativeProjectiveO1 Base (3 * d + n - 2)) q hq}
    {hlfp : LocallyOfFinitePresentation (pullback.snd ((universalIdeal W w
      ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2))) ((InvertibleSheaf.pullback r).obj H) hA
      (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val.subschemeι ≫ pullback.fst _ w)
        D.unmarked.inclusion)}
    {hr : r ≫ Y.over.hom = w} (cut : HilbertGraphRigidifiedCut D Y.over r hr H d)
    (U : FiberwiseStableTrivial D Y.over r hr H cut.toMarked)
    (hsheaf : ∀ (T : Over Base) (v : MarkedMapObject Y.over.hom T.hom n),
      pol.sheaf T v = stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom) H)
    (coordinates : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin ((3 * d + n - 2) + 1)) ≅
      (Scheme.Modules.pushforward (relativeProjectiveE Base (3 * d + n - 2)).hom).obj (relativeProjectiveO1 Base (3 * d + n - 2)).obj)
    (hU :
      let Q := relativeProjectiveE Base (3 * d + n - 2)
      let O1 := relativeProjectiveO1 Base (3 * d + n - 2)
      let base := testBase D cut.toMarked
      let C := U.F.curve.total
      let π := U.F.curve.toBase
      let p := U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
      let L := (InvertibleSheaf.pullback p).obj O1
      let A := stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom base) H
      let rep := relativeLineIsomorphismRepresentingData C cut.space π L A
      let F := relativeLineIsomorphismFunctor C cut.space π L A
      let G := (abelianSheafToGrpSheaf _).obj (Scheme.Gm cut.space)
      (∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ cut.space),
        Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual A)) ≅
          InvertibleSheaf.trivial (pullback π t))) ∧
      (∀ x : cut.space, ∃ V : cut.space.Opens, x ∈ V ∧ Nonempty (Over.mk V.ι ⟶ rep.1)) ∧
      (∃ (τ : Sheaf.Torsor G) (i : τ.sheaf.obj ≅ F),
        ∀ (T : Over cut.space) (g : G.obj.obj (op T)) (a : τ.sheaf.obj.obj (op T)),
          letI := τ.mulAction (op T)
          let u : Γ(T.left, ⊤)ˣ := (abelianSheafToGrpSheafObjEquiv (Scheme.Gm cut.space) (op T)).symm g
          let A_T := (Scheme.Modules.pullback (pullback.fst π T.hom)).obj A.obj
          (i.hom.app (op T) (g • a)).hom =
            (i.hom.app (op T) a).hom ≫ A_T.globalSectionsSmul ((pullback.snd π T.hom).appTop u)) ∧
      let E := relativeProjectiveCarrier Base (3 * d + n - 2)
      let J := ULift.{0} (Fin ((3 * d + n - 2) + 1))
      letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base J).property
      let chart := affineBundleBasisComparison Base E J
        (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤))
      let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
      ∃ (twist : (Scheme.Modules.pullback chart.hom).obj O1.obj ≅ Proj.twistingSheaf grading 1),
        (∀ j : Fin ((3 * d + n - 2) + 1), (twist.hom.app ⊤)
          (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ (by simp)
            ((Scheme.Modules.Hom.app (X := Base) coordinates.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin ((3 * d + n - 2) + 1)) (op ⊤) j))) =
          Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X (ULift.up j), MvPolynomial.isHomogeneous_X _ _⟩) ∧
        ∀ (T : Over cut.space) (point : T ⟶ rep.1),
          let t := T.hom ≫ base
          let pr := pullback.fst π T.hom
          let πT := pullback.snd π T.hom
          let ψ := rep.2.homEquiv point
          ∃ sq : CommSq (pr ≫ p) πT Q.hom t,
            let evaluation := (Scheme.Modules.pushforwardBaseChange sq).app O1.obj
            IsIso evaluation ∧
            ∃ frame : SheafOfModules.free (R := T.left.ringCatSheaf) (Fin ((3 * d + n - 2) + 1)) ≅
                (Scheme.Modules.pushforward πT).obj ((Scheme.Modules.pullback pr).obj A.obj),
              frame.hom =
                (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin ((3 * d + n - 2) + 1))).inv ≫
                (Scheme.Modules.pullback t).map coordinates.hom ≫ evaluation ≫
                (Scheme.Modules.pushforward πT).map
                  (((Scheme.Modules.pullbackComp pr p).inv.app O1.obj) ≫ ψ.hom)) :
    let coords := coordinates
    let rep := relativeLineIsomorphismRepresentingData U.F.curve.total cut.space U.F.curve.toBase
      ((InvertibleSheaf.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫
        projToP D)).obj (relativeProjectiveO1 Base (3 * d + n - 2)))
      (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H)
    ∃ (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol)
      (b : fine.P ⟶ Over.mk (testBase D cut.toMarked)) (a : Over.mk b.left ≅ rep.1),
      ∃ (c : fine.u_univ.of.obj.curve.total ≅ pullback U.F.curve.toBase (Over.mk b.left).hom)
        (_ : c.hom ≫ pullback.snd U.F.curve.toBase (Over.mk b.left).hom =
          fine.u_univ.of.obj.curve.toBase),
        (∀ i, fine.u_univ.of.obj.curve.marking i ≫ c.hom ≫
          pullback.fst U.F.curve.toBase (Over.mk b.left).hom = b.left ≫ U.F.curve.marking i) ∧
        c.hom ≫ pullback.fst U.F.curve.toBase (Over.mk b.left).hom ≫
            (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) =
          fine.u_univ.of.obj.map ≫ pullback.fst Y.over.hom fine.P.hom ∧
        ∃ line : (Scheme.Modules.pullback c.hom).obj
            ((Scheme.Modules.pullback (pullback.fst U.F.curve.toBase (Over.mk b.left).hom)).obj
              (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H).obj) ≅ (pol.sheaf fine.P fine.u_univ).obj,
          ∀ k : Fin (3 * d + n - 1),
            (line.hom.app ⊤) (c.hom.pullbackSectionsLE _ ⊤ ⊤ le_rfl
              ((Scheme.Modules.Hom.app (X := pullback U.F.curve.toBase (Over.mk b.left).hom)
                  (rep.2.homEquiv a.hom).hom ⊤)
                ((pullback.fst U.F.curve.toBase (Over.mk b.left).hom).pullbackSectionsLE
                  ((Scheme.Modules.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj (relativeProjectiveO1 Base (3 * d + n - 2)).obj) ⊤ ⊤ le_rfl
                  ((U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D).pullbackSectionsLE (relativeProjectiveO1 Base (3 * d + n - 2)).obj ⊤ ⊤ le_rfl ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (3 * d + n - 2 + 1)) (op ⊤) (k.cast (show 3 * d + n - 1 = 3 * d + n - 2 + 1 from by omega)))))))) =
              (Scheme.Modules.Hom.app (X := fine.P.left) fine.frame_univ.hom ⊤)
                (TauCeti.SheafOfModules.freeBasis (R := fine.P.left.sheaf)
                  (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) (ULift.up k)) := by
  have hsep : IsSeparated (relativeProjectiveE Base (3 * d + n - 2)).hom := by
    have := (relativeProjectiveE_package Base (3 * d + n - 2)).1
    infer_instance
  have h1 := exists_universal_frame_of_coordinates D cut U coordinates hU
  have h2 := coordinate_property_of_torsor D cut U coordinates hU
  exact exists_fineModuliData_of_cut (hlfp := hlfp) Y N i hd hHi hH pol hWp cut U
    coordinates h2.1 hsheaf h2.2.1 h2.2.2
    (Equiv.ulift.trans (finCongr (show 3 * d + n - 1 = 3 * d + n - 2 + 1 by omega)))
    (R := (relativeLineIsomorphismRepresentingData U.F.curve.total cut.space U.F.curve.toBase
      ((InvertibleSheaf.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj
        (relativeProjectiveO1 Base (3 * d + n - 2)))
      (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H)).1) (relativeLineIsomorphismRepresentingData U.F.curve.total cut.space U.F.curve.toBase
      ((InvertibleSheaf.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj
        (relativeProjectiveO1 Base (3 * d + n - 2)))
      (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H)).2 h1.1 h1.2.1 h1.2.2.choose h1.2.2.choose_spec

set_option cleanup.letToHave false in
/-- The same statement with every object that is built from the cut given as a variable with an
equation, so that it applies to any written form of these objects. -/
theorem exists_fineModuliData_of_frame_parts (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] {n d : ℕ}
    (hd : 3 ≤ 3 * d + n) {H : InvertibleSheaf Y.over.left}
    (hHi : H = (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
    (pol : StableMapPolarizationData Y.over H hH n d hd)
    {W : Scheme.{0}}
    {q : W ⟶ (relativeProjectiveE Base (3 * d + n - 2)).left} {r : W ⟶ Y.over.left} {w : W ⟶ Base} {hq : q ≫ (relativeProjectiveE Base (3 * d + n - 2)).hom = w}
    (hWp : IsPullback q r (relativeProjectiveE Base (3 * d + n - 2)).hom Y.over.hom)
    {hwP : IsGrothendieckProjective w} {hwF : LocallyOfFinitePresentation w}
    {hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2))) ((InvertibleSheaf.pullback r).obj H))}
    {D : Loci w (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2)))
        ((InvertibleSheaf.pullback r).obj H) hA (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).hom
      (universalIdeal W w ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2)))
        ((InvertibleSheaf.pullback r).obj H) hA
        (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val n (relativeProjectiveE Base (3 * d + n - 2)).hom (relativeProjectiveO1 Base (3 * d + n - 2)) q hq}
    {hlfp : LocallyOfFinitePresentation (pullback.snd ((universalIdeal W w
      ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2))) ((InvertibleSheaf.pullback r).obj H) hA
      (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val.subschemeι ≫ pullback.fst _ w)
        D.unmarked.inclusion)}
    {hr : r ≫ Y.over.hom = w} (cut : HilbertGraphRigidifiedCut D Y.over r hr H d)
    (U : FiberwiseStableTrivial D Y.over r hr H cut.toMarked)
    (hsheaf : ∀ (T : Over Base) (v : MarkedMapObject Y.over.hom T.hom n),
      pol.sheaf T v = stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom) H)
    (coordinates : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin ((3 * d + n - 2) + 1)) ≅
      (Scheme.Modules.pushforward (relativeProjectiveE Base (3 * d + n - 2)).hom).obj (relativeProjectiveO1 Base (3 * d + n - 2)).obj)
    (hU :
      let Q := relativeProjectiveE Base (3 * d + n - 2)
      let O1 := relativeProjectiveO1 Base (3 * d + n - 2)
      let base := testBase D cut.toMarked
      let C := U.F.curve.total
      let π := U.F.curve.toBase
      let p := U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
      let L := (InvertibleSheaf.pullback p).obj O1
      let A := stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom base) H
      let rep := relativeLineIsomorphismRepresentingData C cut.space π L A
      let F := relativeLineIsomorphismFunctor C cut.space π L A
      let G := (abelianSheafToGrpSheaf _).obj (Scheme.Gm cut.space)
      (∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ cut.space),
        Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual A)) ≅
          InvertibleSheaf.trivial (pullback π t))) ∧
      (∀ x : cut.space, ∃ V : cut.space.Opens, x ∈ V ∧ Nonempty (Over.mk V.ι ⟶ rep.1)) ∧
      (∃ (τ : Sheaf.Torsor G) (i : τ.sheaf.obj ≅ F),
        ∀ (T : Over cut.space) (g : G.obj.obj (op T)) (a : τ.sheaf.obj.obj (op T)),
          letI := τ.mulAction (op T)
          let u : Γ(T.left, ⊤)ˣ := (abelianSheafToGrpSheafObjEquiv (Scheme.Gm cut.space) (op T)).symm g
          let A_T := (Scheme.Modules.pullback (pullback.fst π T.hom)).obj A.obj
          (i.hom.app (op T) (g • a)).hom =
            (i.hom.app (op T) a).hom ≫ A_T.globalSectionsSmul ((pullback.snd π T.hom).appTop u)) ∧
      let E := relativeProjectiveCarrier Base (3 * d + n - 2)
      let J := ULift.{0} (Fin ((3 * d + n - 2) + 1))
      letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base J).property
      let chart := affineBundleBasisComparison Base E J
        (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤))
      let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
      ∃ (twist : (Scheme.Modules.pullback chart.hom).obj O1.obj ≅ Proj.twistingSheaf grading 1),
        (∀ j : Fin ((3 * d + n - 2) + 1), (twist.hom.app ⊤)
          (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ (by simp)
            ((Scheme.Modules.Hom.app (X := Base) coordinates.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin ((3 * d + n - 2) + 1)) (op ⊤) j))) =
          Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X (ULift.up j), MvPolynomial.isHomogeneous_X _ _⟩) ∧
        ∀ (T : Over cut.space) (point : T ⟶ rep.1),
          let t := T.hom ≫ base
          let pr := pullback.fst π T.hom
          let πT := pullback.snd π T.hom
          let ψ := rep.2.homEquiv point
          ∃ sq : CommSq (pr ≫ p) πT Q.hom t,
            let evaluation := (Scheme.Modules.pushforwardBaseChange sq).app O1.obj
            IsIso evaluation ∧
            ∃ frame : SheafOfModules.free (R := T.left.ringCatSheaf) (Fin ((3 * d + n - 2) + 1)) ≅
                (Scheme.Modules.pushforward πT).obj ((Scheme.Modules.pullback pr).obj A.obj),
              frame.hom =
                (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin ((3 * d + n - 2) + 1))).inv ≫
                (Scheme.Modules.pullback t).map coordinates.hom ≫ evaluation ≫
                (Scheme.Modules.pushforward πT).map
                  (((Scheme.Modules.pullbackComp pr p).inv.app O1.obj) ≫ ψ.hom))
    (f : U.F.curve.total ⟶ Y.over.left)
    (hf : f = U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked))
    (p : U.F.curve.total ⟶ (relativeProjectiveE Base (3 * d + n - 2)).left)
    (hp : p = U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)
    (A : InvertibleSheaf U.F.curve.total) (hAf : A = stableMapPolarization U.F.curve f H)
    (rep : Σ R : Over cut.space, (relativeLineIsomorphismFunctor U.F.curve.total cut.space
      U.F.curve.toBase ((InvertibleSheaf.pullback p).obj (relativeProjectiveO1 Base (3 * d + n - 2))) A).RepresentableBy R)
    (hrep : rep = relativeLineIsomorphismRepresentingData U.F.curve.total cut.space U.F.curve.toBase
      ((InvertibleSheaf.pullback p).obj (relativeProjectiveO1 Base (3 * d + n - 2))) A) :
    ∃ (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol)
      (b : fine.P ⟶ Over.mk (testBase D cut.toMarked)) (a : Over.mk b.left ≅ rep.1),
      ∃ (c : fine.u_univ.of.obj.curve.total ≅ pullback U.F.curve.toBase (Over.mk b.left).hom)
        (_ : c.hom ≫ pullback.snd U.F.curve.toBase (Over.mk b.left).hom =
          fine.u_univ.of.obj.curve.toBase),
        (∀ i, fine.u_univ.of.obj.curve.marking i ≫ c.hom ≫
          pullback.fst U.F.curve.toBase (Over.mk b.left).hom = b.left ≫ U.F.curve.marking i) ∧
        c.hom ≫ pullback.fst U.F.curve.toBase (Over.mk b.left).hom ≫
            f =
          fine.u_univ.of.obj.map ≫ pullback.fst Y.over.hom fine.P.hom ∧
        ∃ line : (Scheme.Modules.pullback c.hom).obj
            ((Scheme.Modules.pullback (pullback.fst U.F.curve.toBase (Over.mk b.left).hom)).obj
              A.obj) ≅ (pol.sheaf fine.P fine.u_univ).obj,
          ∀ k : Fin (3 * d + n - 1),
            (line.hom.app ⊤) (c.hom.pullbackSectionsLE _ ⊤ ⊤ le_rfl
              ((Scheme.Modules.Hom.app (X := pullback U.F.curve.toBase (Over.mk b.left).hom)
                  (rep.2.homEquiv a.hom).hom ⊤)
                ((pullback.fst U.F.curve.toBase (Over.mk b.left).hom).pullbackSectionsLE
                  ((Scheme.Modules.pullback p).obj (relativeProjectiveO1 Base (3 * d + n - 2)).obj) ⊤ ⊤ le_rfl
                  (p.pullbackSectionsLE (relativeProjectiveO1 Base (3 * d + n - 2)).obj ⊤ ⊤ le_rfl ((Scheme.Modules.Hom.app (X := Base) coordinates.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (3 * d + n - 2 + 1)) (op ⊤) (k.cast (show 3 * d + n - 1 = 3 * d + n - 2 + 1 from by omega)))))))) =
              (Scheme.Modules.Hom.app (X := fine.P.left) fine.frame_univ.hom ⊤)
                (TauCeti.SheafOfModules.freeBasis (R := fine.P.left.sheaf)
                  (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) (ULift.up k)) := by
  subst hf hp hAf hrep
  exact exists_fineModuliData_of_frame (hlfp := hlfp) Y N i hd hHi hH pol hWp cut U hsheaf coordinates hU

end HodgeAtoms.HilbertGraph
