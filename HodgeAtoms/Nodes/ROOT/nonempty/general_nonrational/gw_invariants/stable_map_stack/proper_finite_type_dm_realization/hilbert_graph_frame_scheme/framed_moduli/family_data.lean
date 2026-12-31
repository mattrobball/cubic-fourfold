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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.torsor_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.torsor_coordinates
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false in
/-- The fine moduli scheme of framed maps for an arbitrary family `U` with the property of the
frame torsor and coordinates `coordinates` with that property. -/
theorem exists_fineModuliData_of_family (Y : SmoothProjectiveComplexVariety) (N : ℕ)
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
    (agree : ∀ {Q C CT V S : Scheme.{0}} {m l : ℕ}
        (p : C ⟶ Q) (pr : CT ⟶ C) (c : V ⟶ CT) (q : Q ⟶ Base) (π : V ⟶ S)
        (O : Q.Modules) (A : C.Modules) (A' : V.Modules)
        (coords : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin m) ≅
          (Scheme.Modules.pushforward q).obj O)
        (frame : SheafOfModules.free (R := S.ringCatSheaf) (ULift.{0} (Fin l)) ≅
          (Scheme.Modules.pushforward π).obj A')
        (ψ : (Scheme.Modules.pullback pr).obj ((Scheme.Modules.pullback p).obj O) ≅
          (Scheme.Modules.pullback pr).obj A)
        (line : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback pr).obj A) ≅ A')
        (index : Fin l → Fin m), Prop)
    (hagree : @agree = fun {Q C CT V S : Scheme.{0}} {m l : ℕ}
        (p : C ⟶ Q) (pr : CT ⟶ C) (c : V ⟶ CT) (q : Q ⟶ Base) (π : V ⟶ S)
        (O : Q.Modules) (A : C.Modules) (A' : V.Modules)
        (coords : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin m) ≅
          (Scheme.Modules.pushforward q).obj O)
        (frame : SheafOfModules.free (R := S.ringCatSheaf) (ULift.{0} (Fin l)) ≅
          (Scheme.Modules.pushforward π).obj A')
        (ψ : (Scheme.Modules.pullback pr).obj ((Scheme.Modules.pullback p).obj O) ≅
          (Scheme.Modules.pullback pr).obj A)
        (line : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback pr).obj A) ≅ A')
        (index : Fin l → Fin m) =>
      ∀ k, let x := (Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
                   (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin m) (op ⊤) (index k))
           let y := (Scheme.Modules.Hom.app (X := CT) ψ.hom ⊤)
             (pr.pullbackSectionsLE ((Scheme.Modules.pullback p).obj O) ⊤ ⊤ le_rfl
               (p.pullbackSectionsLE O ⊤ ⊤ le_rfl x))
           (line.hom.app ⊤) (c.pullbackSectionsLE _ ⊤ ⊤ le_rfl y) =
             (Scheme.Modules.Hom.app (X := S) frame.hom ⊤)
               (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) (ULift.{0} (Fin l)) (op ⊤) (ULift.up k)))
    (idx : Fin (3 * d + n - 1) → Fin (3 * d + n - 2 + 1))
    (hidx : idx = fun k => k.cast (show 3 * d + n - 1 = 3 * d + n - 2 + 1 from by omega)) :
    let π := U.F.curve.toBase
    let B := Over.mk (testBase D cut.toMarked)
    let p := U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
    let L := (InvertibleSheaf.pullback p).obj (relativeProjectiveO1 Base (3 * d + n - 2))
    let f := U.F.map ≫ pullback.fst Y.over.hom B.hom
    let A := stableMapPolarization U.F.curve f H
    let rep := relativeLineIsomorphismRepresentingData U.F.curve.total cut.space π L A
    ∃ (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
        letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
        IsVeryAmple K (pullback Y.over.hom s)
          ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
      (pol : StableMapPolarizationData Y.over H hH n d hd),
      (∀ (T : Over Base) (v : MarkedMapObject Y.over.hom T.hom n),
        pol.sheaf T v = stableMapPolarization v.of.obj.curve
          (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom) H) ∧
      ∃ (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol)
        (b : fine.P ⟶ B) (a : Over.mk b.left ≅ rep.1),
        let T := Over.mk b.left
        let v := fine.u_univ.of.obj
        let πT := pullback.snd π T.hom
        let pr := pullback.fst π T.hom
        let coordinates := coordinates
        let ψ := rep.2.homEquiv a.hom
        ∃ (c : v.curve.total ≅ pullback π T.hom)
          (hc : c.hom ≫ πT = v.curve.toBase),
          (∀ i, v.curve.marking i ≫ c.hom ≫ pr = b.left ≫ U.F.curve.marking i) ∧
          c.hom ≫ pr ≫ f = v.map ≫ pullback.fst Y.over.hom fine.P.hom ∧
          ∃ line : (Scheme.Modules.pullback c.hom).obj
              ((Scheme.Modules.pullback pr).obj A.obj) ≅ (pol.sheaf fine.P fine.u_univ).obj,
            agree p pr c.hom (relativeProjectiveE Base (3 * d + n - 2)).hom
              v.curve.toBase _ A.obj _ coordinates fine.frame_univ ψ line
              idx := by
  subst hagree hidx
  intro π B p L f A rep
  refine ⟨hH, pol, hsheaf, ?_⟩
  exact exists_fineModuliData_of_frame_parts (hlfp := hlfp) Y N i hd hHi hH pol hWp cut U hsheaf
    coordinates hU f rfl p rfl A rfl rep rfl

end HodgeAtoms.HilbertGraph
