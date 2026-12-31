module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_sections

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

--PROF
set_option profiler true

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- For a universal stable map with the properties of the frame torsor, the scheme of line isomorphisms
carries the frame given by the pulled back coordinates and the universal line isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.torsor_frame"]
theorem exists_universal_frame_of_torsor
    {W S : Scheme.{0}} {w : W ⟶ Base} {s : S ⟶ Base}
    {I : (pullback s w).IdealSheafData} {n d e : ℕ}
    {q : W ⟶ (relativeProjectiveE Base e).left}
    {hq : q ≫ (relativeProjectiveE Base e).hom = w}
    (D : Loci w s I n (relativeProjectiveE Base e).hom (relativeProjectiveO1 Base e) q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    {Y : Over Base} {r : W ⟶ Y.left} {hr : r ≫ Y.hom = w}
    {H : InvertibleSheaf Y.left} (cut : HilbertGraphRigidifiedCut D Y r hr H d)
    (U : FiberwiseStableTrivial D Y r hr H cut.toMarked)
    (coordinates : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward (relativeProjectiveE Base e).hom).obj (relativeProjectiveO1 Base e).obj)
    (hU :
      let Q := relativeProjectiveE Base e
      let O1 := relativeProjectiveO1 Base e
      let base := testBase D cut.toMarked
      let C := U.F.curve.total
      let π := U.F.curve.toBase
      let p := U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
      let L := (InvertibleSheaf.pullback p).obj O1
      let A := stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.hom base) H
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
      let E := relativeProjectiveCarrier Base e
      let J := ULift.{0} (Fin (e + 1))
      letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base J).property
      let chart := affineBundleBasisComparison Base E J
        (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤))
      let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
      ∃ (twist : (Scheme.Modules.pullback chart.hom).obj O1.obj ≅ Proj.twistingSheaf grading 1),
        (∀ j : Fin (e + 1), (twist.hom.app ⊤)
          (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ (by simp)
            ((Scheme.Modules.Hom.app (X := Base) coordinates.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) j))) =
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
            ∃ frame : SheafOfModules.free (R := T.left.ringCatSheaf) (Fin (e + 1)) ≅
                (Scheme.Modules.pushforward πT).obj ((Scheme.Modules.pullback pr).obj A.obj),
              frame.hom =
                (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin (e + 1))).inv ≫
                (Scheme.Modules.pullback t).map coordinates.hom ≫ evaluation ≫
                (Scheme.Modules.pushforward πT).map
                  (((Scheme.Modules.pullbackComp pr p).inv.app O1.obj) ≫ ψ.hom)) :
    let π := U.F.curve.toBase
    let p := U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
    let L := (InvertibleSheaf.pullback p).obj (relativeProjectiveO1 Base e)
    let A := stableMapPolarization U.F.curve
      (U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked)) H
    let rep := relativeLineIsomorphismRepresentingData U.F.curve.total cut.space π L A
    let coords := coordinates
    let ψ := rep.2.homEquiv (𝟙 rep.1)
    ∃ frame0 : SheafOfModules.free (R := rep.1.left.ringCatSheaf) (Fin (e + 1)) ≅
        (Scheme.Modules.pushforward (pullback.snd π rep.1.hom)).obj
          ((Scheme.Modules.pullback (pullback.fst π rep.1.hom)).obj A.obj),
      ∀ k : Fin (e + 1),
        (Scheme.Modules.Hom.app (X := rep.1.left) frame0.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := rep.1.left.sheaf) (Fin (e + 1)) (op ⊤) k) =
        (Scheme.Modules.Hom.app (X := pullback π rep.1.hom) ψ.hom ⊤)
          ((pullback.fst π rep.1.hom).pullbackSectionsLE
            ((Scheme.Modules.pullback p).obj (relativeProjectiveO1 Base e).obj) ⊤ ⊤ le_rfl
            (p.pullbackSectionsLE (relativeProjectiveO1 Base e).obj ⊤ ⊤ le_rfl
              ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
                (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1))
                  (op ⊤) k)))) := by
  intro π p L A rep coords ψ
  obtain ⟨sq, -, frame0, hframe0⟩ := hU.2.2.2.choose_spec.2 rep.1 (𝟙 rep.1)
  exact ⟨frame0, fun k => baseChangeFrame_app_freeBasis (pullback.fst π rep.1.hom) p
    (relativeProjectiveE Base e).hom (pullback.snd π rep.1.hom)
    (rep.1.hom ≫ testBase D cut.toMarked) sq (relativeProjectiveO1 Base e).obj _ coords ψ.hom
    frame0.hom hframe0 k⟩

end HodgeAtoms.HilbertGraph
