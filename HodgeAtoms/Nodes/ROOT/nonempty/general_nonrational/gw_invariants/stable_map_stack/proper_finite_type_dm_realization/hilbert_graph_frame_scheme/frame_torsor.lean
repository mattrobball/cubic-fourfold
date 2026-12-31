module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.line_iso_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.comparisonSheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.projective_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Over the rigidified marked Hilbert locus, the scheme representing line isomorphisms is
the scalar torsor. Its point over a test scheme gives the pushforward frame by restriction
of projective linear forms followed by the direct image of that point's line isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor"]
theorem frameTorsor
    {W S : Scheme.{0}} {w : W ⟶ Base} {s : S ⟶ Base}
    {I : (pullback s w).IdealSheafData} {n d e : ℕ}
    {q : W ⟶ (relativeProjectiveE Base e).left}
    {hq : q ≫ (relativeProjectiveE Base e).hom = w}
    (D : Loci w s I n (relativeProjectiveE Base e).hom (relativeProjectiveO1 Base e) q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    {Y : Over Base} {r : W ⟶ Y.left} {hr : r ≫ Y.hom = w}
    {H : InvertibleSheaf Y.left} (cut : HilbertGraphRigidifiedCut D Y r hr H d) :
    let Q := relativeProjectiveE Base e
    let O1 := relativeProjectiveO1 Base e
    let base := testBase D cut.toMarked
    ∃ U : FiberwiseStableTrivial D Y r hr H cut.toMarked,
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
      ∃ (twist : (Scheme.Modules.pullback chart.hom).obj O1.obj ≅ Proj.twistingSheaf grading 1)
        (coordinates : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)) ≅
          (Scheme.Modules.pushforward Q.hom).obj O1.obj),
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
                  (((Scheme.Modules.pullbackComp pr p).inv.app O1.obj) ≫ ψ.hom) := by
  obtain ⟨U⟩ : Nonempty (FiberwiseStableTrivial D Y r hr H cut.toMarked) := by
    obtain ⟨e, he⟩ := cut.yoneda_factors cut.space
    have h1 := (e (𝟙 cut.space)).2.1
    rw [he (𝟙 cut.space)] at h1
    simpa using h1
  have hframed : isFramedNodalPullback (relativeProjectiveE Base e).hom
      (relativeProjectiveO1 Base e)
      (Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w)
      (Scheme.IdealSheafData.subschemeι I ≫ pullback.snd s w ≫ q) s
      (graph_comm w s I (relativeProjectiveE Base e).hom q hq)
      (cut.toMarked ≫ markedToHilbert D.marked D.unmarked.inclusion) := by
    rw [← D.unmarked.factors_iff]
    refine ⟨cut.toMarked ≫ D.marked.forget, ?_⟩
    simp [markedToHilbert, Category.assoc]
  have hGenusF : HodgeAtoms.Stack.GenusZero U.F.curve.toBase := by
    rw [← U.stable_object_eq]
    exact U.stable_object.obj.of.property
  have hTriv : ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ cut.space),
      Nonempty ((InvertibleSheaf.pullback (pullback.fst U.F.curve.toBase t)).obj
        (InvertibleSheaf.tensorProduct
          ((InvertibleSheaf.pullback
            (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj
            (relativeProjectiveO1 Base e))
          (InvertibleSheaf.dual (stableMapPolarization U.F.curve
            (U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked)) H))) ≅
        InvertibleSheaf.trivial (pullback U.F.curve.toBase t)) := by
    intro K _ _ t
    obtain ⟨i⟩ := U.trivial_fiber K t
    rw [comparisonSheaf_eq] at i
    exact ⟨i⟩
  obtain ⟨hloc, htors⟩ :=
    relativeLineIsomorphism_local_sections_and_scalar_action_of_tensor_dual_trivial
      U.F.curve.toBase hGenusF _ _ hTriv
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · exact hTriv
  · exact hloc
  · exact htors
  · obtain ⟨twist, coordinates, hcoord⟩ := relativeProjectiveCoordinates e
    refine ⟨twist, coordinates, hcoord, fun T point => ?_⟩
    intro t pr πT ψ
    have hframedT : isFramedNodalPullback (relativeProjectiveE Base e).hom
        (relativeProjectiveO1 Base e)
        (Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w)
        (Scheme.IdealSheafData.subschemeι I ≫ pullback.snd s w ≫ q) s
        (graph_comm w s I (relativeProjectiveE Base e).hom q hq)
        (T.hom ≫ cut.toMarked ≫ D.marked.forget ≫ D.unmarked.inclusion) :=
      (D.unmarked.factors_iff _ _).1
        ⟨T.hom ≫ cut.toMarked ≫ D.marked.forget, by simp only [Category.assoc]⟩
    have hproj : projToP D =
        pullback.fst (pullback.snd (Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w)
            D.unmarked.inclusion) D.marked.forget ≫
          pullback.fst (Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w)
              D.unmarked.inclusion ≫
            Scheme.IdealSheafData.subschemeι I ≫ pullback.snd s w ≫ q := by
      have h := congrArg (fun f => f ≫ q) (Loci.markedGraph_snd D)
      simpa only [Category.assoc] using h
    have hbig := isPullback_of_iso_iteratedPullback
      (Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w) D.unmarked.inclusion
      D.marked.forget cut.toMarked U.F.curve.toBase U.iso U.iso_toBase T.hom
    obtain ⟨sq, hev⟩ := exists_commSq_isIso_pushforwardBaseChange_of_framed
      (relativeProjectiveE Base e).hom (relativeProjectiveO1 Base e) _ _ s _ _ hframedT
      πT _ hbig
      (pr ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)
      (by rw [hproj]; simp only [Category.assoc]; rfl) t
      (by
        change _ = T.hom ≫ testBase D cut.toMarked
        rw [testBase_def, markedToHilbert_def]
        simp only [Category.assoc])
    refine ⟨sq, hev, ?_⟩
    exact ⟨(SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin (e + 1))).symm ≪≫
      (Scheme.Modules.pullback t).mapIso coordinates ≪≫
      @asIso _ _ _ _ ((Scheme.Modules.pushforwardBaseChange sq).app
        (relativeProjectiveO1 Base e).obj) hev ≪≫
      (Scheme.Modules.pushforward πT).mapIso
        ((Scheme.Modules.pullbackComp pr _).symm.app (relativeProjectiveO1 Base e).obj ≪≫ ψ), rfl⟩

end HodgeAtoms.HilbertGraph
