module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf3
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.family_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.standard_projective_o1_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The pullback of the standard `O(1)` polarization along the embedding `j` is very ample
over every algebraically closed field fibre of `Y`. -/
private theorem isVeryAmple_pullback_standardProjectiveO1
    (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [hji : IsClosedImmersion j.left]
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base) :
    letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
    IsVeryAmple K (pullback Y.over.hom s)
      ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) := by
  letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
  haveI : Nonempty (pullback Y.over.hom s : Scheme) := by
    haveI := Stacks.AlgebraicGeometry.IsIntegral.pullback_of_isAlgClosed ℂ Y.over.hom s
    infer_instance
  refine @closedImmersion_proj_baseChange_isVeryAmple ℂ K _ _ s N _ _ _ _ _ j.left hji ?_
    (pullback.fst Y.over.hom s) ?_
    ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) ?_
  · rw [← standardProjectiveO1_hom_eq_projToSpec]
    exact j.w
  · exact ⟨⟨pullback.condition (f := Y.over.hom) (g := s)⟩, ⟨pullbackIsPullback _ _⟩⟩
  · exact ⟨(Scheme.Modules.pullbackComp (pullback.fst Y.over.hom s) j.left).app _⟩

/-- The relative line-isomorphism scheme on the marked Hilbert graph is the fine moduli
scheme of actual framed maps. Its universal pair pulls the marked graph back along the
torsor projection and has the frame obtained by pushing forward the universal isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli"]
theorem framedModuli (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n) :
    let coordinatesOfCut
      {W S : Scheme.{0}} {w : W ⟶ Base} {s : S ⟶ Base}
      {I : (pullback s w).IdealSheafData} {n d e : ℕ}
      {q : W ⟶ (relativeProjectiveE Base e).left}
      {hq : q ≫ (relativeProjectiveE Base e).hom = w}
      (D : Loci w s I n (relativeProjectiveE Base e).hom (relativeProjectiveO1 Base e) q hq)
      [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
      {Y : Over Base} {r : W ⟶ Y.left} {hr : r ≫ Y.hom = w}
      {H : InvertibleSheaf Y.left} (cut : HilbertGraphRigidifiedCut D Y r hr H d) :
      SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)) ≅
        (Scheme.Modules.pushforward (relativeProjectiveE Base e).hom).obj (relativeProjectiveO1 Base e).obj :=
    (frameTorsor D cut).choose_spec.2.2.2.choose_spec.choose
    let agree {Q C CT V S : Scheme.{0}} {m l : ℕ}
        (p : C ⟶ Q) (pr : CT ⟶ C) (c : V ⟶ CT) (q : Q ⟶ Base) (π : V ⟶ S)
        (O : Q.Modules) (A : C.Modules) (A' : V.Modules)
        (coords : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin m) ≅
          (Scheme.Modules.pushforward q).obj O)
        (frame : SheafOfModules.free (R := S.ringCatSheaf) (ULift.{0} (Fin l)) ≅
          (Scheme.Modules.pushforward π).obj A')
        (ψ : (Scheme.Modules.pullback pr).obj ((Scheme.Modules.pullback p).obj O) ≅
          (Scheme.Modules.pullback pr).obj A)
        (line : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback pr).obj A) ≅ A')
        (index : Fin l → Fin m) : Prop :=
      ∀ k, let x := (Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
                   (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin m) (op ⊤) (index k))
           let y := (Scheme.Modules.Hom.app (X := CT) ψ.hom ⊤)
             (pr.pullbackSectionsLE ((Scheme.Modules.pullback p).obj O) ⊤ ⊤ le_rfl
               (p.pullbackSectionsLE O ⊤ ⊤ le_rfl x))
           (line.hom.app ⊤) (c.pullbackSectionsLE _ ⊤ ⊤ le_rfl y) =
             (Scheme.Modules.Hom.app (X := S) frame.hom ⊤)
               (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) (ULift.{0} (Fin l)) (op ⊤) (ULift.up k))
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    ∃ (hY : IsGrothendieckProjective Y.over.hom) (hA : (LineBundleClass.mk H).IsAmple),
      letI := hY
      let D := hilbertGraphLoci Y.over H hA n d hd
      letI := D.unmarked.locallyOfFinitePresentation
      let cut := hilbertGraphRigidifiedCut Y.over N j.left j.w hA n d hd
      let h := frameTorsor D cut
      let U := h.choose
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
          let coordinates := coordinatesOfCut D cut
          let ψ := rep.2.homEquiv a.hom
          ∃ (c : v.curve.total ≅ pullback π T.hom)
            (hc : c.hom ≫ πT = v.curve.toBase),
            (∀ i, v.curve.marking i ≫ c.hom ≫ pr = b.left ≫ U.F.curve.marking i) ∧
            c.hom ≫ pr ≫ f = v.map ≫ pullback.fst Y.over.hom fine.P.hom ∧
            ∃ line : (Scheme.Modules.pullback c.hom).obj
                ((Scheme.Modules.pullback pr).obj A.obj) ≅ (pol.sheaf fine.P fine.u_univ).obj,
              agree p pr c.hom (relativeProjectiveE Base (3 * d + n - 2)).hom
                v.curve.toBase _ A.obj _ coordinates fine.frame_univ ψ line
                (fun k => k.cast (show 3 * d + n - 1 = 3 * d + n - 2 + 1 from by omega)) := by
  have hY : IsGrothendieckProjective Y.over.hom := by
    have : IsProjective Y.over.hom := Y.projective
    exact HodgeAtoms.projectiveToGrothendieckProjective _
  have hA : (LineBundleClass.mk
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)).IsAmple := by
    have h := (HodgeAtoms.standardProjectiveO1_isAmple N).pullback j.left
    rwa [LineBundleClass.pullback_mk] at h
  have hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) :=
    fun K _ _ s => isVeryAmple_pullback_standardProjectiveO1 Y N j K s
  intro coordinatesOfCut agree
  have key := exists_fineModuliData_of_family
    (hlfp := (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation)
    Y N j hd rfl hH
    (hilbertGraphPolarizationData Y N j n d hd hH) (IsPullback.of_hasPullback _ _)
    (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose
    (fun T v => hilbertGraphPolarizationData_sheaf Y N j n d hd hH T v)
    (@coordinatesOfCut _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd))
    ⟨(@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.1,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.1,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.2.1,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.2.2.choose,
    (@frameTorsor _ _ _ _ _ _ _ _ _ _
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd)
      (@hilbertGraphLoci _ Y.over hY _ ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hA n d hd).unmarked.locallyOfFinitePresentation
      _ _ _ _ (@hilbertGraphRigidifiedCut Y.over hY _ N j.left j.w _ hA n d hd)).choose_spec.2.2.2.choose_spec.choose_spec⟩
    @agree rfl (fun k => k.cast (show 3 * d + n - 1 = 3 * d + n - 2 + 1 from by omega)) rfl
  clear_value agree
  exact ⟨hY, hA, key⟩

end HodgeAtoms.HilbertGraph
