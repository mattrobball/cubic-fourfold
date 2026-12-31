module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.isIso_map_of_degreeOne
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.o1_fiber_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Projective
import Mathlib.Topology.KrullDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.frameAction_existsUnique_of_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.torsor_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness.very_ample_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projectiveO1_smooth_relative_dimension
import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "CSch" => Over (Spec (CommRingCat.of ℂ))

/-- The degree-one projective-line example: the identity map gives a point of
the framed moduli scheme identified with GL_2, and frame change is free and
transitive on S-points. -/
@[blueprint "frame_action_p1_degree_one"]
theorem frameAction_p1_degree_one :
    let GLC := fun r => (TauCeti.GeneralLinear.groupScheme ℂ r).X
    let HAmple := fun (Y : CSch) (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) =>
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
        letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
        IsVeryAmple K (Limits.pullback Y.hom s)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (Limits.pullback.fst Y.hom s)).obj H)
    (let Y := (standardProjectiveO1 1).1
     let H := (standardProjectiveO1 1).2
     ∃ (hH : HAmple Y H)
       (pol : Stack.StableMapPolarizationData Y H hH 0 1 (by decide))
       (D : Stack.FineModuliSchemeOfFramedStableMapsData Y H hH 0 1 (by decide) pol)
       (F : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.FrameChangeTransformation
         Y H hH 0 1 (by decide) pol D),
       (∀ (S : CSch) (g : S ⟶ GLC 2) (p : S ⟶ D.P),
         F.act S g p = lift g p ≫ F.isModObjAction.smul) ∧
       ∃ (p : (𝟙_ CSch) ⟶ D.P) (e : D.P ≅ GLC 2),
         IsIso ((D.pullbackObj (𝟙_ CSch) p).of.obj.map) ∧
         p ≫ e.hom = 1 ∧
         F.isModObjAction.smul ≫ e.hom = ((GLC 2) ◁ e.hom) ≫ μ[GLC 2] ∧
         ∀ (S : CSch) (p₁ p₂ : S ⟶ D.P),
           ∃! g : S ⟶ GLC 2, F.act S g p₁ = p₂) := by
  -- The projective line as a smooth projective complex variety.
  have : SmoothOfRelativeDimension 1 (standardProjectiveO1 1).1.hom :=
    standardProjectiveO1_smoothOfRelativeDimension 1
  haveI : Smooth (standardProjectiveO1 1).1.hom :=
    SmoothOfRelativeDimension.smooth 1 (standardProjectiveO1 1).1.hom
  haveI : IsIntegral (standardProjectiveO1 1).1.left := by
    haveI : (standardProjectiveO1 1).1.left.Over (Spec (CommRingCat.of ℂ)) :=
      ⟨(standardProjectiveO1 1).1.hom⟩
    have sq : IsPullback (𝟙 (standardProjectiveO1 1).1.left)
        (standardProjectiveO1 1).1.hom (standardProjectiveO1 1).1.hom
        (𝟙 (Spec (CommRingCat.of ℂ))) := by
      apply IsPullback.of_horiz_isIso
      exact ⟨by simp⟩
    exact (@projectiveLine_baseChange_standardProjectiveO1 ℂ _ _ _
      ⟨(standardProjectiveO1 1).1.hom⟩ (𝟙 _) (𝟙 _) (by exact sq)).1
  haveI : IsProjective (standardProjectiveO1 1).1.hom := by
    haveI : AlgebraicGeometry.IsClosedImmersion (standardProjectiveComparison 1).hom :=
      inferInstance
    exact ⟨⟨1, (standardProjectiveComparison 1).hom, by
      rw [← standardProjectiveComparison_inv_toBase, ← Category.assoc, Iso.hom_inv_id,
        Category.id_comp]⟩⟩
  let Yv : SmoothProjectiveComplexVariety :=
    { scheme := (standardProjectiveO1 1).1.left
      structureMap := (standardProjectiveO1 1).1.hom }
  obtain ⟨hY, hA, hH', pol', -, fine', -, -, -, -, -, -, -, -⟩ :=
    HilbertGraph.framedModuli Yv 1 (𝟙 _) 0 1 (by decide)
  -- Transport along the identification of `O(1)` with its pullback along the identity.
  let eH : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (Over.Hom.left (𝟙 Yv.over))).obj (standardProjectiveO1 1).2 ≅
      (standardProjectiveO1 1).2 :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId _).app _
  have degCongr : ∀ {K : Type} [Field K] {X : Scheme} [X.Over (Spec (.of K))]
      (ψ : X ⟶ (standardProjectiveO1 1).1.left),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ψ).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (Over.Hom.left (𝟙 Yv.over))).obj (standardProjectiveO1 1).2)) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ψ).obj
            (standardProjectiveO1 1).2) := by
    intro K _ X _ ψ
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr (k := K)
      ((ObjectProperty.ι _).mapIso
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ψ).mapIso eH))
  have hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback (standardProjectiveO1 1).1.hom s).Over (Spec (.of K)) :=
        ⟨Limits.pullback.snd _ s⟩
      IsVeryAmple K (Limits.pullback (standardProjectiveO1 1).1.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (Limits.pullback.fst _ s)).obj (standardProjectiveO1 1).2) := by
    intro K _ _ s
    exact isVeryAmple_of_iso _ _
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback _).mapIso eH) rfl (hH' K s)
  let pol : Stack.StableMapPolarizationData (standardProjectiveO1 1).1
      (standardProjectiveO1 1).2 hH 0 1 (by decide) :=
    { logDualizing := pol'.logDualizing
      sheaf := pol'.sheaf
      sheafIso := fun S ξ => pol'.sheafIso S ξ ≪≫
        TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrRight
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (ξ.of.obj.map ≫ Limits.pullback.fst _ _)).mapIso
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrLeft
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrLeft eH ≪≫
                  TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrRight eH) ≪≫
              TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrRight eH))
      fiber_veryAmple_and_degree := by
        intro S ξ hstable hdeg K _ _ s
        refine pol'.fiber_veryAmple_and_degree S ξ hstable (fun K _ _ s => ?_) K s
        letI : (Limits.pullback ξ.of.obj.curve.toBase s).Over (Spec (CommRingCat.of K)) :=
          ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
        exact (degCongr _).trans (hdeg K s)
      pullbackIso := pol'.pullbackIso
      pullbackIso_id := pol'.pullbackIso_id
      pullbackIso_comp := pol'.pullbackIso_comp
      pushforward_locallyFree_rank := by
        intro S ξ hstable hdeg
        refine pol'.pushforward_locallyFree_rank S ξ hstable (fun K _ _ s => ?_)
        letI : (Limits.pullback ξ.of.obj.curve.toBase s).Over (Spec (CommRingCat.of K)) :=
          ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
        exact (degCongr _).trans (hdeg K s) }
  let D : Stack.FineModuliSchemeOfFramedStableMapsData (standardProjectiveO1 1).1
      (standardProjectiveO1 1).2 hH 0 1 (by decide) pol :=
    { P := fine'.P
      finiteType := fine'.finiteType
      quasiCompact := fine'.quasiCompact
      u_univ := fine'.u_univ
      u_univ_stable := fine'.u_univ_stable
      u_univ_degree := by
        intro K _ _ s
        letI : (Limits.pullback fine'.u_univ.of.obj.curve.toBase s).Over
            (Spec (CommRingCat.of K)) :=
          ⟨Limits.pullback.snd fine'.u_univ.of.obj.curve.toBase s⟩
        exact (degCongr _).symm.trans (fine'.u_univ_degree K s)
      frame_univ := fine'.frame_univ
      pullbackObj := fine'.pullbackObj
      pullbackObj_eq := fine'.pullbackObj_eq
      pullback_stable := fine'.pullback_stable
      pullback_degree := by
        intro S a K _ _ s
        letI : (Limits.pullback (fine'.pullbackObj S a).of.obj.curve.toBase s).Over
            (Spec (CommRingCat.of K)) :=
          ⟨Limits.pullback.snd (fine'.pullbackObj S a).of.obj.curve.toBase s⟩
        exact (degCongr _).symm.trans (fine'.pullback_degree S a K s)
      pullbackCurveHom := fine'.pullbackCurveHom
      pullbackCurve_isPullback := fine'.pullbackCurve_isPullback
      pullbackCurve_markings := fine'.pullbackCurve_markings
      pullbackCurve_f := fine'.pullbackCurve_f
      pullbackFrame := fine'.pullbackFrame
      pullbackFrame_compat := fine'.pullbackFrame_compat
      framed_aut_eq_refl := by
        intro S v vstable vdeg frame iso c hc hpb hmark hcf hcbase hframe
        refine fine'.framed_aut_eq_refl S v vstable (fun K _ _ s => ?_) frame iso c hc hpb
          hmark hcf hcbase hframe
        letI : (Limits.pullback v.of.obj.curve.toBase s).Over (Spec (CommRingCat.of K)) :=
          ⟨Limits.pullback.snd _ s⟩
        exact (degCongr _).trans (vdeg K s)
      universal_bijection := by
        intro S v vstable vdeg frame
        refine fine'.universal_bijection S v vstable (fun K _ _ s => ?_) frame
        letI : (Limits.pullback v.of.obj.curve.toBase s).Over (Spec (CommRingCat.of K)) :=
          ⟨Limits.pullback.snd _ s⟩
        exact (degCongr _).trans (vdeg K s) }
  -- The identity map of the projective line, as a marked map over the complex point.
  haveI : GeometricallyConnected (standardProjectiveO1 1).1.hom := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
    haveI : (Limits.pullback (standardProjectiveO1 1).1.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y)).Over
        (Spec (CommRingCat.of (AlgebraicClosure K))) := ⟨Limits.pullback.snd _ _⟩
    have hT := @projectiveLine_baseChange_standardProjectiveO1 (AlgebraicClosure K) _ _ _
      ⟨Limits.pullback.snd _ _⟩ (Limits.pullback.fst _ _) _ (by exact IsPullback.of_hasPullback (standardProjectiveO1 1).1.hom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y))
    haveI : IsIntegral (Limits.pullback (standardProjectiveO1 1).1.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y)) := hT.1
    haveI := @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ hT.1
    let φ : Limits.pullback (standardProjectiveO1 1).1.hom
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y) ⟶
        Limits.pullback (standardProjectiveO1 1).1.hom y :=
      Limits.pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) (𝟙 _) (by simp) (by simp [Category.assoc])
    have hφsnd : φ ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom y =
        Limits.pullback.snd (standardProjectiveO1 1).1.hom
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
      show Limits.pullback.map _ _ _ _ _ _ _ _ _ ≫ _ = _
      simp
    have hφfst : φ ≫ Limits.pullback.fst (standardProjectiveO1 1).1.hom y =
        Limits.pullback.fst (standardProjectiveO1 1).1.hom
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y) := by
      show Limits.pullback.map _ _ _ _ _ _ _ _ _ ≫ _ = _
      simp only [Limits.pullback.map, Limits.pullback.lift_fst, Category.comp_id]
    have hsq : IsPullback φ (Limits.pullback.snd (standardProjectiveO1 1).1.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y))
        (Limits.pullback.snd (standardProjectiveO1 1).1.hom y)
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) := by
      refine IsPullback.of_right (h₁₂ := Limits.pullback.fst (standardProjectiveO1 1).1.hom y)
        (v₁₃ := (standardProjectiveO1 1).1.hom) (h₂₂ := y) ?_ hφsnd
        (IsPullback.of_hasPullback _ _)
      rw [hφfst]
      exact IsPullback.of_hasPullback _ _
    haveI : Surjective φ :=
      MorphismProperty.of_isPullback hsq.flip (inferInstance :
        Surjective (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
    have hsurj : Function.Surjective φ := φ.surjective
    rw [connectedSpace_iff_univ, ← hsurj.range_eq, ← Set.image_univ]
    exact isConnected_univ.image φ (Scheme.Hom.continuous φ).continuousOn
  have hgenus : Stack.GenusZero (standardProjectiveO1 1).1.hom := by
    have key : ∀ {Y Y' : Scheme.{0}} (e : Y ≅ Y'),
        Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (SheafOfModules.unit Y'.ringCatSheaf) 1) →
          Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit Y.ringCatSheaf) 1) := by
      intro Y Y' e hY'
      have htop : e.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e.hom
      have h1 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOn
          (SheafOfModules.unit Y'.ringCatSheaf) 1 e.hom.opensRange) := by
        rw [htop]
        let i := TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso
          (SheafOfModules.unit Y'.ringCatSheaf) 1
        exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
      let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e.hom
        (SheafOfModules.unit Y'.ringCatSheaf) 1
      have h2 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e.hom) 1) :=
        i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
      let i3 := (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor Y 1).mapIso
        (Scheme.Modules.restrictUnitIso e.hom)
      exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
    intro K _ _ s
    obtain ⟨φ, rfl⟩ : ∃ φ : ℂ →+* K, Spec.map (CommRingCat.ofHom φ) = s :=
      ⟨(Spec.preimage s).hom, by simp⟩
    letI : Algebra ℂ K := φ.toAlgebra
    haveI : (Limits.pullback (standardProjectiveO1 1).1.hom
        (Spec.map (CommRingCat.ofHom φ))).Over (Spec (CommRingCat.of K)) :=
      ⟨Limits.pullback.snd _ _⟩
    have step1 : Limits.pullback (Spec.map (CommRingCat.ofHom φ))
          (standardProjectiveO1 1).1.hom ≅
        Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
      rw [standardProjectiveO1_hom_eq_projToSpec]
      exact (Proj.isPullback_projMap (Fin 2) ℂ K).isoPullback.symm
    have hfib : Limits.pullback (standardProjectiveO1 1).1.hom
          (Spec.map (CommRingCat.ofHom φ)) ≅
        TauCeti.AlgebraicGeometry.projectiveLine K :=
      Limits.pullbackSymmetry (standardProjectiveO1 1).1.hom (Spec.map (CommRingCat.ofHom φ)) ≪≫
        step1 ≪≫
        basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))
    exact key hfib ((Scheme.Modules.cohomologyBaseLinearEquivOfIso K
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit
        (TauCeti.AlgebraicGeometry.projectiveLine K)) 1).toEquiv.subsingleton_congr.mp
        (TauCeti.AlgebraicGeometry.projectiveLine.subsingleton_cohomology_one_trivial K))
  have hterm : (𝟙_ CSch).hom = 𝟙 (Spec (CommRingCat.of ℂ)) := rfl
  let Pid : TauCeti.AlgebraicGeometry.PointedPrestableFamily (Spec (CommRingCat.of ℂ)) 0 :=
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.ofSmooth
      (standardProjectiveO1 1).1.hom (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  let Fid : TauCeti.AlgebraicGeometry.PrestableMap
      (Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) 0 :=
    { curve := Pid
      map := Limits.pullback.lift (𝟙 _) (standardProjectiveO1 1).1.hom
        ((Category.id_comp _).trans (Category.comp_id _).symm)
      w := Limits.pullback.lift_snd _ _ _ }
  let ξid : Stack.MarkedMapObject (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom 0 :=
    ⟨⟨Fid, hgenus⟩⟩
  have hFidfst : Fid.map ≫ Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom =
      𝟙 _ := by
    show Limits.pullback.lift (𝟙 _) (standardProjectiveO1 1).1.hom _ ≫
      Limits.pullback.fst _ _ = 𝟙 _
    exact Limits.pullback.lift_fst _ _ _
  have hFidsnd : Fid.map ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom =
      (standardProjectiveO1 1).1.hom := Fid.w
  have hFidIso : IsIso Fid.map := by
    refine ⟨⟨Limits.pullback.fst _ _, ?_, ?_⟩⟩
    · exact hFidfst
    · apply Limits.pullback.hom_ext
      · calc (Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ Fid.map) ≫
            Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom
          = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            (Fid.map ≫ Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) :=
            Category.assoc _ _ _
        _ = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ 𝟙 _ :=
            congrArg _ hFidfst
        _ = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            Category.comp_id _
        _ = 𝟙 _ ≫ Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            (Category.id_comp _).symm
      · calc (Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ Fid.map) ≫
            Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom
          = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            (Fid.map ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) :=
            Category.assoc _ _ _
        _ = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            (standardProjectiveO1 1).1.hom := congrArg _ hFidsnd
        _ = Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ (𝟙_ CSch).hom :=
            Limits.pullback.condition
        _ = Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            Category.comp_id _
        _ = 𝟙 _ ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            (Category.id_comp _).symm
  haveI := hFidIso
  have hξfst : ξid.of.obj.map ≫
      Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom = 𝟙 _ := hFidfst
  have hstabid : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap Fid := by
    rw [TauCeti.AlgebraicGeometry.PrestableMap.isStableMap_iff]
    intro Ω _ _ x
    haveI : (Limits.pullback (standardProjectiveO1 1).1.hom x).Over (Spec (.of Ω)) :=
      ⟨Limits.pullback.snd _ x⟩
    have hT := @projectiveLine_baseChange_standardProjectiveO1 Ω _ _ _
      ⟨Limits.pullback.snd _ _⟩ (Limits.pullback.fst (standardProjectiveO1 1).1.hom x) x
      (by exact IsPullback.of_hasPullback (standardProjectiveO1 1).1.hom x)
    haveI : IsIntegral (Limits.pullback (standardProjectiveO1 1).1.hom x) := hT.1
    haveI : IrreducibleSpace (Fid.pullback x).curve.total :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ hT.1
    have hs : (Fid.pullback x).curve.toBase.smoothLocus = ⊤ := by
      have hsm : Smooth (Fid.pullback x).curve.toBase := hT.2.2.1
      haveI := hsm
      exact Scheme.Hom.smoothLocus_eq_top _
    rw [(Fid.pullback x).isStableFiber_iff_isStable_of_smoothLocus_eq_top hs]
    intro hrange
    haveI : IsIso (Fid.pullback x).map := by
      have hmapeq : (Fid.pullback x).map = Limits.pullback.map (standardProjectiveO1 1).1.hom x
          (Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) x
          Fid.map (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact Fid.w.symm) (by simp) := by
        apply Limits.pullback.hom_ext
        · exact (TauCeti.AlgebraicGeometry.PrestableMap.pullback_map_fst Fid x).trans
            (Limits.pullback.lift_fst _ _ _).symm
        · exact ((Fid.pullback x).w).trans
            ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
      rw [hmapeq]
      haveI := hFidIso
      exact @Limits.pullback.map_isIso _ _ _ _ _ _ _ _ (standardProjectiveO1 1).1.hom x _
        (Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) x _
        Fid.map (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact Fid.w.symm) (by simp) hFidIso _ _
    have hsurj : Function.Surjective (Fid.pullback x).map :=
      (Scheme.homeoOfIso (asIso (Fid.pullback x).map)).isHomeomorph.surjective
    rw [Set.range_eq_univ.mpr hsurj] at hrange
    haveI : Subsingleton (Fid.pullback x).curve.total :=
      ⟨fun a b => (Scheme.homeoOfIso (asIso (Fid.pullback x).map)).injective
        (hrange (Set.mem_univ _) (Set.mem_univ _))⟩
    haveI : DiscreteTopology (Fid.pullback x).curve.total := inferInstance
    have hdim := topologicalKrullDim_zero_of_discreteTopology
      (X := (Fid.pullback x).curve.total)
    have hdim1 : topologicalKrullDim (Fid.pullback x).curve.total = 1 := hT.2.1
    rw [hdim1] at hdim
    exact absurd hdim (by decide)
  have hdegid : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ (𝟙_ CSch).left),
      let C_s := Limits.pullback ξid.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξid.of.obj.curve.total := Limits.pullback.fst ξid.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξid.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (ξid.of.obj.map ≫ Limits.pullback.fst _ _))).obj
          (standardProjectiveO1 1).2) = ((1 : ℕ) : ℤ) := by
    intro K _ _ s C_s p_C
    haveI : C_s.Over (Spec (.of K)) :=
      ⟨by exact Limits.pullback.snd ξid.of.obj.curve.toBase s⟩
    have hT := @projectiveLine_baseChange_standardProjectiveO1 K _ _ C_s
      ⟨by exact Limits.pullback.snd ξid.of.obj.curve.toBase s⟩
      (Limits.pullback.fst (standardProjectiveO1 1).1.hom s) s
      (by exact IsPullback.of_hasPullback (standardProjectiveO1 1).1.hom s)
    have hmor : p_C ≫ (ξid.of.obj.map ≫ Limits.pullback.fst _ _) = p_C := by
      rw [hξfst]; exact Category.comp_id p_C
    rw [hmor]
    exact hT.2.2.2.2
  obtain ⟨𝒰, h𝒰⟩ := pol.pushforward_locallyFree_rank (𝟙_ CSch) ξid hstabid hdegid
  have : Subsingleton (𝟙_ CSch).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : Nonempty (𝟙_ CSch).left := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  obtain ⟨x⟩ := this
  let i := 𝒰.idx x
  have : Surjective (𝒰.f i) := ⟨fun y => by
    obtain rfl := Subsingleton.elim x y
    exact 𝒰.covers x⟩
  have : IsIso (𝒰.f i) := by
    have : Epi (𝒰.f i).base := (TopCat.epi_iff_surjective _).mpr (𝒰.f i).surjective
    exact IsOpenImmersion.isIso (𝒰.f i)
  obtain ⟨φ⟩ := h𝒰 i
  have := Scheme.Modules.isEquivalence_pullback (𝒰.f i)
  let M := (Scheme.Modules.pushforward ξid.of.obj.curve.toBase).obj (pol.sheaf (𝟙_ CSch) ξid).obj
  let J := ULift.{0} (Fin (3 * 1 + 0 - 1))
  let ψ : (Scheme.Modules.pullback (𝒰.f i)).obj
        (SheafOfModules.free (R := (𝟙_ CSch).left.ringCatSheaf) J) ≅
      (Scheme.Modules.pullback (𝒰.f i)).obj M :=
    SheafOfModules.pullbackObjFreeIso (𝒰.f i).toRingCatSheafHom J ≪≫ φ.symm
  let frame_v : SheafOfModules.free (R := (𝟙_ CSch).left.ringCatSheaf) J ≅ M :=
    (Scheme.Modules.pullback (𝒰.f i)).preimageIso ψ
  obtain ⟨⟨p, hpiso, -⟩, -⟩ := D.universal_bijection (𝟙_ CSch) ξid hstabid hdegid frame_v
  obtain ⟨iso0, c0, hc0, -, -, hcf0, hcbase0, -⟩ := hpiso.some
  haveI : IsIso c0 := by
    rw [hc0]
    infer_instance
  have hpIso : IsIso ((D.pullbackObj (𝟙_ CSch) p).of.obj.map) := by
    have hcomp : (D.pullbackObj (𝟙_ CSch) p).of.obj.map ≫
        Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom = inv c0 := by
      have h1 : c0 ≫ ((D.pullbackObj (𝟙_ CSch) p).of.obj.map ≫
          Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) = c0 ≫ inv c0 := by
        rw [hcf0, hξfst, IsIso.hom_inv_id]
      exact (cancel_epi c0).mp h1
    have hξtoBase : ξid.of.obj.curve.toBase = (standardProjectiveO1 1).1.hom := rfl
    refine ⟨⟨Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ c0, ?_, ?_⟩⟩
    · calc (D.pullbackObj (𝟙_ CSch) p).of.obj.map ≫
          (Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ c0)
        = ((D.pullbackObj (𝟙_ CSch) p).of.obj.map ≫
            Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) ≫ c0 :=
          (Category.assoc _ _ _).symm
      _ = inv c0 ≫ c0 := congrArg (· ≫ c0) hcomp
      _ = 𝟙 _ := IsIso.inv_hom_id c0
    · apply Limits.pullback.hom_ext
      · exact ((Category.assoc _ _ _).trans
            (congrArg (Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ ·)
              (Category.assoc _ _ _))).trans
          ((congrArg (Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ ·)
            (congrArg (c0 ≫ ·) hcomp)).trans
            ((congrArg (Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ ·)
              (IsIso.hom_inv_id c0)).trans
              ((Category.comp_id _).trans (Category.id_comp _).symm)))
      · calc ((Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ c0) ≫
            (D.pullbackObj (𝟙_ CSch) p).of.obj.map) ≫
            Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom
          = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            (c0 ≫ ((D.pullbackObj (𝟙_ CSch) p).of.obj.map ≫
              Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom)) :=
            (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
        _ = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            (c0 ≫ (D.pullbackObj (𝟙_ CSch) p).of.obj.curve.toBase) :=
            congrArg _ (congrArg _ ((D.pullbackObj (𝟙_ CSch) p).of.obj.w))
        _ = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            ξid.of.obj.curve.toBase := congrArg _ hcbase0
        _ = Limits.pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            (standardProjectiveO1 1).1.hom := congrArg _ hξtoBase
        _ = Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ (𝟙_ CSch).hom :=
            Limits.pullback.condition
        _ = Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            Category.comp_id _
        _ = 𝟙 _ ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            (Category.id_comp _).symm
  haveI : LocallyOfFiniteType D.P.hom := D.finiteType
  haveI : QuasiCompact D.P.hom := D.quasiCompact
  haveI : IsLocallyNoetherian D.P.left := LocallyOfFiniteType.isLocallyNoetherian D.P.hom
  haveI : CompactSpace D.P.left := QuasiCompact.compactSpace_of_compactSpace D.P.hom
  haveI : IsNoetherian D.P.left := ⟨⟩
  have huniv : IsIso D.u_univ.of.obj.map :=
    isIso_map_of_degreeOne 1 (standardProjectiveO1 1).1 (𝟙 _) inferInstance rfl D.P
      fine'.u_univ.of.obj fine'.u_univ.of.property fine'.u_univ_stable
      (fun K _ _ s => fine'.u_univ_degree K s)
  have hmapAll : ∀ (S : CSch) (x : S ⟶ D.P), IsIso (D.pullbackObj S x).of.obj.map := by
    intro S x
    let q : Limits.pullback (standardProjectiveO1 1).1.hom S.hom ⟶
        Limits.pullback (standardProjectiveO1 1).1.hom D.P.hom :=
      Limits.pullback.map _ _ _ _ (𝟙 _) x.left (𝟙 _) (by simp) (by simp [Over.w x])
    have hq1 : q ≫ Limits.pullback.fst (standardProjectiveO1 1).1.hom D.P.hom =
        Limits.pullback.fst (standardProjectiveO1 1).1.hom S.hom :=
      (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have hq2 : q ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom D.P.hom =
        Limits.pullback.snd (standardProjectiveO1 1).1.hom S.hom ≫ x.left :=
      Limits.pullback.lift_snd _ _ _
    have hbig : IsPullback (D.pullbackCurveHom S x)
        ((D.pullbackObj S x).of.obj.map ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom S.hom)
        (D.u_univ.of.obj.map ≫ Limits.pullback.snd (standardProjectiveO1 1).1.hom D.P.hom) x.left := by
      rw [(D.pullbackObj S x).of.obj.w, D.u_univ.of.obj.w]
      exact D.pullbackCurve_isPullback S x
    have hbot : IsPullback q (Limits.pullback.snd (standardProjectiveO1 1).1.hom S.hom)
        (Limits.pullback.snd (standardProjectiveO1 1).1.hom D.P.hom) x.left := by
      refine IsPullback.of_right (h₁₂ := Limits.pullback.fst (standardProjectiveO1 1).1.hom D.P.hom)
        (v₁₃ := (standardProjectiveO1 1).1.hom) (h₂₂ := D.P.hom) ?_ hq2 (by apply IsPullback.of_hasPullback)
      rw [hq1, Over.w x]
      exact IsPullback.of_hasPullback _ _
    have htop : D.pullbackCurveHom S x ≫ D.u_univ.of.obj.map =
        (D.pullbackObj S x).of.obj.map ≫ q := by
      apply Limits.pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ((D.pullbackCurve_f S x).trans ?_)
        exact ((Category.assoc _ _ _).trans
          (congrArg ((D.pullbackObj S x).of.obj.map ≫ ·) hq1)).symm
      · refine (Category.assoc _ _ _).trans (hbig.w.trans ?_)
        exact (Category.assoc _ _ _).trans (((congrArg
          ((D.pullbackObj S x).of.obj.map ≫ ·) hq2.symm)).trans (Category.assoc _ _ _).symm)
    have hsq : IsPullback (D.pullbackCurveHom S x) (D.pullbackObj S x).of.obj.map
        D.u_univ.of.obj.map q := IsPullback.of_bot hbig htop hbot
    exact hsq.isIso_snd_of_isIso huniv
  obtain ⟨F, hact, -, hstabC, -⟩ := frameAction_general (standardProjectiveO1 1).1
    (standardProjectiveO1 1).2 hH 0 1 (by decide) pol D
  have hstab : ∀ (S : CSch) (p : S ⟶ D.P),
      ∃ ρ : Aut (D.pullbackObj S p) →*
          (S ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * 1 + 0 - 1)).X),
        ∀ g : S ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * 1 + 0 - 1)).X,
          F.act S g p = p ↔ g ∈ MonoidHom.range ρ := by
    intro S p
    obtain ⟨ρ, -, -, hiff⟩ := hstabC S p
    exact ⟨ρ, hiff⟩
  have hexuniq := frameAction_existsUnique_of_isIso (standardProjectiveO1 1).1
    (standardProjectiveO1 1).2 hH 1 (by decide) pol D F hstab hmapAll
  letI := F.isModObjAction
  obtain ⟨e, he1, he2⟩ := exists_iso_of_existsUnique_smul p (fun S x y => hexuniq S x y)
  exact ⟨hH, pol, D, F, hact, p, e, hpIso, he1, he2, hexuniq⟩

end HodgeAtoms
