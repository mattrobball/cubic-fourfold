module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.invertible_sheaf_invertible_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_on_cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.stacks_ample_conversion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_curve_degree_eq_euler_char_below_sub
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
public import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
public import Hironaka.Algebra.Proj.BaseChange
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleFibreLimit.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.RelativelyAmple.AffineBase
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ComponentPositivity
public import StacksFrontier.AlgebraicGeometry.Duality.CurveFamilyAmpleDualizingLocus
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
public import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.euler_degree_pullback_finite_modification

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A very ample invertible sheaf over a field is ample in the Stacks sense. -/
theorem stacks_isAmple_of_isVeryAmple {K : Type} [Field K] {X : Scheme.{0}}
    [X.Over (Spec (.of K))] (L : InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj] (hL : IsVeryAmple K X L) :
    Stacks.Ample.IsAmple X L.obj := by
  classical
  obtain ⟨r, b, _j0, _hjclosed, _hjstruct, _hchart⟩ :=
    (IsVeryAmple_iff K X L).mp hL
  have hRank : Module.finrank K Γ(L.obj, ⊤) = r + 1 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  obtain ⟨j, hjclosed, _hjstruct, ⟨α, _hα⟩⟩ :=
    veryAmple_basisCompleteLinearSeries L r hRank hL b
  let A := MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K
  let : Algebra.FiniteType (A 0) (MvPolynomial (Fin (r + 1)) K) :=
    ProjectiveSpace.degreeZeroFiniteType (Fin (r + 1)) K
  let : CompactSpace (Proj A) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero A)
  have hmem (i : Fin (r + 1)) : MvPolynomial.X i ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K i)
  have hcover := Proj.iSup_basicOpen_eq_top A
    (MvPolynomial.X (R := K) (σ := Fin (r + 1)))
    (Proj.irrelevant_le_span_range_X (Fin (r + 1)) K)
  let O1 : InvertibleSheaf (Proj A) :=
    ⟨Proj.twistingSheaf A 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : Fin (r + 1) => MvPolynomial.X i) hmem hcover 1⟩
  have hO1ample : (LineBundleClass.mk O1).IsAmple :=
    Proj.isAmple_twistingSheaf (fun i : Fin (r + 1) => MvPolynomial.X i)
      hmem hcover Nat.one_pos
  haveI : IsClosedImmersion j := hjclosed
  have hPullAmple : (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj O1)).IsAmple := by
    have hp := hO1ample.pullback j
    rwa [LineBundleClass.pullback_mk] at hp
  have hiso : Nonempty (((InvertibleSheaf.pullback j).obj O1).obj ≅ L.obj) := by
    exact ⟨α⟩
  have hmk : LineBundleClass.mk L =
      LineBundleClass.mk ((InvertibleSheaf.pullback j).obj O1) :=
    LineBundleClass.mk_eq_mk_iff.mpr (by
      obtain ⟨e⟩ := hiso
      exact ⟨e.symm⟩)
  have hLAmple : (LineBundleClass.mk L).IsAmple := by
    rw [hmk]
    exact hPullAmple
  exact HodgeAtoms.stacksIsAmple_of_tauCetiIsAmple L hLAmple

/-- Over an algebraically closed field, a prestable map is a stable fibre exactly when it is a
stable map. -/
theorem isStableFiber_iff_isStableMap {K : Type} [Field K] [IsAlgClosed K]
    {V : Scheme.{0}} {q : V ⟶ Spec (.of K)} [LocallyOfFiniteType q] {n : ℕ}
    (F : PrestableMap q n) :
    F.IsStableFiber ↔ F.IsStableMap := by
  constructor
  · exact HodgeAtoms.Stack.isStableMap_of_isStableFiber F
  · intro h
    let idS : Spec (.of K) ⟶ Spec (.of K) := 𝟙 (Spec (.of K))
    have h0 : (F.pullback idS).IsStableFiber :=
      ((PrestableMap.isStableMap_iff F).mp h) K idS
    let hfst : pullback q idS ⟶ V := pullback.fst q idS
    have hhc : hfst ≫ q = pullback.snd q idS :=
      pullback.condition.trans (Category.comp_id (pullback.snd q idS))
    haveI : IsIso hfst := inferInstance
    have hpost : ((F.pullback idS).postcomp hfst hhc).IsStableFiber :=
      (PrestableMap.isStableFiber_postcomp_iff (F := F.pullback idS) hfst hhc).mpr h0
    refine (PrestableMap.isStableFiber_iff_of_iso
      (PrestableMap.pullbackIdIso F)).mp ?_
    exact hpost

/-- On a prestable curve over an algebraically closed field, an ample invertible sheaf has
positive Euler degree on the normalization of every irreducible component. -/
theorem eulerDegree_normalization_pos_of_isAmple
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : Stacks.Ample.IsAmple X L.obj)
    (v : Set X) (hv : v ∈ irreducibleComponents X) :
    let g := X.fromSpecResidueField hv.1.genericPoint
    letI : g.normalization.Over (Spec (.of K)) := ⟨g.fromNormalization ≫ (X ↘ Spec (.of K))⟩
    1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback g.fromNormalization).obj L) := by
  classical
  haveI hFC : FamilyOfCurves (X ↘ Spec (.of K)) :=
    TauCeti.AlgebraicGeometry.PrestableFamily.familyOfCurves (X ↘ Spec (.of K))
  have hdim : topologicalKrullDim X ≤ 1 :=
    ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field
      (X ↘ Spec (.of K))).mp inferInstance).2
  have hLmodules : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple X L.obj :=
    Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X L.obj hL
  intro g
  haveI : AlgebraicGeometry.IsNoetherian X :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field K
      (X ↘ Spec (.of K))
  -- build the `genericPointsOne` point of the component `v`
  let w : irreducibleComponents X := ⟨v, hv⟩
  have hw : (w : Set X) ∈ irreducibleComponents X := w.property
  let ζg : genericPoints X := genericPoints.ofComponent w
  have hcl : closure ({ζg.val} : Set X) = v := by
    have h' := congrArg Subtype.val (genericPoints.component_ofComponent w)
    simpa [ζg, w, genericPoints.component] using h'
  obtain ⟨hdimX, heqdim⟩ :=
    HodgeAtoms.Stack.topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily
      (K := K) (p := X ↘ Spec (.of K))
  let ζ : Stacks.AlgebraicGeometry.ComponentDegrees.genericPointsOne X :=
    ⟨ζg.val, by
      rw [Stacks.AlgebraicGeometry.ComponentDegrees.mem_genericPointsOne_iff]
      refine ⟨ζg.property, ?_⟩
      rw [hcl]
      rw [heqdim.topologicalKrullDim_eq_of_mem_irreducibleComponents hv]
      exact hdimX⟩
  letI : (X.irreducibleComponent (w : Set X) hw).Over (Spec (.of K)) :=
    ⟨X.irreducibleComponentι (w : Set X) hw ≫ (X ↘ Spec (.of K))⟩
  letI : (X.fromSpecResidueField hw.1.genericPoint).normalization.Over (Spec (.of K)) :=
    ⟨(X.fromSpecResidueField hw.1.genericPoint).fromNormalization ≫ (X ↘ Spec (.of K))⟩
  obtain ⟨ν, hcurveC, hcurveN, hfin, hmod, hover, hcompat⟩ :=
    HodgeAtoms.component_generic_normalization_is_modification K (X ↘ Spec (.of K)) hw
  haveI : Scheme.IsCurveOver (X := X.irreducibleComponent (w : Set X) hw) K := hcurveC
  haveI : Scheme.IsCurveOver
      (X := (X.fromSpecResidueField hw.1.genericPoint).normalization) K := hcurveN
  haveI : IsFinite ν := hfin
  haveI : TauCeti.AlgebraicGeometry.IsModification ν := hmod
  haveI : ν.IsOver (Spec (.of K)) := hover
  letI : (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).Over
      (Spec (.of K)) :=
    ⟨(Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
      (X ↘ Spec (.of K))⟩
  haveI : AlgebraicGeometry.IsIntegral
      (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ) :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isIntegral_reducedComponent X ζ
  haveI : IsProper ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
      (X ↘ Spec (.of K))) :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isProper_reducedComponentι_comp K
      (X ↘ Spec (.of K)) ζ
  haveI hcurveZ :
      (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).IsCurveOver K :=
    Scheme.isCurveOver_iff.mpr ⟨inferInstance,
      inferInstanceAs (IsProper
        ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
          (X ↘ Spec (.of K)))),
      Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent X ζ⟩
  haveI hInvZ : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).toRingedSpace.presheaf
      (Stacks.structureSheafRing
        (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent X ζ).toRingedSpace).property
      ((AlgebraicGeometry.Scheme.Modules.pullback
        (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L.obj) :=
    Stacks.Modules.isInvertible_pullback _ _
  have hposZ := Stacks.AlgebraicGeometry.invertibleCurveDegree_reducedComponent_pos_of_isAmple
    K (X ↘ Spec (.of K)) hdim L.obj hLmodules ζ
  have hdegZ : Stacks.AlgebraicGeometry.invertibleCurveDegree K
        ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
          (X ↘ Spec (.of K)))
        (Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent_le
          X hdim ζ)
        ((AlgebraicGeometry.Scheme.Modules.pullback
          (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L.obj)
      = ((InvertibleSheaf.pullback
          (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L).eulerDegree K := by
    rw [InvertibleSheaf.eulerDegree_eq_sub_unit]
    exact HodgeAtoms.BlowupCoefficientRings.invertibleCurveDegree_eq_eulerCharBelow_sub _ _
  have hξC : (X.irreducibleComponentι (w : Set X) hw)
      (genericPoint (X.irreducibleComponent (w : Set X) hw)) = ζ.val := by
    haveI : AlgebraicGeometry.IsIntegral (X.irreducibleComponent (w : Set X) hw) :=
      inferInstance
    have hr : Set.range (X.irreducibleComponentι (w : Set X) hw).base = (w : Set X) := by
      show Set.range ((X.irreducibleComponentIdeal (w : Set X) hw).subschemeι).base =
        (w : Set X)
      rw [Scheme.IdealSheafData.range_subschemeι,
        Hironaka.Resolution.support_irreducibleComponentIdeal']
    have hw2 : (w : Set X) = closure ({ζ.val} : Set X) := by
      simpa [w, ζ] using hcl.symm
    set η := (X.irreducibleComponentι (w : Set X) hw)
      (genericPoint (X.irreducibleComponent (w : Set X) hw)) with hη_def
    have hclosure : closure ({η} : Set X) = closure ({ζ.val} : Set X) := by
      rw [hη_def, ← Set.image_singleton,
        (X.irreducibleComponentι (w : Set X) hw).isClosedEmbedding.closure_image_eq,
        genericPoint_closure, Set.image_univ, hr, hw2]
    exact isGenericPoint_closure.eq (hclosure ▸ isGenericPoint_closure)
  obtain ⟨ψ, hψiso, hψ⟩ :=
    Stacks.AlgebraicGeometry.ComponentDegrees.exists_isIso_hom_to_reducedComponent
      (X.irreducibleComponentι (w : Set X) hw) ζ hξC
  haveI : IsIso ψ := hψiso
  haveI : ψ.IsOver (Spec (.of K)) := ⟨by
    show ψ ≫ ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
        (X ↘ Spec (.of K)))
      = (X.irreducibleComponentι (w : Set X) hw) ≫ (X ↘ Spec (.of K))
    rw [← Category.assoc, hψ]⟩
  have hdegZC : ((InvertibleSheaf.pullback
        (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L).eulerDegree K
      = ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj L).eulerDegree K := by
    have e2 : (InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj L ≅
        (InvertibleSheaf.pullback ψ).obj ((InvertibleSheaf.pullback
          (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L) := by
      rw [← hψ]
      exact (InvertibleSheaf.pullbackComp ψ
        (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).symm.app L
    rw [InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso e2),
      HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.eulerDegree_pullback_of_isModification
        K ψ ((InvertibleSheaf.pullback
          (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L)]
  have hdegC : ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj L).eulerDegree K
      = ((InvertibleSheaf.pullback
          (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj L).eulerDegree K := by
    have e1 : (InvertibleSheaf.pullback
          (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj L ≅
        (InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj L) := by
      rw [← hcompat]
      exact (InvertibleSheaf.pullbackComp ν (X.irreducibleComponentι (w : Set X) hw)).symm.app L
    rw [InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso e1)]
    exact (HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.eulerDegree_pullback_of_isModification
      K ν ((InvertibleSheaf.pullback (X.irreducibleComponentι (w : Set X) hw)).obj L)).symm
  have hposNorm : (0 : ℤ) < InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj L) := by
    calc (0 : ℤ) < Stacks.AlgebraicGeometry.invertibleCurveDegree K
            ((Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ) ≫
              (X ↘ Spec (.of K)))
            (Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_reducedComponent_le
              X hdim ζ)
            ((AlgebraicGeometry.Scheme.Modules.pullback
              (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L.obj) :=
          hposZ
      _ = ((InvertibleSheaf.pullback
            (Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponentι X ζ)).obj L).eulerDegree K :=
          hdegZ
      _ = ((InvertibleSheaf.pullback
            (X.irreducibleComponentι (w : Set X) hw)).obj L).eulerDegree K := hdegZC
      _ = ((InvertibleSheaf.pullback
            (X.fromSpecResidueField hw.1.genericPoint).fromNormalization).obj L).eulerDegree K :=
          hdegC
  exact_mod_cast hposNorm


/-- A family relatively ample over an open `V` has ample base change to every field-valued
point of `V`. -/
theorem isAmple_pullbackModule_of_isRelativelyAmple_restrict
    {X S : Scheme.{0}} (f : X ⟶ S) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] {V : S.Opens}
    (hV : Stacks.RelativeAmple.IsRelativelyAmple (f ∣_ V)
      (Stacks.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ V).ι L))
    {K : Type} [Field K] {X' : Scheme.{0}} {y : Spec (.of K) ⟶ S} {g' : X' ⟶ X}
    {f' : X' ⟶ Spec (.of K)} (sq : IsPullback g' f' f y)
    (ht : y (IsLocalRing.closedPoint K) ∈ V) :
    Stacks.Ample.IsAmple X' (Stacks.AmpleLocallyClosed.pullbackModule g' L) := by
  have hrange : Set.range y.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint K), V.range_ι]
  let y' := IsOpenImmersion.lift V.ι y hrange
  have hy' : y' ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
  have hR := (AlgebraicGeometry.isPullback_morphismRestrict f V).flip
  let g'' : X' ⟶ f ⁻¹ᵁ V := hR.lift g' (f' ≫ y') (by rw [Category.assoc, hy', sq.w])
  have hg'' : g'' ≫ (f ⁻¹ᵁ V).ι = g' := hR.lift_fst _ _ _
  have hleft : IsPullback g'' f' (f ∣_ V) y' := by
    refine IsPullback.of_right ?_ (hR.lift_snd _ _ _) hR
    rwa [hg'', hy']
  have hamp := (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f' _).mp
    (Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback hleft
      (Stacks.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ V).ι L) hV)
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((Stacks.RelativeAmpleBaseChange.pullbackModuleCompIso g'' (f ⁻¹ᵁ V).ι L).symm ≪≫
      Stacks.RelativeAmpleBaseChange.pullbackModuleCongr hg'' L)).mp hamp

/-- An invertible module whose base change to a field-valued point of the base is ample is
relatively ample over an open neighbourhood of the image of the point. -/
theorem exists_mem_isRelativelyAmple_of_isAmple_pullbackModule
    {X S : Scheme.{0}} (f : X ⟶ S) [IsProper f] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] {K : Type} [Field K] {X' : Scheme.{0}}
    {y : Spec (.of K) ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ Spec (.of K)}
    (sq : IsPullback g' f' f y)
    (hamp : Stacks.Ample.IsAmple X' (Stacks.AmpleLocallyClosed.pullbackModule g' L)) :
    ∃ V : S.Opens, y (IsLocalRing.closedPoint K) ∈ V ∧
      Stacks.RelativeAmple.IsRelativelyAmple (f ∣_ V)
        (Stacks.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ V).ι L) := by
  let t := y (IsLocalRing.closedPoint K)
  let φ := S.descResidueField (Scheme.stalkClosedPointTo y)
  have hy : Spec.map φ ≫ S.fromSpecResidueField t = y :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S y
  have hF := IsPullback.of_hasPullback f (S.fromSpecResidueField t)
  let a : X' ⟶ f.fiber t := hF.lift g' (f' ≫ Spec.map φ) (by rw [Category.assoc, hy, sq.w])
  have ha : a ≫ f.fiberι t = g' := hF.lift_fst _ _ _
  have hleft : IsPullback a f' (f.fiberToSpecResidueField t) (Spec.map φ) := by
    refine IsPullback.of_right ?_ (hF.lift_snd _ _ _) hF
    change IsPullback (a ≫ f.fiberι t) f' f (Spec.map φ ≫ S.fromSpecResidueField t)
    rwa [ha, hy]
  have hrelK : Stacks.RelativeAmple.IsRelativelyAmple f'
      (Stacks.AmpleLocallyClosed.pullbackModule a
        (Stacks.AmpleLocallyClosed.pullbackModule (f.fiberι t) L)) :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f' _).mpr
      ((Stacks.RelativeVeryAmple.isAmple_congr _ _
        ((Stacks.RelativeAmpleBaseChange.pullbackModuleCongr ha L).symm ≪≫
          Stacks.RelativeAmpleBaseChange.pullbackModuleCompIso a (f.fiberι t) L)).mp hamp)
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  have : Surjective (Spec.map φ) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have hcov : Presieve.ofArrows (fun _ : PUnit.{1} => Spec (CommRingCat.of K))
      (fun _ => Spec.map φ) ∈ Scheme.fpqcPrecoverage (Spec (S.residueField t)) := by
    rw [Presieve.ofArrows_pUnit]
    exact (Spec.map φ).singleton_mem_fpqcPrecoverage
  have hrelt := (Stacks.Descent.isRelativelyAmple_iff_forall_of_fpqcCover hcov
    (f.fiberToSpecResidueField t)
    (Stacks.AmpleLocallyClosed.pullbackModule (f.fiberι t) L)
    (fun _ => hleft)).mpr (fun _ => hrelK)
  exact Stacks.AmpleFibreLimit.exists_mem_isRelativelyAmple_of_isAmple_fibre f L t
    ((Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple _ _).mp hrelt)

/-- The ample locus of the fibres of a proper family for an invertible module is open: there is
an open `U ⊆ S` such that every field-valued point whose closed point lies in `U` has ample
pullback module, and conversely. -/
theorem exists_opens_forall_mem_iff_isAmple
    {X S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (f : X ⟶ S) [IsProper f] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] :
    ∃ U : S.Opens, ∀ (K : Type) [Field K] (y : Spec (.of K) ⟶ S)
      (X' : Scheme.{0}) (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of K)) [IsProper f']
      (sq : IsPullback g' f' f y),
      (y (IsLocalRing.closedPoint K) ∈ U ↔
        Stacks.Ample.IsAmple X' (Stacks.AmpleLocallyClosed.pullbackModule g' L)) := by
  let 𝒱 : Set S.Opens :=
    {V | Stacks.RelativeAmple.IsRelativelyAmple (f ∣_ V)
      (Stacks.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ V).ι L)}
  refine ⟨sSup 𝒱, fun K _ y X' g' f' _ sq => ?_⟩
  constructor
  · intro ht
    obtain ⟨V, hV, htV⟩ := TopologicalSpace.Opens.mem_sSup.mp ht
    exact isAmple_pullbackModule_of_isRelativelyAmple_restrict f L hV sq htV
  · intro hamp
    obtain ⟨V, hyV, hV⟩ :=
      exists_mem_isRelativelyAmple_of_isAmple_pullbackModule f L sq hamp
    exact TopologicalSpace.Opens.mem_sSup.mpr ⟨V, hV, hyV⟩



end HodgeAtoms.HilbertGraph
