module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.invertible_sheaf_invertible_module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_functor
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.RepresentedBy
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.MvPolynomial.Funext
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EulerPolynomialProper
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.ClosurePointDimension.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPower
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.Algebra.Polynomial.Decomposition
import TauCeti.Algebra.MvPolynomial.AevalConstX
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctorClosedImmersionLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyBounded
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveClosedImmersionFibreHilbert
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import StacksFrontier.AlgebraicGeometry.Stacks.ObjectPropertyClosedLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf.api
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.Topologies.Ph.ChowConsumption
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.opens
public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits Opposite

universe u

open HodgeAtoms.BihomogeneousHilbert
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)

/-- The underlying module of an invertible sheaf is invertible in the Stacks sense. -/
instance isInvertibleModule_of_invertibleSheafObj' {X : Scheme.{u}}
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    Stacks.Ample.IsInvertibleModule X L.obj :=
  HodgeAtoms.invertibleSheaf_isInvertibleModule L

theorem stacksIsAmple_of_tauCetiIsAmple' {X : Scheme.{u}} (L : InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : (LineBundleClass.mk L).IsAmple) : Stacks.Ample.IsAmple X L.obj := by
  have hTauInv : ∀ (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M],
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
    intro M _
    have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
        Nonempty (M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :=
      fun x => Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X M x
    choose V hxV he using hloc
    let τ : TauCeti.SheafOfModules.LocalTrivializations.{u, u, u} M :=
      TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem X V hxV
        (fun x => (Classical.choice (he x)).symm)
    exact τ.isInvertible
  have hPowClass : ∀ n : ℕ,
      ∃ (hK : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj (n : ℤ))),
        LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ =
          (LineBundleClass.mk L) ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj 0) := hTauInv _
      refine ⟨h0, ?_⟩
      rw [pow_zero]
      exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff).mpr
        ⟨Stacks.Ample.tensorPowModuleZeroIso X L.obj⟩
    | succ k ih =>
      obtain ⟨hk, hk_eq⟩ := ih
      have hs : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ)) := hTauInv _
      refine ⟨hs, ?_⟩
      let e1 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) :=
        TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
          (Stacks.Ample.tensorPowModuleOneIso X L.obj).symm
      let e2 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) := by
        letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
        let e1' : (Stacks.Ample.tensorPowModule X L.obj (k : ℤ) ⊗
            Stacks.Ample.tensorPowModule X L.obj 1) ≅
            ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) :=
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _
        let e2' : ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
                (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) ≅
            (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
              ((Stacks.Ample.tensorPowModule X L.obj (k : ℤ)).val ⊗
                (Stacks.Ample.tensorPowModule X L.obj 1).val) :=
          eqToIso (by
            change (Stacks.SheafOfModules.Tensor.sheafification _).obj
              (Stacks.PresheafOfModules.tensorObj _ _) = _
            rw [Stacks.SheafOfModules.Tensor.sheafification_def]
            rfl)
        exact (e1' ≪≫ e2' ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf _ _).symm).symm ≪≫
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _ ≪≫
          Stacks.Ample.tensorPowModuleAddIso X L.obj (k : ℤ) 1
      let e3 : Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ) :=
        eqToIso (by congr 1)
      let eTau : (InvertibleSheaf.tensorProduct
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L).obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj :=
        InvertibleSheaf.tensorProductObjIso
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L ≪≫
          SheafOfModules.tensorUnderlyingIso
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj).symm
      rw [pow_succ, ← hk_eq, ← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
      exact ((TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr
        ⟨eTau ≪≫ e1 ≪≫ e2 ≪≫ e3⟩).symm
  refine (Stacks.Ample.isAmple_iff X L.obj).mpr ⟨hL.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, hforall⟩ := hL.exists_pos_forall_mk_eq x
  obtain ⟨s, hx, haff⟩ := hforall (L.objTensorPow n)
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow L n)
  obtain ⟨hK, hKeq⟩ := hPowClass n
  haveI : Stacks.Ample.IsInvertibleModule X (L.objTensorPow n).obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  obtain ⟨ep⟩ := (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mp
    (show LineBundleClass.mk (L.objTensorPow n) =
      LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow, hKeq])
  refine ⟨n, hn, ep.hom.app ⊤ s, (L.objTensorPow n).obj.nonvanishingLocus s, ?_, hx, haff⟩
  rw [Stacks.Ample.nonvanishingLocus_congr ep s]
  obtain ⟨h', hlocus⟩ :=
    HodgeAtoms.stacksInvertible_exists_tauCetiInvertible_and_nonvanishingLocus_eq
      X (L.objTensorPow n).obj
  rw [← hlocus s]

/-- Near every point of the base there is an affine open over which the tensor product of
the two invertible sheaves is ample in the Stacks sense. -/
theorem exists_isAmple_opens {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)) (s : S) :
    ∃ (V : S.Opens) (_ : IsAffineOpen V), s ∈ V ∧
      Stacks.Ample.IsAmple (w ⁻¹ᵁ V).toScheme
        (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)).obj) := by
  obtain ⟨_hqc, hlocal⟩ := (HodgeAtoms.isSheafRelativelyAmple_iff w
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)).mp hA
  obtain ⟨V, hsV, m, hm, F, hF, j, hj, hcomm, ⟨e⟩⟩ := hlocal s
  set Λ := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂ with hΛdef
  set Λ' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj Λ with hΛ'def
  set A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (V : Scheme.{u})).obj F).obj with hAdef
  have hgen : CategoryTheory.CommMon.IsGeneratedInDegreeOne A :=
    TauCeti.AlgebraicGeometry.isGeneratedInDegreeOne_gradedSymmetricAlgebra F
  haveI : F.obj.IsFinitePresentation := hF.2
  haveI : (A.X 1).IsFiniteType := by
    rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X]
    obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F.obj
    refine ⟨⟨σ.I, σ.X, σ.coversTop, fun i =>
      SheafOfModules.GeneratingSections.equivOfIso
        ((SheafOfModules.overFunctor _ (σ.X i)).mapIso
          ((SheafOfModules.symmetricPowerOneIso (V : Scheme.{u}).sheaf).app F.obj)).symm
        (σ.generators i)⟩, ⟨fun i => ?_⟩⟩
    haveI := SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType (p := σ) i
    infer_instance
  have hO1 : (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ⟨A.relativeProjTwistingSheaf 1,
          A.isInvertible_relativeProjTwistingSheaf hgen 1⟩).IsRelativelyAmple
        A.relativeProjToBase :=
    (A.isRelativelyAmple_relativeProjTwistingSheaf_iff hgen one_pos).mpr (by
      haveI := A.isProper_relativeProjToBase_of_isGeneratedInDegreeOne hgen
      infer_instance)
  haveI : AlgebraicGeometry.IsProper w :=
    AlgebraicGeometry.IsGrothendieckProjective.isProper w
  haveI : AlgebraicGeometry.IsProper (morphismRestrict w V) := inferInstance
  haveI : AlgebraicGeometry.IsProper j := by
    haveI : AlgebraicGeometry.IsProper (j ≫ A.relativeProjToBase) := by
      rw [hcomm]; infer_instance
    exact AlgebraicGeometry.IsProper.of_comp j A.relativeProjToBase
  haveI : AlgebraicGeometry.IsImmersion j := hj
  have hjclosed : AlgebraicGeometry.IsClosedImmersion j :=
    Stacks.AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper j
  haveI : AlgebraicGeometry.IsAffineHom j := inferInstance
  have hclass : (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ') ^ m =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ⟨A.relativeProjTwistingSheaf 1,
            A.isInvertible_relativeProjTwistingSheaf hgen 1⟩) := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr ⟨e⟩
  have hΛ'pow : ((TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ') ^ m).IsRelativelyAmple
      (morphismRestrict w V) := by
    rw [hclass, ← hcomm]
    exact hO1.pullback j
  have hΛ' : (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ').IsRelativelyAmple
      (morphismRestrict w V) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_pow hm hΛ'pow
  obtain ⟨V₀ᵥ, hV₀ᵥaff, hsV₀ᵥ, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (U := (⊤ : (V : Scheme.{u}).Opens)) (x := (⟨s, hsV⟩ : (V : Scheme.{u})))
      (TopologicalSpace.Opens.mem_top _)
  refine ⟨V.ι ''ᵁ V₀ᵥ, hV₀ᵥaff.image_of_isOpenImmersion V.ι, ?_, ?_⟩
  · exact ⟨⟨s, hsV⟩, hsV₀ᵥ, rfl⟩
  · set Λ₀ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι).obj Λ with hΛ₀def
    haveI : Stacks.Ample.IsInvertibleModule (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).toScheme Λ₀.obj :=
      HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible Λ₀
    apply stacksIsAmple_of_tauCetiIsAmple' Λ₀
    have hrange : Set.range (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι) =
        Set.range (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rw [Scheme.Opens.range_ι]
        show w ((w ⁻¹ᵁ V).ι (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι y)) ∈ V.ι ''ᵁ V₀ᵥ
        have hpt : w ((w ⁻¹ᵁ V).ι (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι y)) =
            V.ι (morphismRestrict w V (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι y)) := by
          rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, ← morphismRestrict_ι,
            AlgebraicGeometry.Scheme.Hom.comp_apply]
        rw [hpt]
        exact ⟨_, y.2, rfl⟩
      · intro hx
        rw [Scheme.Opens.range_ι] at hx
        have hx' : w x ∈ V.ι ''ᵁ V₀ᵥ := hx
        obtain ⟨y, hy, hyx⟩ := hx'
        have hxV : x ∈ w ⁻¹ᵁ V := by
          have h2 : w x ∈ V := by
            rw [← hyx]
            exact y.2
          exact h2
        refine ⟨⟨(⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme), ?_⟩, rfl⟩
        show morphismRestrict w V (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) ∈ V₀ᵥ
        have h2 : V.ι (morphismRestrict w V (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme)) = V.ι y := by
          have hpt : ((w ⁻¹ᵁ V).ι ≫ w) (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) =
              (morphismRestrict w V ≫ V.ι) (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) := by
            rw [morphismRestrict_ι]
          exact hpt.symm.trans hyx.symm
        have h3 : morphismRestrict w V (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) = y :=
          Subtype.ext h2
        rw [h3]
        exact hy
    let e₀ := IsOpenImmersion.isoOfRangeEq
      (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι) (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι hrange
    have hample1 : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ')).IsAmple :=
      hΛ'.isAmple_pullback V₀ᵥ hV₀ᵥaff
    have hfac : e₀.hom ≫ (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι =
        ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
    have hmkΛ₀ : TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ₀ =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback e₀.inv
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
            ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ')) := by
      calc TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ₀ =
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback
              (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ) := by
            rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback
              (e₀.inv ≫ (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι))
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ) := by
            rw [← hfac, CategoryTheory.Iso.inv_hom_id_assoc]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback e₀.inv
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
                (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι)
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ)) :=
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp _ _ _).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback e₀.inv
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
                ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ')) := by
            congr 1
            rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
              TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    rw [hmkΛ₀]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_pullback_iff_of_isIso
      e₀.inv _).mpr hample1

/-- An ample invertible sheaf on a proper scheme over a base admits a closed immersion
into a relative projective space pulling `𝒪(1)` back to a positive tensor power. -/
theorem exists_closedImmersion_projectiveSpaceOver_of_isAmple' {V Wv : Scheme.{u}}
    (wv : Wv ⟶ V) [IsProper wv]
    (Λv : TauCeti.AlgebraicGeometry.InvertibleSheaf Wv)
    (hΛ : Stacks.Ample.IsAmple Wv Λv.obj) :
    ∃ (n d : ℕ), 0 < d ∧ ∃ (i : Wv ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V),
      IsClosedImmersion i ∧ i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = wv ∧
      Nonempty ((TauCeti.tensorPow Λv d).obj ≅
        (Scheme.Modules.pullback i).obj
          (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V)) := by
  haveI : Stacks.Ample.IsInvertibleModule Wv Λv.obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible Λv
  obtain ⟨d₀, hd₀, h⟩ :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.exists_isClosedImmersion_projectiveSpaceOver_of_isAmple
      wv Λv.obj hΛ
  obtain ⟨n, i, hi, hcomm, ⟨e⟩⟩ := h d₀ le_rfl
  refine ⟨n, d₀, hd₀, i, hi, hcomm, ?_⟩
  obtain ⟨hK, hKeq⟩ := HodgeAtoms.tensorPowModule_mk_eq_pow Wv Λv d₀
  obtain ⟨f⟩ := (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mp
    (show LineBundleClass.mk
        (⟨Stacks.Ample.tensorPowModule Wv Λv.obj (d₀ : ℤ), hK⟩ :
          TauCeti.AlgebraicGeometry.InvertibleSheaf Wv) =
      LineBundleClass.mk (TauCeti.tensorPow Λv d₀) by
      rw [hKeq, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow])
  exact ⟨f.symm ≪≫ e⟩

