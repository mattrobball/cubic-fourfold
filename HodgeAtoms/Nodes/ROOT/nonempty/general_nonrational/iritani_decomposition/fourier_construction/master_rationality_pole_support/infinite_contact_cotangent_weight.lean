module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.CategoryTheory.Endomorphism
import Hironaka.Algebra.RegularSmooth.Regular
import Hironaka.Algebra.RegularSmooth.SchemeForms
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.stability_iff_finite_automorphisms
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.conjugate_aut»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.normalization_lift»
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.smooth_locus_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.special_point_setup
import StacksCore.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.QuasiFinitePoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ChartPoint
import StacksFrontier.AlgebraicGeometry.Variety.JacobsonClosedPoints
import StacksFrontier.AlgebraicGeometry.Curves.GenusZero.AutomorphismSchemeSmoothCurve
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.BadPointsMeasure
import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.GroupTheory.OrderOfElement

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- On a genus-zero stable map over an algebraically closed field `K`, for every irreducible
component `E` of the source curve, the group of automorphisms of the component normalization over
`Spec K` that preserve the special points and commute with the target map is finite. -/
theorem stableMap_markedComponent_aut_finite
    {S Y : Scheme.{u}} (sY : Y ⟶ S) {K : Type u} [Field K] [IsAlgClosed K]
    (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY k n)
    (hstab : PrestableMap.IsStableMap ξ.of.obj)
    {E : Set ξ.of.obj.curve.total} (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    let T_E : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
      ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}
    Finite {σ : f.normalization ≅ f.normalization //
      σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
      (∀ x ∈ T_E, σ.hom x ∈ T_E) ∧
      σ.hom ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map} := by
  classical
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  let T_E : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
    ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}
  show Finite {σ : f.normalization ≅ f.normalization //
    σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
    (∀ x ∈ T_E, σ.hom x ∈ T_E) ∧
    σ.hom ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map}
  have : Stacks.AlgebraicGeometry.IsNormal f.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField hE.1.genericPoint
  have : AlgebraicGeometry.IsIntegral f.normalization :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _
  have : AlgebraicGeometry.IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K C.toBase hE.1.genericPoint
  have : AlgebraicGeometry.IsNoetherian C.total := {
    __ := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian C.toBase
    __ := QuasiCompact.compactSpace_of_compactSpace C.toBase }
  let : f.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
  have : AlgebraicGeometry.IsProper (f.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (AlgebraicGeometry.IsProper (ν ≫ C.toBase))
  obtain ⟨-, -, hcurveN, -, -, -⟩ :=
    HodgeAtoms.component_generic_normalization_is_modification K C.toBase hE
  have : f.normalization.IsCurveOver K := hcurveN
  have hdim1 : topologicalKrullDim f.normalization = 1 :=
    AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one K
  by_cases hcontr : ξ.of.obj.IsContractedComponent E
  · -- Contracted case: stability gives ≥ 3 special points, so `Aut(ℙ¹_K, T_E)` is finite.
    have hfinPull : Finite (Aut ((markedMapPull sY n
        (Over.homMk (𝟙 (Spec (.of K))) (Category.id_comp k) :
          Over.mk (𝟙 (Spec (.of K)) ≫ k) ⟶ Over.mk k)).obj ξ)) :=
      ((stable_iff_finite_aut sY n).2 (Spec (.of K)) k ξ).mp hstab K (𝟙 (Spec (.of K)))
    let ePull : (markedMapPull sY n (Over.homMk (𝟙 (Spec (.of K))) (Category.id_comp k) :
        Over.mk (𝟙 (Spec (.of K)) ≫ k) ⟶ Over.mk k)).obj ξ ≅ ξ :=
      (markedMapPullId sY n (Over.mk k)).app ξ
    have conj_inj : ∀ {𝒞 : Type _} [Category 𝒞] {A B : 𝒞} (e : A ≅ B) {g₁ g₂ : Aut B},
        Aut.of (e ≪≫ g₁.asIso ≪≫ e.symm) = Aut.of (e ≪≫ g₂.asIso ≪≫ e.symm) → g₁ = g₂ := by
      intro 𝒞 _ A B e g₁ g₂ h
      have hhom : e.hom ≫ g₁.asIso.hom ≫ e.inv = e.hom ≫ g₂.asIso.hom ≫ e.inv :=
        congrArg (fun u => u.asIso.hom) h
      have h1 : e.inv ≫ (e.hom ≫ g₁.asIso.hom ≫ e.inv) ≫ e.hom =
          e.inv ≫ (e.hom ≫ g₂.asIso.hom ≫ e.inv) ≫ e.hom := by rw [hhom]
      have h2 : ∀ x : B ⟶ B, e.inv ≫ (e.hom ≫ x ≫ e.inv) ≫ e.hom = x := fun x => by
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [h2, h2] at h1
      exact Aut.ext (Iso.ext h1)
    have hfinAut : Finite (Aut ξ) :=
      Finite.of_injective (fun g : Aut ξ => Aut.of (ePull ≪≫ g.asIso ≪≫ ePull.symm))
        (fun _ _ h => conj_inj ePull h)
    have hcard : 3 ≤ T_E.ncard := ((stable_iff_finite_aut sY n).1 K k ξ).mpr hfinAut E hcontr
    have : Stacks.AlgebraicGeometry.IsCurve K (f.normalization ↘ Spec (.of K)) :=
      { toIsVariety :=
          { toIsIntegral := inferInstance
            toIsSeparated := inferInstance
            toLocallyOfFiniteType := inferInstance
            toQuasiCompact := inferInstance }
        topologicalKrullDim_eq_one := hdim1 }
    have hreg : Stacks.AlgebraicGeometry.IsRegular f.normalization :=
      (Stacks.AlgebraicGeometry.isRegular_iff_isNormal_of_isCurve K
        (f.normalization ↘ Spec (.of K))).mpr inferInstance
    have : AlgebraicGeometry.Smooth (f.normalization ↘ Spec (.of K)) :=
      Stacks.AlgebraicGeometry.smooth_of_isRegular_of_perfectField K _ hreg
    have hXunit := HodgeAtoms.genusZeroCurve_structure_sheaf_h1_vanishing ξ.of.property
    have hsub :=
      HodgeAtoms.subsingleton_cohomology_one_normalization_of_irreducibleComponent K
        C.toBase hXunit hE
    have hgen0 : Stacks.AlgebraicGeometry.genus (f.normalization ↘ Spec (.of K)) = 0 := by
      apply Stacks.AlgebraicGeometry.genus_eq_zero_of_isZero
      refine (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup K _ _ 1).mpr ?_
      have hsH : Subsingleton (CategoryTheory.Sheaf.H
          ((SheafOfModules.toSheaf f.normalization.ringCatSheaf).obj
            (SheafOfModules.unit f.normalization.ringCatSheaf)) 1) := hsub
      exact (Stacks.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH
        f.normalization.ringCatSheaf 1 _).mpr hsH
    obtain ⟨e⟩ := Stacks.AlgebraicGeometry.GenusZero.nonempty_iso_projectiveLineOver_of_genus_eq_zero
      (f.normalization ↘ Spec (.of K)) hgen0
    let φ : f.normalization ≅ Stacks.AlgebraicGeometry.projectiveLine K :=
      (Over.forget (Spec (.of K))).mapIso e
    have hφ : φ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) = ν ≫ C.toBase :=
      e.hom.w
    have hTfin : T_E.Finite := by
      let : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
      have : AlgebraicGeometry.IsProper (C.total ↘ Spec (.of K)) :=
        inferInstanceAs (AlgebraicGeometry.IsProper C.toBase)
      have hnodal : AtWorstNodalOfRelativeDimensionOne (C.total ↘ Spec (.of K)) :=
        PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := C.toBase)
      have hfin : (((C.total ↘ Spec (.of K)).smoothLocus : Set C.total)ᶜ ∪
          ⋃ j, Set.range (C.marking j)).Finite :=
        (C.total.finite_compl_smoothLocus hnodal).union
          (Set.finite_iUnion fun j => Set.finite_range _)
      refine (ν.finite_preimage hfin).subset fun x hx => ?_
      rcases hx with h | ⟨j, hj⟩
      · exact Or.inl h
      · exact Or.inr (Set.mem_iUnion_of_mem j hj)
    have hTclosed : IsClosed T_E := by
      have hclosedC : IsClosed (((C.toBase.smoothLocus : Set C.total)ᶜ) ∪
          ⋃ j : Fin n, Set.range (C.marking j)) :=
        C.toBase.smoothLocus.isOpen.isClosed_compl.union
          (isClosed_iUnion_of_finite fun j => (C.marking j).isClosedEmbedding.isClosed_range)
      have hEq : T_E = ν ⁻¹' (((C.toBase.smoothLocus : Set C.total)ᶜ) ∪
          ⋃ j : Fin n, Set.range (C.marking j)) := by
        ext x
        simp [T_E]
      rw [hEq]
      exact hclosedC.preimage ν.continuous
    have hcoe : (Scheme.homeoOfIso φ : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) =
        φ.hom := Scheme.coe_homeoOfIso φ
    have hfinImg : ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E).Finite :=
      hTfin.image _
    have hclosedImg : IsClosed
        ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E) := by
      have h := (Scheme.homeoOfIso φ).isClosedMap T_E hTclosed
      simpa [hcoe] using h
    have hncard : ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E).ncard =
        T_E.ncard := by
      have h := Set.ncard_image_of_injective T_E (Scheme.homeoOfIso φ).injective
      simpa [hcoe] using h
    have hcard' : 3 ≤
        ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E).ncard := by
      rw [hncard]; exact hcard
    have : JacobsonSpace (Stacks.AlgebraicGeometry.projectiveLine K) :=
      AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace
        (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
    have hpts : ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E,
        y ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K) := by
      intro y hy
      rw [mem_closedPoints_iff]
      exact Stacks.GlueSquishFactor.isClosed_singleton_of_mem_of_isClosed_of_finite
        hy hclosedImg hfinImg
    have hP1 : Finite {τ : Stacks.AlgebraicGeometry.projectiveLine K ≅
        Stacks.AlgebraicGeometry.projectiveLine K //
        τ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
          Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
        ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E,
          τ.hom y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E} :=
      finite_projectiveLineAut_preserving_of_three_le_ncard hfinImg hpts hcard'
    refine Finite.of_injective
      (fun σ : {σ : f.normalization ≅ f.normalization //
          σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
          (∀ x ∈ T_E, σ.hom x ∈ T_E) ∧
          σ.hom ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map} =>
        (⟨φ.symm ≪≫ σ.1 ≪≫ φ,
            conjugateAut_comp_structure φ hφ σ.1 σ.2.1,
            fun y hy => by
              rcases hy with ⟨x, hx, rfl⟩
              refine ⟨σ.1.hom x, σ.2.2.1 x hx, ?_⟩
              change φ.hom (σ.1.hom x) = φ.hom (σ.1.hom (φ.inv (φ.hom x)))
              rw [show φ.inv (φ.hom x) = (φ.hom ≫ φ.inv) x from rfl, Iso.hom_inv_id]
              rfl⟩ :
          {τ : Stacks.AlgebraicGeometry.projectiveLine K ≅
              Stacks.AlgebraicGeometry.projectiveLine K //
            τ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
              Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
            ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E,
              τ.hom y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T_E})) ?_
    intro σ₁ σ₂ h
    apply Subtype.ext
    apply Iso.ext
    have h' : φ.symm ≪≫ σ₁.1 ≪≫ φ = φ.symm ≪≫ σ₂.1 ≪≫ φ := congrArg Subtype.val h
    have hhom := congrArg Iso.hom h'
    simp only [Iso.trans_hom, Iso.symm_hom] at hhom
    have h1 := (cancel_epi φ.inv).mp hhom
    exact (cancel_mono φ.hom).mp h1
  · -- Non-contracted case: `ν ≫ ξ.of.obj.map` is quasi-finite at `genericPoint f.normalization`.
    let N := f.normalization
    let ηN : N := genericPoint N
    let mN : N ⟶ Limits.pullback sY k := ν ≫ ξ.of.obj.map
    have hν_ηN : ν ηN = hE.1.genericPoint := fromNormalization_genericPoint C.toBase E hE
    have hmN_base : mN ≫ Limits.pullback.snd sY k = ν ≫ C.toBase := by
      dsimp only [mN]
      rw [Category.assoc, ξ.of.obj.w]
    have hclosed_of_ne : ∀ x : N, x ≠ ηN → IsClosed ({x} : Set N) := by
      intro x hxne
      by_contra hnc
      have hsub : ∃ w ∈ closure ({x} : Set N), w ≠ x := by
        by_contra hall
        push Not at hall
        apply hnc
        have heq : closure ({x} : Set N) = {x} :=
          Set.Subset.antisymm (fun w hw => Set.mem_singleton_iff.mpr (hall w hw)) subset_closure
        rw [← heq]
        exact isClosed_closure
      obtain ⟨w, hwcl, hwne⟩ := hsub
      let cl : N → TopologicalSpace.IrreducibleCloseds N :=
        fun z => ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hlt : ∀ a b : N, b ⤳ a → a ≠ b → cl a < cl b := fun a b hsp hne => by
        refine lt_of_le_of_ne (closure_minimal (Set.singleton_subset_iff.mpr
          (specializes_iff_mem_closure.mp hsp)) isClosed_closure) ?_
        intro heq
        have hcoe : closure ({a} : Set N) = closure ({b} : Set N) := congrArg SetLike.coe heq
        have hba : a ⤳ b := specializes_iff_mem_closure.mpr
          (hcoe ▸ subset_closure (Set.mem_singleton b))
        exact hne (hsp.antisymm hba).eq.symm
      have h1 : cl w < cl x := hlt w x (specializes_iff_mem_closure.mpr hwcl) hwne
      have h2 : cl x < cl ηN := hlt x ηN (genericPoint_specializes x) hxne
      let p : LTSeries (TopologicalSpace.IrreducibleCloseds N) :=
        ((RelSeries.singleton _ (cl w)).snoc (cl x) h1).snoc (cl ηN)
          (by show cl x < cl ηN; exact h2)
      have hp : (p.length : WithBot ℕ∞) ≤ 1 :=
        (Order.LTSeries.length_le_krullDim p).trans hdim1.le
      exact absurd (show ((2 : ℕ) : WithBot ℕ∞) ≤ 1 from hp) (by decide)
    have hq : mN.QuasiFiniteAt ηN := by
      rw [Stacks.AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_exists_isOpen]
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
      intro x _ hmx
      by_contra hxne
      have hclosedx : IsClosed ({x} : Set N) := hclosed_of_ne x hxne
      have hsurj : letI : Algebra K ((Limits.pullback sY k).residueField (mN x)) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (Limits.pullback.snd sY k).appTop ≫
            (Limits.pullback sY k).Γevaluation (mN x)).hom.toAlgebra
          Function.Surjective (algebraMap K ((Limits.pullback sY k).residueField (mN x))) := by
        let : Algebra K ((Limits.pullback sY k).residueField (mN x)) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (Limits.pullback.snd sY k).appTop ≫
            (Limits.pullback sY k).Γevaluation (mN x)).hom.toAlgebra
        let : Algebra K (N.residueField x) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (ν ≫ C.toBase).appTop ≫
            N.Γevaluation x).hom.toAlgebra
        have hfin : Module.Finite K (N.residueField x) :=
          Stacks.AlgebraicGeometry.residueField_finite_of_closed_point K (ν ≫ C.toBase) x hclosedx
        have hint : Algebra.IsIntegral K (N.residueField x) :=
          Algebra.IsIntegral.of_finite K (N.residueField x)
        have hsurjX : Function.Surjective (algebraMap K (N.residueField x)) :=
          IsAlgClosed.algebraMap_bijective_of_isIntegral.2
        have hcomp : ∀ c : K, (mN.residueFieldMap x).hom
            (algebraMap K ((Limits.pullback sY k).residueField (mN x)) c) =
            algebraMap K (N.residueField x) c := fun c => by
          change (mN.residueFieldMap x).hom
            ((Limits.pullback sY k).Γevaluation (mN x)
              ((Limits.pullback.snd sY k).appTop ((Scheme.ΓSpecIso (.of K)).inv c))) =
            N.Γevaluation x ((ν ≫ C.toBase).appTop ((Scheme.ΓSpecIso (.of K)).inv c))
          rw [Scheme.Γevaluation_naturality_apply, ← hmN_base]
          rfl
        intro a
        obtain ⟨c, hc⟩ := hsurjX ((mN.residueFieldMap x).hom a)
        exact ⟨c, (mN.residueFieldMap x).hom.injective ((hcomp c).trans hc)⟩
      have hclosed_mx : IsClosed ({mN x} : Set ↥(Limits.pullback sY k)) := by
        let : Algebra K ((Limits.pullback sY k).residueField (mN x)) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (Limits.pullback.snd sY k).appTop ≫
            (Limits.pullback sY k).Γevaluation (mN x)).hom.toAlgebra
        have hsurj_res : Function.Surjective ((Limits.pullback.snd sY k).residueFieldMap (mN x)).hom := by
          intro a
          obtain ⟨b, hb⟩ := hsurj a
          refine ⟨(Spec (.of K)).Γevaluation ((Limits.pullback.snd sY k) (mN x))
            ((Scheme.ΓSpecIso (.of K)).inv.hom b), ?_⟩
          rw [Scheme.Γevaluation_naturality_apply, ← hb]
          simp [RingHom.algebraMap_toAlgebra]
        have hiso : IsIso ((Limits.pullback.snd sY k).residueFieldMap (mN x)) :=
          (ConcreteCategory.isIso_iff_bijective _).mpr
            ⟨((Limits.pullback.snd sY k).residueFieldMap (mN x)).hom.injective, hsurj_res⟩
        apply Stacks.AlgebraicGeometry.isClosed_singleton_of_isIso_residueFieldMap
          (Limits.pullback.snd sY k) (mN x) hiso
        have huniv : ({(Limits.pullback.snd sY k) (mN x)} : Set (Spec (.of K))) = Set.univ :=
          Set.eq_univ_of_forall fun y => Subsingleton.elim y _
        rw [huniv]
        exact isClosed_univ
      rw [hmx] at hclosed_mx
      have himg_N : mN '' Set.univ ⊆ {mN ηN} := by
        rintro _ ⟨y, -, rfl⟩
        exact ((genericPoint_specializes y).map mN.continuous).mem_closed hclosed_mx rfl
      have hE_sub : E ⊆ Set.range ν := by
        have hcl : closure {hE.1.genericPoint} ⊆ Set.range ν :=
          closure_minimal (Set.singleton_subset_iff.mpr ⟨ηN, hν_ηN⟩) ν.isClosedMap.isClosed_range
        have hEcl : closure {hE.1.genericPoint} = E :=
          hE.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
        intro z hz
        rw [← hEcl] at hz
        exact hcl hz
      apply hcontr
      rw [PrestableMap.isContractedComponent_iff]
      refine ⟨hE, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨ya, rfl⟩ := hE_sub ha
      obtain ⟨yb, rfl⟩ := hE_sub hb
      have h1 : mN ya = mN ηN := himg_N ⟨ya, trivial, rfl⟩
      have h2 : mN yb = mN ηN := himg_N ⟨yb, trivial, rfl⟩
      exact h1.trans h2.symm
    have hfin_arrows : {g : Spec (N.residueField ηN) ⟶ N |
        g (IsLocalRing.closedPoint ↥(N.residueField ηN)) = ηN ∧
        g ≫ mN = N.fromSpecResidueField ηN ≫ mN}.Finite := by
      let : Algebra ↥((Limits.pullback sY k).residueField (mN ηN)) ↥(N.residueField ηN) :=
        (mN.residueFieldMap ηN).hom.toAlgebra
      have : Module.Finite ↥((Limits.pullback sY k).residueField (mN ηN)) ↥(N.residueField ηN) :=
        hq.finite_residueField
      apply Set.Finite.subset (s := Set.range fun
        τ : ↥(N.residueField ηN) →ₐ[↥((Limits.pullback sY k).residueField (mN ηN))]
            ↥(N.residueField ηN) =>
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ N.fromSpecResidueField ηN)
      · exact Set.finite_range _
      · rintro g ⟨hg_pt, hg_f⟩
        let e := Scheme.SpecToEquivOfField ↥(N.residueField ηN) N g
        have he : e.1 = ηN := (Scheme.SpecToEquivOfField_apply_fst _ _ _).trans hg_pt
        let σ : N.residueField ηN ⟶ N.residueField ηN := (N.residueFieldCongr he).inv ≫ e.2
        have hg_eq : g = Spec.map σ ≫ N.fromSpecResidueField ηN := by
          have hg0 : Spec.map e.2 ≫ N.fromSpecResidueField e.1 = g := by
            have h := Equiv.symm_apply_apply (Scheme.SpecToEquivOfField ↥(N.residueField ηN) N) g
            rw [Scheme.SpecToEquivOfField_symm_apply] at h
            exact h
          rw [← hg0, Spec.map_comp]
          simp only [Category.assoc]
          congr 1
          simp
        rw [hg_eq] at hg_f
        have key : Spec.map (mN.residueFieldMap ηN ≫ σ) ≫
            (Limits.pullback sY k).fromSpecResidueField (mN ηN) =
            Spec.map (mN.residueFieldMap ηN) ≫
              (Limits.pullback sY k).fromSpecResidueField (mN ηN) := by
          calc Spec.map (mN.residueFieldMap ηN ≫ σ) ≫
                (Limits.pullback sY k).fromSpecResidueField (mN ηN)
              = Spec.map σ ≫ (Spec.map (mN.residueFieldMap ηN) ≫
                  (Limits.pullback sY k).fromSpecResidueField (mN ηN)) := by
                simp only [Spec.map_comp, Category.assoc]
            _ = Spec.map σ ≫ (N.fromSpecResidueField ηN ≫ mN) := by
                rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
            _ = (Spec.map σ ≫ N.fromSpecResidueField ηN) ≫ mN := by rw [Category.assoc]
            _ = N.fromSpecResidueField ηN ≫ mN := hg_f
            _ = Spec.map (mN.residueFieldMap ηN) ≫
                  (Limits.pullback sY k).fromSpecResidueField (mN ηN) := by
                rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
        have hσ : mN.residueFieldMap ηN ≫ σ = mN.residueFieldMap ηN :=
          Spec.map_inj.mp ((cancel_mono _).mp key)
        have hσ' : σ.hom.comp (mN.residueFieldMap ηN).hom = (mN.residueFieldMap ηN).hom :=
          congrArg CommRingCat.Hom.hom hσ
        let τ : ↥(N.residueField ηN) →ₐ[↥((Limits.pullback sY k).residueField (mN ηN))]
            ↥(N.residueField ηN) :=
          { toRingHom := σ.hom
            commutes' := fun a => by
              have ha := RingHom.congr_fun hσ' a
              simpa [RingHom.algebraMap_toAlgebra] using ha }
        exact ⟨τ, by simp [τ, hg_eq]⟩
    have hfix : ∀ σ : N ≅ N, σ.hom ηN = ηN := fun σ => by
      have hgen : IsGenericPoint (σ.hom ηN) Set.univ := by
        have h1 := IsGenericPoint.image (genericPoint_spec N) σ.hom.continuous
        have hrange : Set.range (σ.hom : N → N) = Set.univ := by
          have hcoe : (σ.hom : N → N) = Scheme.homeoOfIso σ := (Scheme.coe_homeoOfIso σ).symm
          rw [hcoe]
          exact (Scheme.homeoOfIso σ).surjective.range_eq
        rwa [Set.image_univ, hrange, closure_univ] at h1
      exact IsGenericPoint.eq hgen (genericPoint_spec N)
    let Φ : {σ : N ≅ N //
        σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
        (∀ x ∈ T_E, σ.hom x ∈ T_E) ∧
        σ.hom ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map} →
        {g : Spec (N.residueField ηN) ⟶ N |
          g (IsLocalRing.closedPoint ↥(N.residueField ηN)) = ηN ∧
          g ≫ mN = N.fromSpecResidueField ηN ≫ mN} :=
      fun σ => ⟨N.fromSpecResidueField ηN ≫ σ.1.hom,
        ⟨by
          change σ.1.hom (N.fromSpecResidueField ηN (IsLocalRing.closedPoint _)) = ηN
          have hpt : N.fromSpecResidueField ηN (IsLocalRing.closedPoint _) = ηN :=
            Scheme.fromSpecResidueField_apply (X := N) ηN _
          exact (congrArg (fun z => (σ.1.hom : N → N) z) hpt).trans (hfix σ.1),
         by rw [Category.assoc]; exact congrArg (N.fromSpecResidueField ηN ≫ ·) σ.2.2.2⟩⟩
    have : Finite {g : Spec (N.residueField ηN) ⟶ N |
        g (IsLocalRing.closedPoint ↥(N.residueField ηN)) = ηN ∧
        g ≫ mN = N.fromSpecResidueField ηN ≫ mN} := hfin_arrows.to_subtype
    refine Finite.of_injective Φ ?_
    intro σ₁ σ₂ h
    apply Subtype.ext
    apply Iso.ext
    have h' : N.fromSpecResidueField ηN ≫ σ₁.1.hom = N.fromSpecResidueField ηN ≫ σ₂.1.hom :=
      congrArg Subtype.val h
    have hdense : Dense ({ηN} : Set N) := by
      rw [dense_iff_closure_eq]
      exact genericPoint_spec N
    exact ext_of_fromSpecResidueField_eq σ₁.1.hom σ₂.1.hom (ν ≫ C.toBase) {ηN} hdense
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact h')
      (σ₁.2.1.trans σ₂.2.1.symm)

/-- On a genus-zero stable map over an algebraically closed field `K`, at any marking `i`, there is
a uniform positive integer `M` such that every pointed-curve automorphism fixing the target map on
the marked component has `M`-th power equal to the identity on the normalization of that component,
on `Spec 𝒪_{C, p}`, and on every local-ring morphism into `C` sending the closed point to the
marking `p`. -/
theorem stableMap_markedComponent_fromSpecStalk_fixed_pow
    {S Y : Scheme.{u}} (sY : Y ⟶ S) {K : Type u} [Field K] [IsAlgClosed K]
    (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY k n)
    (hstab : PrestableMap.IsStableMap ξ.of.obj) (i : Fin n)
    {E : Set ξ.of.obj.curve.total} (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total)
    (hpE : ξ.of.obj.curve.marking i (IsLocalRing.closedPoint K) ∈ E) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    let p := C.marking i (IsLocalRing.closedPoint K)
    ∃ M : ℕ, M ≠ 0 ∧
      ∀ φ : Aut C.total,
        φ.asIso.hom ≫ C.toBase = C.toBase →
        (∀ j : Fin n, C.marking j ≫ φ.asIso.hom = C.marking j) →
        ν ≫ φ.asIso.hom ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map →
        ν ≫ (φ ^ M).asIso.hom = ν ∧
        C.total.fromSpecStalk p ≫ (φ ^ M).asIso.hom = C.total.fromSpecStalk p ∧
        ∀ (R : CommRingCat.{u}) [IsLocalRing R] (v : Spec R ⟶ C.total),
          v (IsLocalRing.closedPoint R) = p →
          v ≫ (φ ^ M).asIso.hom = v := by
  classical
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  let p := C.marking i (IsLocalRing.closedPoint K)
  let T_E : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
    ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}
  have : AlgebraicGeometry.IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K C.toBase hE.1.genericPoint
  have hTfin : T_E.Finite := by
    let : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
    have : AlgebraicGeometry.IsProper (C.total ↘ Spec (.of K)) :=
      inferInstanceAs (AlgebraicGeometry.IsProper C.toBase)
    have hnodal : AtWorstNodalOfRelativeDimensionOne (C.total ↘ Spec (.of K)) :=
      PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := C.toBase)
    have hfin : (((C.total ↘ Spec (.of K)).smoothLocus : Set C.total)ᶜ ∪
        ⋃ j, Set.range (C.marking j)).Finite :=
      (C.total.finite_compl_smoothLocus hnodal).union
        (Set.finite_iUnion fun j => Set.finite_range _)
    refine (ν.finite_preimage hfin).subset fun x hx => ?_
    rcases hx with h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion_of_mem j hj)
  -- Subgroup of `Aut f.normalization` over `Spec K` preserving `T_E` and `ν ≫ ξ.of.obj.map`.
  let G : Subgroup (Aut f.normalization) :=
    { carrier := {σ | σ.asIso.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
        (∀ x ∈ T_E, σ.asIso.hom x ∈ T_E) ∧
        σ.asIso.hom ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map}
      one_mem' := ⟨by simp, fun _ hx => hx, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
        refine ⟨?_, ?_, ?_⟩
        · change (b.asIso.hom ≫ a.asIso.hom) ≫ (ν ≫ C.toBase) = ν ≫ C.toBase
          rw [Category.assoc, ha1, hb1]
        · intro x hx
          change a.asIso.hom (b.asIso.hom x) ∈ T_E
          exact ha2 _ (hb2 x hx)
        · change (b.asIso.hom ≫ a.asIso.hom) ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map
          rw [Category.assoc, ha3, hb3]
      inv_mem' := by
        rintro a ⟨ha1, ha2, ha3⟩
        refine ⟨?_, ?_, ?_⟩
        · change a.asIso.inv ≫ (ν ≫ C.toBase) = ν ≫ C.toBase
          calc a.asIso.inv ≫ (ν ≫ C.toBase)
              = a.asIso.inv ≫ (a.asIso.hom ≫ (ν ≫ C.toBase)) := by rw [ha1]
            _ = ν ≫ C.toBase := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        · intro x hx
          have hsurj : Set.SurjOn (a.asIso.hom : f.normalization → f.normalization) T_E T_E := by
            have h1 := Finset.surjOn_of_injOn_of_card_le
              (s := hTfin.toFinset) (t := hTfin.toFinset)
              (a.asIso.hom : f.normalization → f.normalization)
              (fun y hy => by
                simpa [Set.Finite.mem_toFinset] using ha2 y (by simpa [Set.Finite.mem_toFinset] using hy))
              (fun _ _ _ _ h => (Scheme.homeoOfIso a.asIso).injective h)
              (le_refl _)
            simpa [Set.Finite.coe_toFinset] using h1
          obtain ⟨y, hy, hyx⟩ := hsurj hx
          change a.asIso.inv x ∈ T_E
          rw [← hyx]
          have hcancel : a.asIso.inv (a.asIso.hom y) = y := by
            change (a.asIso.hom ≫ a.asIso.inv) y = y
            rw [Iso.hom_inv_id]; rfl
          rwa [hcancel]
        · change a.asIso.inv ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map
          calc a.asIso.inv ≫ ν ≫ ξ.of.obj.map
              = a.asIso.inv ≫ (a.asIso.hom ≫ ν ≫ ξ.of.obj.map) := by rw [ha3]
            _ = ν ≫ ξ.of.obj.map := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
  have hGfin : Finite G := by
    have := stableMap_markedComponent_aut_finite sY k n ξ hstab hE
    refine Finite.of_injective (fun g : G => (⟨g.1.asIso, g.2⟩ :
      {σ : f.normalization ≅ f.normalization //
        σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
        (∀ x ∈ T_E, σ.hom x ∈ T_E) ∧
        σ.hom ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map})) ?_
    intro g₁ g₂ h
    apply Subtype.ext
    apply Aut.ext
    apply Iso.ext
    exact congrArg (fun x => x.1.hom) h
  let : Fintype G := Fintype.ofFinite G
  let M : ℕ := Fintype.card G
  have hM : M ≠ 0 := Fintype.card_ne_zero
  -- Lift `p` to `xp : f.normalization` with `IsIso (ν.stalkMap xp)`.
  have hν_η : ν (genericPoint f.normalization) = hE.1.genericPoint :=
    fromNormalization_genericPoint C.toBase E hE
  have hE_sub : E ⊆ Set.range ν := by
    have hcl : closure {hE.1.genericPoint} ⊆ Set.range ν :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨genericPoint f.normalization, hν_η⟩)
        ν.isClosedMap.isClosed_range
    have hEcl : closure {hE.1.genericPoint} = E :=
      hE.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
    intro z hz
    rw [← hEcl] at hz
    exact hcl hz
  obtain ⟨xp, hxp⟩ := hE_sub hpE
  have hp_sm : p ∈ C.toBase.smoothLocus := C.range_marking_subset_smoothLocus i ⟨_, rfl⟩
  have hxp_sm : xp ∈ ν ⁻¹ᵁ C.toBase.smoothLocus := by
    change ν xp ∈ C.toBase.smoothLocus
    rwa [hxp]
  have hopen_sm : IsOpenImmersion (AlgebraicGeometry.morphismRestrict ν C.toBase.smoothLocus) :=
    HodgeAtoms.componentNormalization_isOpenImmersion_smoothLocus K C.total C.toBase E hE
  have hiso_stalk : IsIso (ν.stalkMap xp) := by
    have hopen_lhs : IsOpenImmersion ((ν ⁻¹ᵁ C.toBase.smoothLocus).ι ≫ ν) := by
      rw [← AlgebraicGeometry.morphismRestrict_ι]
      infer_instance
    let xp' : (ν ⁻¹ᵁ C.toBase.smoothLocus).toScheme := ⟨xp, hxp_sm⟩
    have hstalk_lhs : IsIso (((ν ⁻¹ᵁ C.toBase.smoothLocus).ι ≫ ν).stalkMap xp') :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp hopen_lhs).2 xp'
    have hstalk_ι : IsIso ((ν ⁻¹ᵁ C.toBase.smoothLocus).ι.stalkMap xp') :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 xp'
    rw [Scheme.Hom.stalkMap_comp] at hstalk_lhs
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hstalk_ι hstalk_lhs
  have hfromStalk_xp : C.total.fromSpecStalk (ν xp) =
      Spec.map (inv (ν.stalkMap xp)) ≫ f.normalization.fromSpecStalk xp ≫ ν := by
    have h := Scheme.SpecMap_stalkMap_fromSpecStalk ν (x := xp)
    rw [← h, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  refine ⟨M, hM, ?_⟩
  intro φ hbase hmark hmap
  have hfixp : φ.asIso.hom p = p := by
    change (C.marking i ≫ φ.asIso.hom) (IsLocalRing.closedPoint K) = p
    rw [hmark i]
  have : IsDomain (C.total.presheaf.stalk p) := by
    have hreg : IsRegularLocalRing (C.total.presheaf.stalk p) :=
      Scheme.isRegularAt_iff.mp (Scheme.isRegularAt_of_mem_smoothLocus C.toBase hp_sm)
    exact TauCeti.IsRegularLocalRing.isDomain
  have hE_img : φ.asIso.hom '' E ∈ irreducibleComponents C.total := by
    let e := Scheme.homeoOfIso φ.asIso
    have hcoe : (e : C.total → C.total) = φ.asIso.hom := Scheme.coe_homeoOfIso φ.asIso
    rw [← hcoe]
    refine ⟨hE.1.image e e.continuous.continuousOn, fun W hW hsub => ?_⟩
    have hWpre : e.symm '' W ⊆ E := by
      have h1 : E ⊆ e.symm '' W := fun x hx => ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      exact hE.2 (hW.image e.symm e.symm.continuous.continuousOn) h1
    intro y hy
    have hy' : e.symm y ∈ E := hWpre ⟨y, hy, rfl⟩
    exact ⟨e.symm y, hy', e.apply_symm_apply y⟩
  have hE_eq : φ.asIso.hom '' E = E := by
    have hp_img : p ∈ φ.asIso.hom '' E := ⟨p, hpE, hfixp⟩
    have heq := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk
      p (Z₁ := ⟨φ.asIso.hom '' E, hE_img⟩) (Z₂ := ⟨E, hE⟩) hp_img hpE
    exact congrArg Subtype.val heq
  have hfixη : φ.asIso.hom hE.1.genericPoint = hE.1.genericPoint := by
    have hgenE : IsGenericPoint hE.1.genericPoint E :=
      hE.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
    have hgen_img : IsGenericPoint (φ.asIso.hom hE.1.genericPoint) E := by
      have h1 := IsGenericPoint.image hgenE φ.asIso.hom.continuous
      rwa [hE_eq, (isClosed_of_mem_irreducibleComponents E hE).closure_eq] at h1
    exact IsGenericPoint.eq hgen_img hgenE
  obtain ⟨L, hL⟩ := exists_normalizationIso_fromSpecResidueField_of_hom_apply_eq
    hE.1.genericPoint φ.asIso hfixη
  let L_aut : Aut f.normalization := Aut.of L
  have hL_mem : L_aut ∈ G := by
    refine ⟨?_, ?_, ?_⟩
    · change L.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase
      rw [← Category.assoc, hL, Category.assoc, hbase]
    · intro x hx
      have hνL : ν (L.hom x) = φ.asIso.hom (ν x) := by
        change (L.hom ≫ ν) x = (ν ≫ φ.asIso.hom) x
        rw [hL]
      rcases hx with hsm | ⟨j, a, ha⟩
      · left
        change ν (L.hom x) ∉ C.toBase.smoothLocus
        rw [hνL]
        intro hmem
        apply hsm
        have hpre : φ.asIso.hom ⁻¹' (C.toBase.smoothLocus : Set C.total) =
            (C.toBase.smoothLocus : Set C.total) := by
          have hsm_eq : ∀ {g₁ g₂ : C.total ⟶ Spec (.of K)}
              [LocallyOfFinitePresentation g₁] [LocallyOfFinitePresentation g₂],
              g₁ = g₂ → g₁.smoothLocus = g₂.smoothLocus := by
            rintro g _ _ _ rfl; rfl
          have h := (Scheme.Hom.preimage_smoothLocus_eq φ.asIso.hom C.toBase).trans (hsm_eq hbase)
          exact congrArg SetLike.coe h
        have hx' : ν x ∈ φ.asIso.hom ⁻¹' (C.toBase.smoothLocus : Set C.total) := hmem
        rwa [hpre] at hx'
      · right
        refine ⟨j, a, ?_⟩
        change C.marking j a = ν (L.hom x)
        rw [hνL, ← ha]
        change C.marking j a = (C.marking j ≫ φ.asIso.hom) a
        rw [hmark j]
    · change L.hom ≫ ν ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map
      rw [← Category.assoc, hL, Category.assoc, hmap]
  have hpow_comm : ∀ m : ℕ, (L_aut ^ m).asIso.hom ≫ ν = ν ≫ (φ ^ m).asIso.hom := by
    intro m
    induction m with
    | zero =>
      change 𝟙 _ ≫ ν = ν ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    | succ m ih =>
      rw [pow_succ, pow_succ]
      change (L.hom ≫ (L_aut ^ m).asIso.hom) ≫ ν = ν ≫ (φ.asIso.hom ≫ (φ ^ m).asIso.hom)
      rw [Category.assoc, ih, ← Category.assoc, hL, Category.assoc]
  have hL_pow : L_aut ^ M = 1 := by
    have hGpow : (⟨L_aut, hL_mem⟩ : G) ^ M = 1 := pow_card_eq_one
    exact congrArg Subtype.val hGpow
  have hν_fix : ν ≫ (φ ^ M).asIso.hom = ν := by
    have h := (hpow_comm M).symm
    rw [hL_pow] at h
    simpa using h
  have hstalk_fix_xp : C.total.fromSpecStalk (ν xp) ≫ (φ ^ M).asIso.hom =
      C.total.fromSpecStalk (ν xp) := by
    rw [hfromStalk_xp, Category.assoc, Category.assoc, hν_fix]
  have hstalk_fix : C.total.fromSpecStalk p ≫ (φ ^ M).asIso.hom = C.total.fromSpecStalk p := by
    rwa [hxp] at hstalk_fix_xp
  refine ⟨hν_fix, hstalk_fix, ?_⟩
  intro R _ v hv
  have hstalk_v : C.total.fromSpecStalk (v (IsLocalRing.closedPoint R)) ≫ (φ ^ M).asIso.hom =
      C.total.fromSpecStalk (v (IsLocalRing.closedPoint R)) := by
    rw [hv]; exact hstalk_fix
  rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk v, Category.assoc, hstalk_v]

end

end HodgeAtoms.Stack
