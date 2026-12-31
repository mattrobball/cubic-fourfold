module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_picard_restriction_from_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.product_line_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.deformation_exceptional_geometry_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import Hironaka.Scheme.BlowUp.Composite
import Hironaka.Scheme.Smooth.AdaptedCoordinates
import Hironaka.Scheme.Snc.TotalTransformOffCentre
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.Algebra.Regular.SMul
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_free_smooth
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_lci_chart_exists.conormal_free_over_regular_sequence_open
import StacksFrontier.AlgebraicGeometry.IdealPowerHomColimit.Extension
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentOverEquiv
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IntegralSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism
import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.LocallyStrictlyPerfectGradedDual
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocusChangeOfBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.LocallyFreeSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_exceptional_generic_fiber_integral

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- On the blowup, a line bundle that agrees on the complement of the exceptional
divisor with the pullback of a line bundle from `X × ℙ¹_K` differs from that
pullback by a power of the dual of the exceptional ideal sheaf. -/
@[blueprint "degeneration_blowup_picard_exceptional"]
theorem degenerationBlowupPicardExceptional
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 1 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (L : InvertibleSheaf (C[X,I].blowUp))
    (N : InvertibleSheaf (X ⊗ Pline[S[K]]).left)
    (hN : LineBundleClass.mk
          ((InvertibleSheaf.pullback (Scheme.Opens.ι C[X,I].exceptionalDivisor.support.compl)).obj L) =
        LineBundleClass.mk
          ((InvertibleSheaf.pullback (Scheme.Opens.ι C[X,I].exceptionalDivisor.support.compl)).obj
            ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj N))) :
    ∃ b : ℤ, LineBundleClass.mk L =
        LineBundleClass.mk ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj N) *
          LineBundleClass.mk (X := C[X,I].blowUp)
            g.deformationCartier.toInvertibleSheaf.dual ^ b := by
  -- Geometry of the blowup `W` and its exceptional divisor.
  have hY := productLineGeometry X
  haveI : AlgebraicGeometry.IsIntegral (X ⊗ Pline[S[K]]).left := hY.1
  haveI : AlgebraicGeometry.IsNoetherian (X ⊗ Pline[S[K]]).left := hY.2.2
  haveI : Smooth (X ⊗ Pline[S[K]]).hom := hY.2.1
  have hNoeW : AlgebraicGeometry.IsNoetherian C[X,I].blowUp :=
    Scheme.IdealSheafData.blowUp.isNoetherian C[X,I]
  have hIntW : AlgebraicGeometry.IsIntegral C[X,I].blowUp := by
    rcases HodgeAtoms.hironakaIntegralSchemeBlowUpEmptyOrIntegral
        (X ⊗ Pline[S[K]]).left C[X,I] with hEmpty | hInt
    · exfalso
      exact hEmpty.false
        (C[X,I].exceptionalDivisor.subschemeι (g.zeroSection (genericPoint I.subscheme)))
    · exact hInt
  have hUFM : ∀ w : C[X,I].blowUp, UniqueFactorizationMonoid (C[X,I].blowUp.presheaf.stalk w) := by
    haveI : AlgebraicGeometry.IsNoetherian C[X,I].blowUp := hNoeW
    intro w
    have hreg : IsRegularLocalRing (C[X,I].blowUp.presheaf.stalk w) := by
      by_cases hw : w ∈ C[X,I].exceptionalDivisor.support
      · obtain ⟨a, ha, haeq⟩ := g.deformationCartier.exists_stalkIdeal_eq_span_singleton w
        haveI : Smooth (C[X,I].exceptionalDivisor.subschemeι ≫
            (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom)) := by
          rw [← CategoryTheory.Category.assoc]
          exact deformationExceptionalGeometrySmooth X I model g
        have hquot := AlgebraicGeometry.isRegularLocalRing_quotient_stalkIdeal
          (C[X,I].exceptionalDivisor) (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) hw
        rw [haeq] at hquot
        have hne : Ideal.span {a} ≠ ⊤ := by
          rw [← haeq]
          exact (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top
            C[X,I].exceptionalDivisor w).mp hw
        have hamem : a ∈ IsLocalRing.maximalIdeal (C[X,I].blowUp.presheaf.stalk w) :=
          IsLocalRing.le_maximalIdeal hne (Ideal.subset_span (Set.mem_singleton a))
        exact (IsRegularLocalRing.of_quotient_span_singleton hamem
          ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).mp ha) hquot).1
      · have hw' : w ∉ (C[X,I].comap C[X,I].blowUpπ).support := hw
        haveI : IsRegularLocalRing
            ((X ⊗ Pline[S[K]]).left.presheaf.stalk (C[X,I].blowUpπ w)) :=
          Stacks.Root.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field
            (X ⊗ Pline[S[K]]).hom _
        exact IsRegularLocalRing.of_ringEquiv (AlgebraicGeometry.stalkMapπEquiv C[X,I] hw')
    haveI := hreg
    exact (HodgeAtoms.regularLocalRing_isUFD _).2
  have hIntE : AlgebraicGeometry.IsIntegral C[X,I].exceptionalDivisor.subscheme := by
    classical
    let Fmod : I.subscheme.Modules :=
      @CategoryTheory.Limits.biprod I.subscheme.Modules _ _
        ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules) (𝟙_ I.subscheme.Modules)
        (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)
    haveI : Fmod.IsQuasicoherent := g.sumQC
    have hloc : ∀ z : I.subscheme, ∃ U : I.subscheme.Opens, z ∈ U ∧
        Smooth (pullback.snd
          ((Fmod : I.subscheme.Modules).projectiveBundleπ) U.ι) := by
      intro z
      obtain ⟨A, hzA, rs, hrs_reg, hrs_ker⟩ := g.centerRegular.2 z
      set W : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ (A : X.left.Opens) with hWdef
      have hzW : z ∈ W := hzA
      obtain ⟨hCfree⟩ := HodgeAtoms.conormal_free_over_regular_sequence_open
        I.subschemeι A rs hrs_reg.toIsWeaklyRegular hrs_ker
      have eC : (Scheme.Modules.restrictFunctor W.ι).obj
            (Scheme.Hom.conormal I.subschemeι).obj ≅
          SheafOfModules.free (ULift.{0} (Fin rs.length)) :=
        (Stacks.Modules.overEquivObjOverIso W _).symm ≪≫
          (Scheme.Modules.overEquiv W).functor.mapIso hCfree.symm ≪≫
          (Scheme.Modules.overEquivFunctorObjFreeIso W _)
      have eU : (Scheme.Modules.restrictFunctor W.ι).obj (𝟙_ I.subscheme.Modules) ≅
          SheafOfModules.free PUnit.{1} :=
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app _) ≪≫
          (Scheme.Modules.pullbackObjUnitIso W.ι) ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm
      have eidx : (ULift.{0} (Fin rs.length) ⊕ PUnit.{1}) ≃
          ULift.{0} (Fin (rs.length + 1)) :=
        (Equiv.sumCongr Equiv.ulift (Equiv.ofUnique _ _)).trans
          (finSumFinEquiv.trans Equiv.ulift.symm)
      have eG : (Scheme.Modules.restrictFunctor W.ι).obj
            (Fmod) ≅
          SheafOfModules.free (ULift.{0} (Fin (rs.length + 1))) :=
        (@CategoryTheory.Functor.mapBiprod _ _ _ _ _ _ (Scheme.Modules.restrictFunctor W.ι)
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules) (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _) _
          (Stacks.AlgebraicGeometry.IdealPowerHomColimit.preservesBinaryBiproduct_restrictFunctor W _ _)) ≪≫
          (@CategoryTheory.Limits.biprod.mapIso _ _ _ _ _ _ _
            (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)
            (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _) eC eU) ≪≫
          (TauCeti.SheafOfModules.freeBiprodIso _ _) ≪≫
          (Stacks.SheafOfModules.freeIsoOfEquiv eidx)
      have hGsm : Smooth ((Scheme.Modules.restrictFunctor W.ι).obj
            (Fmod) : W.toScheme.Modules).projectiveBundleπ := by
        haveI := HodgeAtoms.projectiveBundle_free_smooth
          ((Scheme.Modules.restrictFunctor W.ι).obj
            (Fmod))
          (rs.length + 1) (Nat.succ_le_succ (Nat.zero_le _)) ⟨eG⟩
        exact AlgebraicGeometry.SmoothOfRelativeDimension.smooth (rs.length + 1 - 1) _
      have hs := HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback W.ι
        (Fmod) _
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app _).symm
      have hpull : Smooth (pullback.snd
          ((Fmod : I.subscheme.Modules).projectiveBundleπ) W.ι) := by
        have hcomp : Smooth (hs.isoPullback.hom ≫ pullback.snd
            ((Fmod : I.subscheme.Modules).projectiveBundleπ) W.ι) := by
          rw [hs.isoPullback_hom_snd]
          exact hGsm
        exact (Stacks.AlgebraicGeometry.Stack.smooth_iso_comp_iff hs.isoPullback.hom _).mp hcomp
      exact ⟨W, hzW, hpull⟩
    have hFsm : Smooth ((Fmod : I.subscheme.Modules).projectiveBundleπ) := by
      choose U hzU hU using hloc
      have hcover : TopologicalSpace.IsOpenCover U :=
        TopologicalSpace.IsOpenCover.mk (by
          apply le_antisymm le_top
          intro x _
          rw [TopologicalSpace.Opens.mem_iSup]
          exact ⟨x, hzU x⟩)
      let 𝒰 := Scheme.openCoverOfIsOpenCover I.subscheme U hcover
      haveI : IsZariskiLocalAtTarget (@AlgebraicGeometry.Smooth) := Stacks.isZariskiLocalAtTarget_smooth
      apply (IsZariskiLocalAtTarget.iff_of_openCover 𝒰).mpr
      intro i
      exact hU i
    set pZ : C[X,I].exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (masterExceptionalProj (X ⊗ Pline[S[K]]) C[X,I]).left ≫ g.centerIso.hom with hpZ
    have hEZ : Smooth pZ := by
      rw [hpZ, ← g.deformationExceptional_over]
      exact (Stacks.AlgebraicGeometry.Stack.smooth_iso_comp_iff g.deformationExceptional.hom _).mpr hFsm
    haveI : Smooth pZ := hEZ
    have hopen : IsOpenMap (pZ : C[X,I].exceptionalDivisor.subscheme ⟶ I.subscheme) :=
      Scheme.Hom.isOpenMap pZ
    have hgen : IsGenericPoint (genericPoint I.subscheme) Set.univ :=
      IsIrreducible.isGenericPoint_genericPoint (IrreducibleSpace.isIrreducible_univ _) isClosed_univ
    have hfib : AlgebraicGeometry.IsIntegral (pZ.fiber (genericPoint I.subscheme)) := by
      have hpZeq : pZ = g.deformationExceptional.hom ≫ Fmod.projectiveBundleπ := by
        rw [hpZ]
        exact g.deformationExceptional_over.symm
      set fη := I.subscheme.fromSpecResidueField (genericPoint I.subscheme) with hfη
      have e1 : pullback pZ fη ≅ pullback Fmod.projectiveBundleπ fη := by
        rw [hpZeq]
        refine ⟨pullback.lift (pullback.fst _ _ ≫ g.deformationExceptional.hom)
          (pullback.snd _ _) ?_, pullback.lift (pullback.fst _ _ ≫ g.deformationExceptional.inv)
          (pullback.snd _ _) ?_, ?_, ?_⟩
        · simp only [CategoryTheory.Category.assoc]
          exact pullback.condition
        · simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc]
          exact pullback.condition
        · apply pullback.hom_ext <;> simp
        · apply pullback.hom_ext <;> simp
      obtain ⟨hG, e2, _⟩ := HodgeAtoms.projective_bundle_base_change fη Fmod
        ((Scheme.Modules.pullback fη).obj Fmod) (Iso.refl _)
      letI := hG
      haveI : IsIso (colimit.ι (projectiveBundleGluingData
          ((Scheme.Modules.pullback fη).obj Fmod)).functor ⟨⊤, isAffineOpen_top _⟩) :=
        HodgeAtoms.projectiveBundle_topChart_isIso _ _
      have htop : AlgebraicGeometry.IsIntegral (affineProjectiveBundle
          Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
          Γ((Scheme.Modules.pullback fη).obj Fmod, ⊤)) :=
        degenerationExceptionalGenericFiberIntegral X I model g
      have htop2 : AlgebraicGeometry.IsIntegral (((projectiveBundleGluingData
          ((Scheme.Modules.pullback fη).obj Fmod)).functor).obj ⟨⊤, isAffineOpen_top _⟩) := htop
      haveI := htop2
      obtain ⟨eTop⟩ : Nonempty (((projectiveBundleGluingData
            ((Scheme.Modules.pullback fη).obj Fmod)).functor).obj ⟨⊤, isAffineOpen_top _⟩ ≅
          pullback pZ fη) :=
        ⟨asIso (colimit.ι (projectiveBundleGluingData
          ((Scheme.Modules.pullback fη).obj Fmod)).functor ⟨⊤, isAffineOpen_top _⟩) ≪≫
          e2 ≪≫ e1.symm⟩
      exact @AlgebraicGeometry.IsIntegral.of_isIso _ _ htop2 eTop.hom
        (CategoryTheory.Iso.isIso_hom eTop)
    haveI := hfib
    have hirr : IrreducibleSpace C[X,I].exceptionalDivisor.subscheme :=
      Stacks.AlgebraicGeometry.irreducibleSpace_of_isOpenMap_of_irreducibleSpace_fiber pZ hopen
        (genericPoint I.subscheme) hgen
    haveI : ConnectedSpace C[X,I].exceptionalDivisor.subscheme :=
      IrreducibleSpace.connectedSpace _
    haveI : Smooth (C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫
        (X ⊗ Pline[S[K]]).hom) := deformationExceptionalGeometrySmooth X I model g
    haveI : ∀ x : C[X,I].exceptionalDivisor.subscheme,
        IsRegularLocalRing (C[X,I].exceptionalDivisor.subscheme.presheaf.stalk x) :=
      fun x => Stacks.Root.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field
        (C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) x
    haveI : LocallyOfFiniteType (C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫
        (X ⊗ Pline[S[K]]).hom) := inferInstance
    haveI : IsLocallyNoetherian C[X,I].exceptionalDivisor.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian
        (C[X,I].exceptionalDivisor.subschemeι ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom)
    exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk
      C[X,I].exceptionalDivisor.subscheme
  haveI := hIntW
  haveI := hNoeW
  haveI := hUFM
  haveI := hIntE
  -- Tensor by the inverse pullback: `a` restricts to `1` on the complement of `E`.
  set B : LineBundleClass C[X,I].blowUp :=
    LineBundleClass.mk ((InvertibleSheaf.pullback C[X,I].blowUpπ).obj N) with hB
  set a : LineBundleClass C[X,I].blowUp := LineBundleClass.mk L * B⁻¹ with ha
  have htriv : LineBundleClass.pullback
        (Scheme.Opens.ι C[X,I].exceptionalDivisor.support.compl) a = 1 := by
    rw [ha, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, hB,
      LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, hN, mul_inv_cancel]
  obtain ⟨n, hn⟩ := (g.deformationCartier.pullback_compl_eq_one_iff a).mp htriv
  refine ⟨n, ?_⟩
  have hdual : LineBundleClass.mk g.deformationCartier.toInvertibleSheaf.dual =
      (LineBundleClass.mk g.deformationCartier.toInvertibleSheaf)⁻¹ :=
    (LineBundleClass.inv_mk _).symm
  rw [hdual, hn, ha, ← mul_assoc, mul_comm B (LineBundleClass.mk L), mul_assoc,
    mul_inv_cancel, mul_one]

end HodgeAtoms.BlowupCoefficientRings
