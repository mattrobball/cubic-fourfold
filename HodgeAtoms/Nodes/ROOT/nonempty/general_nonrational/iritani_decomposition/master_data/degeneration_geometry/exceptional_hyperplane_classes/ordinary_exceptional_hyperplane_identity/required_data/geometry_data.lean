module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalLine
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.conormal_sheaf.kernel_unit_form
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.CommRingCat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.conormal_sheaf_ideal_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import Hironaka.Scheme.BlowUp.Glue.Global
import TauCeti.Algebra.Regular.SMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- The exceptional Cartier, projective-bundle, conormal and ideal quotient data. -/
@[blueprint "ordinary_exceptional_geometry_data"]
theorem HodgeAtoms.ordinary_exceptional_geometry_data
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let Eideal := I.comap I.blowUpπ
    let πD : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (HodgeAtoms.masterExceptionalProj (Over.mk fX) I).left
    let C : Scheme.Modules _ := (Scheme.Hom.conormal I.subschemeι).obj
    let idealIncl : I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    ∃ hCart : Eideal.IsEffectiveCartier,
      let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hCart.toInvertibleSheaf
      (I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι =
        I.exceptionalDivisor.subschemeι ∧
      I.exceptionalDivisor = Eideal ∧
      ∃ hIqc : I.toModules.IsQuasicoherent,
        letI := hIqc
        ∃ hC : C.IsQuasicoherent,
          letI := hC
          ∃ eK : kernel ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
              (SheafOfModules.unit X.ringCatSheaf)) ≅ I.toModules,
            eK.hom ≫ idealIncl =
              kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
                (SheafOfModules.unit X.ringCatSheaf)) ∧
            let ψ : (Scheme.Modules.pullback I.subschemeι).obj I.toModules ≅ C :=
              ((Scheme.Modules.pullback I.subschemeι).mapIso eK).symm ≪≫
                (HodgeAtoms.conormalSheafKernelUnitIso I.subschemeι).symm
            ∃ e : I.exceptionalDivisor.subscheme ≅ C.projectiveBundle,
              e.hom ≫ C.projectiveBundleπ = πD ∧
              e.hom ≫
                @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules C hIqc hC
                  ψ.hom (IsIso.epi_of_iso ψ.hom) =
                I.exceptionalDivisor.subschemeι ≫ I.blowUpToProjectiveBundle ∧
              ∃ _hCflf : Scheme.Modules.isFiniteLocallyFree I.subscheme C,
                ∃ eBidual : C ≅ SheafOfModules.dual
                    (SheafOfModules.dual C),
                  eBidual.hom = TauCeti.doubleDualMap C ∧
                  (let N : Scheme.Modules _ := SheafOfModules.dual C
                   ∃ hN : Scheme.Modules.isFiniteLocallyFree I.subscheme N,
                     let E_N : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf I.subscheme :=
                       ⟨N, hN⟩
                     ∃ _hrank :
                       TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank
                         I.subscheme r E_N,
                       let O1 := HodgeAtoms.Stack.schemeTautologicalO1
                         (HodgeAtoms.Stack.dualQuasicoherent E_N)
                       let q := HodgeAtoms.Stack.schemeTautologicalLine
                         (HodgeAtoms.Stack.dualQuasicoherent E_N)
                       let DD : Scheme.Modules _ := SheafOfModules.dual N
                       ∃ hDD : DD.IsQuasicoherent,
                         letI := hDD
                         ∃ φ : C.projectiveBundle ≅ DD.projectiveBundle,
                           φ.hom ≫ DD.projectiveBundleπ = C.projectiveBundleπ ∧
                           (e.hom ≫ φ.hom) ≫ DD.projectiveBundleπ = πD ∧
                           (∀ U : I.subscheme.affineOpens,
                             let fU : Γ(DD, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(C, U.1) :=
                               (eBidual.inv.val.app (Opposite.op U.1)).hom
                             ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range fU) = ⊤,
                               colimit.ι (projectiveBundleGluingData C).functor U ≫ φ.hom =
                                 affineProjectiveBundle.map
                                   (RingHom.id Γ(I.subscheme, U)) fU hq ≫
                                   colimit.ι (projectiveBundleGluingData DD).functor U) ∧
                           ∃ qI : (Scheme.Modules.pullback I.blowUpπ).obj I.toModules ⟶
                               Eideal.sheaf,
                             qI ≫ Eideal.sheafι =
                               (Scheme.Modules.pullback I.blowUpπ).map idealIncl ≫
                                 (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom) := by
  classical
  have hCart : (I.comap I.blowUpπ).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
    intro x
    obtain ⟨U, hx, f, hf, hspan⟩ := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I x
    exact ⟨U, hx, f, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors f).mpr hf, hspan⟩
  have hfst : (I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι =
      I.exceptionalDivisor.subschemeι :=
    Scheme.IdealSheafData.comapIso_hom_fst I I.blowUpπ
  have hexc : I.exceptionalDivisor = I.comap I.blowUpπ := rfl
  have hπD : (HodgeAtoms.masterExceptionalProj (Over.mk fX) I).left =
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι :=
    HodgeAtoms.masterExceptionalProj_left (Over.mk fX) I
  have hIqc : I.toModules.IsQuasicoherent := by
    have hln : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian fX
    obtain ⟨σ, -⟩ := I.isFinitePresentation_toModules.exists_quasicoherentData
    exact σ.isQuasicoherent
  letI := hIqc
  obtain ⟨hC, _e₀, _he₀⟩ :=
    HodgeAtoms.exceptional_divisor_bundle I fX fZ hcompat r hr hcodim
  letI := hC
  obtain ⟨⟨eK, heK⟩⟩ := HodgeAtoms.conormal_adjunction_kernel_identification I
  let ψ : (Scheme.Modules.pullback I.subschemeι).obj I.toModules ≅
      (Scheme.Hom.conormal I.subschemeι).obj :=
    ((Scheme.Modules.pullback I.subschemeι).mapIso eK).symm ≪≫
      (HodgeAtoms.conormalSheafKernelUnitIso I.subschemeι).symm
  haveI : IsIso ψ.hom := ⟨ψ.inv, Iso.hom_inv_id ψ, Iso.inv_hom_id ψ⟩
  haveI : Epi ψ.hom := IsIso.epi_of_iso ψ.hom
  have hcmp := HodgeAtoms.smooth_center_normal_cone X I.subscheme I.subschemeι r fX fZ
    hcompat hr hcodim
  rw [Scheme.IdealSheafData.ker_subschemeι] at hcmp
  have hiso := HodgeAtoms.exceptional_bundle_comparison I hcmp
  let b : pullback I.blowUpπ I.subschemeι ≅
      pullback I.toModules.projectiveBundleπ I.subschemeι :=
    @asIso _ _ _ _ _ hiso
  have hs := HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback I.subschemeι I.toModules
    (Scheme.Hom.conormal I.subschemeι).obj ψ
  let e : I.exceptionalDivisor.subscheme ≅
      Scheme.Modules.projectiveBundle (Scheme.Hom.conormal I.subschemeι).obj :=
    (I.comapIso I.blowUpπ) ≪≫ b ≪≫ hs.isoPullback.symm
  have heπ : hs.isoPullback.symm.hom ≫
        Scheme.Modules.projectiveBundleπ (Scheme.Hom.conormal I.subschemeι).obj =
      pullback.snd I.toModules.projectiveBundleπ I.subschemeι := by
    have h := congrArg (fun f => hs.isoPullback.symm.hom ≫ f) hs.isoPullback_hom_snd.symm
    rw [h, ← Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
  have hb_snd : b.hom ≫ pullback.snd I.toModules.projectiveBundleπ I.subschemeι =
      pullback.snd I.blowUpπ I.subschemeι := by
    simp only [b, asIso_hom, pullback.lift_snd, Category.comp_id]
  have hehom : e.hom = ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ hs.isoPullback.symm.hom := rfl
  have heProj : e.hom ≫ Scheme.Modules.projectiveBundleπ (Scheme.Hom.conormal I.subschemeι).obj =
      (HodgeAtoms.masterExceptionalProj (Over.mk fX) I).left := by
    have stepA : (((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ hs.isoPullback.symm.hom) ≫
          Scheme.Modules.projectiveBundleπ (Scheme.Hom.conormal I.subschemeι).obj =
        ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ (hs.isoPullback.symm.hom ≫
          Scheme.Modules.projectiveBundleπ (Scheme.Hom.conormal I.subschemeι).obj) :=
      Category.assoc _ _ _
    have stepB : ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ (hs.isoPullback.symm.hom ≫
          Scheme.Modules.projectiveBundleπ (Scheme.Hom.conormal I.subschemeι).obj) =
        ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫
          pullback.snd I.toModules.projectiveBundleπ I.subschemeι :=
      congrArg (fun f => ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ f) heπ
    have stepC : ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫
          pullback.snd I.toModules.projectiveBundleπ I.subschemeι =
        (I.comapIso I.blowUpπ).hom ≫ (b.hom ≫
          pullback.snd I.toModules.projectiveBundleπ I.subschemeι) :=
      Category.assoc _ _ _
    have stepD : (I.comapIso I.blowUpπ).hom ≫ (b.hom ≫
          pullback.snd I.toModules.projectiveBundleπ I.subschemeι) =
        (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι :=
      congrArg (fun f => (I.comapIso I.blowUpπ).hom ≫ f) hb_snd
    rw [hπD, hehom]
    exact stepA.trans (stepB.trans (stepC.trans stepD))
  have hefst : hs.isoPullback.symm.hom ≫
        Scheme.Modules.projectiveBundleMap I.subschemeι I.toModules
          (Scheme.Hom.conormal I.subschemeι).obj ψ.hom =
      pullback.fst I.toModules.projectiveBundleπ I.subschemeι := by
    have h := congrArg (fun f => hs.isoPullback.symm.hom ≫ f) hs.isoPullback_hom_fst.symm
    rw [h, ← Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
  have hb_fst : b.hom ≫ pullback.fst I.toModules.projectiveBundleπ I.subschemeι =
      pullback.fst I.blowUpπ I.subschemeι ≫ I.blowUpToProjectiveBundle := by
    simp only [b, asIso_hom, pullback.lift_fst]
  have heMap : e.hom ≫
        @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules
          (Scheme.Hom.conormal I.subschemeι).obj hIqc hC ψ.hom (IsIso.epi_of_iso ψ.hom) =
      I.exceptionalDivisor.subschemeι ≫ I.blowUpToProjectiveBundle := by
    have stepA : e.hom ≫
          @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules
            (Scheme.Hom.conormal I.subschemeι).obj hIqc hC ψ.hom (IsIso.epi_of_iso ψ.hom) =
        (((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ hs.isoPullback.symm.hom) ≫
          @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules
            (Scheme.Hom.conormal I.subschemeι).obj hIqc hC ψ.hom
            (IsIso.epi_of_iso ψ.hom) :=
      congrArg (fun f => f ≫ @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι
        I.toModules (Scheme.Hom.conormal I.subschemeι).obj hIqc hC ψ.hom
        (IsIso.epi_of_iso ψ.hom)) hehom
    have stepB : (((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ hs.isoPullback.symm.hom) ≫
          @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules
            (Scheme.Hom.conormal I.subschemeι).obj hIqc hC ψ.hom
            (IsIso.epi_of_iso ψ.hom) =
        ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ (hs.isoPullback.symm.hom ≫
          @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules
            (Scheme.Hom.conormal I.subschemeι).obj hIqc hC ψ.hom
            (IsIso.epi_of_iso ψ.hom)) :=
      Category.assoc _ _ _
    have stepC : ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ (hs.isoPullback.symm.hom ≫
          @Scheme.Modules.projectiveBundleMap _ _ I.subschemeι I.toModules
            (Scheme.Hom.conormal I.subschemeι).obj hIqc hC ψ.hom
            (IsIso.epi_of_iso ψ.hom)) =
        ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫
          pullback.fst I.toModules.projectiveBundleπ I.subschemeι :=
      congrArg (fun f => ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫ f) hefst
    have stepD : ((I.comapIso I.blowUpπ).hom ≫ b.hom) ≫
          pullback.fst I.toModules.projectiveBundleπ I.subschemeι =
        (I.comapIso I.blowUpπ).hom ≫ (b.hom ≫
          pullback.fst I.toModules.projectiveBundleπ I.subschemeι) :=
      Category.assoc _ _ _
    have stepE : (I.comapIso I.blowUpπ).hom ≫ (b.hom ≫
          pullback.fst I.toModules.projectiveBundleπ I.subschemeι) =
        (I.comapIso I.blowUpπ).hom ≫ (pullback.fst I.blowUpπ I.subschemeι ≫
          I.blowUpToProjectiveBundle) :=
      congrArg (fun f => (I.comapIso I.blowUpπ).hom ≫ f) hb_fst
    have stepF : (I.comapIso I.blowUpπ).hom ≫ (pullback.fst I.blowUpπ I.subschemeι ≫
          I.blowUpToProjectiveBundle) =
        ((I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι) ≫
          I.blowUpToProjectiveBundle :=
      (Category.assoc _ _ _).symm
    have stepG : ((I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι) ≫
          I.blowUpToProjectiveBundle =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpToProjectiveBundle :=
      congrArg (fun f => f ≫ I.blowUpToProjectiveBundle) hfst
    exact stepA.trans (stepB.trans (stepC.trans
      (stepD.trans (stepE.trans (stepF.trans stepG)))))
  obtain ⟨hCflf, eBidual, heBidual⟩ :=
    HodgeAtoms.finite_locally_free_conormal_bidualevaluation_iso X I.subscheme
      I.subschemeι r fX fZ hcompat hr hcodim
  have hreg : I.subschemeι.IsRegularImmersion r := by
    haveI : IsProper fX := inferInstance
    haveI : IsProper fZ := by
      rw [← hcompat]
      infer_instance
    haveI : QuasiCompact fX := inferInstance
    haveI : QuasiCompact fZ := inferInstance
    rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
      Scheme.IdealSheafData.isLocallyRegular_iff]
    intro x hx
    have hxrange : x ∈ Set.range I.subschemeι := by
      rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
        I.subschemeι.isClosedEmbedding.isClosed_range.closure_eq] at hx
      exact hx
    obtain ⟨z, rfl⟩ := hxrange
    obtain ⟨U, hU, hz, s, hrs, hspan⟩ :=
      smooth_closed_pair_regular_immersion X I.subscheme I.subschemeι r fX fZ hcompat hcodim z
    refine ⟨⟨U, hU⟩, hz, List.ofFn s, List.length_ofFn, hrs, ?_⟩
    refine hspan.symm.trans ?_
    dsimp [Ideal.ofList]
    congr 1
    ext a
    simp [List.mem_ofFn]
  have hobj : SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj =
      hreg.conormal.dual.obj.obj := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
      hreg.conormal_obj_obj]
    rfl
  have hN : Scheme.Modules.isFiniteLocallyFree I.subscheme
      (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj) := by
    rw [hobj]
    exact hreg.conormal.dual.obj.property
  let EN : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf I.subscheme :=
    ⟨SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj, hN⟩
  have hrank : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank
      I.subscheme r EN := by
    have hFL : EN = hreg.conormal.dual.obj := by
      ext1
      exact hobj
    rw [hFL]
    exact hreg.conormal.dual.property
  have hDD : (SheafOfModules.dual
      (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)).IsQuasicoherent :=
    (HodgeAtoms.Stack.dualQuasicoherent EN).property
  letI := hDD
  let eDD : (Scheme.Modules.pullback (𝟙 I.subscheme)).obj
        (SheafOfModules.dual
          (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)) ≅
      (Scheme.Hom.conormal I.subschemeι).obj :=
    (Scheme.Modules.pullbackId I.subscheme).app _ ≪≫ eBidual.symm
  haveI : IsIso eDD.hom := ⟨eDD.inv, Iso.hom_inv_id eDD, Iso.inv_hom_id eDD⟩
  haveI : Epi eDD.hom := IsIso.epi_of_iso eDD.hom
  have hsφ := HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback (𝟙 I.subscheme)
    (SheafOfModules.dual (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj))
    (Scheme.Hom.conormal I.subschemeι).obj eDD
  haveI : IsIso (Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme)
      (SheafOfModules.dual (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj))
      (Scheme.Hom.conormal I.subschemeι).obj eDD.hom) :=
    hsφ.isIso_fst_of_isIso
  let φ : Scheme.Modules.projectiveBundle (Scheme.Hom.conormal I.subschemeι).obj ≅
      Scheme.Modules.projectiveBundle (SheafOfModules.dual
        (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)) :=
    asIso (Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) _ _ eDD.hom)
  have hφπ : φ.hom ≫
        Scheme.Modules.projectiveBundleπ (SheafOfModules.dual
          (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)) =
      Scheme.Modules.projectiveBundleπ (Scheme.Hom.conormal I.subschemeι).obj := by
    simpa only [φ, asIso_hom, Category.comp_id] using hsφ.w
  have heφπ : (e.hom ≫ φ.hom) ≫
        Scheme.Modules.projectiveBundleπ (SheafOfModules.dual
          (SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)) =
      (HodgeAtoms.masterExceptionalProj (Over.mk fX) I).left := by
    rw [Category.assoc, hφπ]
    exact heProj
  let C : Scheme.Modules _ := (Scheme.Hom.conormal I.subschemeι).obj
  let DD : Scheme.Modules _ := SheafOfModules.dual (SheafOfModules.dual C)
  have hchart : ∀ U : I.subscheme.affineOpens,
      let fU : Γ(DD, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(C, U.1) :=
        (eBidual.inv.val.app (Opposite.op U.1)).hom
      ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range fU) = ⊤,
        colimit.ι (projectiveBundleGluingData C).functor U ≫ φ.hom =
          affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) fU hq ≫
            colimit.ι (projectiveBundleGluingData DD).functor U := by
    intro U
    letI : C.IsQuasicoherent := hC
    letI : DD.IsQuasicoherent := hDD
    haveI : Epi (eDD.hom : (Scheme.Modules.pullback (𝟙 I.subscheme)).obj DD ⟶ C) :=
      IsIso.epi_of_iso eDD.hom
    obtain ⟨m, hm, hs, hchartU⟩ :=
      Scheme.Modules.projectiveBundleMap_chart (𝟙 I.subscheme) DD C eDD.hom U U le_rfl
    have hσ : (I.subscheme.presheaf.map
        (homOfLE (le_rfl : (U : I.subscheme.Opens) ≤
          (𝟙 I.subscheme : I.subscheme ⟶ I.subscheme) ⁻¹ᵁ
            (U : I.subscheme.Opens))).op).hom.comp
        (Scheme.Hom.app (𝟙 I.subscheme) (U : I.subscheme.Opens)).hom =
        RingHom.id Γ(I.subscheme, (U : I.subscheme.Opens)) := by
      have hpre : I.subscheme.presheaf.map
          (homOfLE (le_rfl : (U : I.subscheme.Opens) ≤
            (𝟙 I.subscheme : I.subscheme ⟶ I.subscheme) ⁻¹ᵁ
              (U : I.subscheme.Opens))).op = 𝟙 _ := by
        have hmorph : (homOfLE (le_rfl : (U : I.subscheme.Opens) ≤
            (𝟙 I.subscheme : I.subscheme ⟶ I.subscheme) ⁻¹ᵁ
              (U : I.subscheme.Opens))).op = 𝟙 _ := Subsingleton.elim _ _
        rw [hmorph]
        exact CategoryTheory.Functor.map_id _ _
      rw [hpre, Scheme.Hom.id_app, CommRingCat.hom_id]
      ext x
      rfl
    have hpoint : ∀ s : Γ(DD, (U : I.subscheme.Opens)),
        m s = ((eBidual.inv.val.app (Opposite.op (U : I.subscheme.Opens))).hom) s := by
      intro s
      have hle : Scheme.Hom.pullbackSectionsLE (𝟙 I.subscheme) DD
            (U : I.subscheme.Opens) (U : I.subscheme.Opens) le_rfl s =
          Scheme.Hom.pullbackSections (𝟙 I.subscheme) DD (U : I.subscheme.Opens) s :=
        Scheme.Hom.pullbackSectionsLE_self (𝟙 I.subscheme) DD (U : I.subscheme.Opens) s
      rw [hm s, hle]
      change (((Scheme.Modules.pullbackId I.subscheme).hom.app DD ≫
          eBidual.inv).app (U : I.subscheme.Opens))
          (Scheme.Hom.pullbackSections (𝟙 I.subscheme) DD (U : I.subscheme.Opens) s) = _
      have happ : Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackId I.subscheme).hom.app DD ≫ eBidual.inv)
            (U : I.subscheme.Opens) =
          Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId I.subscheme).hom.app DD)
              (U : I.subscheme.Opens) ≫
            Scheme.Modules.Hom.app eBidual.inv (U : I.subscheme.Opens) :=
        Scheme.Modules.Hom.comp_app _ _
      rw [happ]
      have hcomp : (ConcreteCategory.hom
            (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId I.subscheme).hom.app DD)
                (U : I.subscheme.Opens) ≫
              Scheme.Modules.Hom.app eBidual.inv (U : I.subscheme.Opens)))
            (Scheme.Hom.pullbackSections (𝟙 I.subscheme) DD (U : I.subscheme.Opens) s) =
          (ConcreteCategory.hom
              (Scheme.Modules.Hom.app eBidual.inv (U : I.subscheme.Opens)))
            ((ConcreteCategory.hom
                (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId I.subscheme).hom.app DD)
                    (U : I.subscheme.Opens)))
              (Scheme.Hom.pullbackSections (𝟙 I.subscheme) DD
                (U : I.subscheme.Opens) s)) :=
        ConcreteCategory.comp_apply _ _ _
      rw [hcomp, Scheme.Hom.pullbackSections_id]
      rfl
    have hq : Submodule.span Γ(I.subscheme, (U : I.subscheme.Opens))
        (Set.range ((eBidual.inv.val.app (Opposite.op (U : I.subscheme.Opens))).hom)) = ⊤ := by
      have hfun : (⇑((eBidual.inv.val.app (Opposite.op (U : I.subscheme.Opens))).hom) :
          Γ(DD, (U : I.subscheme.Opens)) → Γ(C, (U : I.subscheme.Opens))) = ⇑m := by
        funext s
        exact (hpoint s).symm
      rw [hfun]
      exact hs
    refine ⟨hq, ?_⟩
    have hmap : ∀ (σ : Γ(I.subscheme, (U : I.subscheme.Opens)) →+*
          Γ(I.subscheme, (U : I.subscheme.Opens)))
        (hσ' : σ = RingHom.id Γ(I.subscheme, (U : I.subscheme.Opens)))
        (m' : Γ(DD, (U : I.subscheme.Opens)) →ₛₗ[σ] Γ(C, (U : I.subscheme.Opens)))
        (hm' : ∀ s, m' s =
          ((eBidual.inv.val.app (Opposite.op (U : I.subscheme.Opens))).hom) s)
        (hs' : Submodule.span Γ(I.subscheme, (U : I.subscheme.Opens)) (Set.range m') = ⊤),
        affineProjectiveBundle.mapHom (CommRingCat.ofHom σ) m' hs' =
          affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, (U : I.subscheme.Opens)))
            ((eBidual.inv.val.app (Opposite.op (U : I.subscheme.Opens))).hom) hq := by
      intro σ hσ' m' hm' hs'
      subst hσ'
      have hEq : m' = ((eBidual.inv.val.app (Opposite.op (U : I.subscheme.Opens))).hom) := by
        ext s
        exact hm' s
      subst hEq
      rfl
    have hφhom : φ.hom = Scheme.Modules.projectiveBundleMap (𝟙 I.subscheme) DD C eDD.hom := rfl
    rw [hφhom, hchartU]
    congr 1
    exact hmap _ hσ m hpoint hs
  have hinv : (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι =
      (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
        I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) := by
    exact I.sheafLift_ι _ _
  let qI : (Scheme.Modules.pullback I.blowUpπ).obj I.toModules ⟶
      (I.comap I.blowUpπ).sheaf :=
    (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
      I.pullbackSheafHom I.blowUpπ
  have hqI : qI ≫ (I.comap I.blowUpπ).sheafι =
      (Scheme.Modules.pullback I.blowUpπ).map
        (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) ≫
        (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom := by
    show ((Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
        I.pullbackSheafHom I.blowUpπ) ≫ (I.comap I.blowUpπ).sheafι = _
    have stepA : ((Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
          I.pullbackSheafHom I.blowUpπ) ≫ (I.comap I.blowUpπ).sheafι =
        (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
          (I.pullbackSheafHom I.blowUpπ ≫ (I.comap I.blowUpπ).sheafι) :=
      Category.assoc _ _ _
    have stepB : (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
          (I.pullbackSheafHom I.blowUpπ ≫ (I.comap I.blowUpπ).sheafι) =
        (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
          ((Scheme.Modules.pullback I.blowUpπ).map I.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom) :=
      congrArg (fun f => (Scheme.Modules.pullback I.blowUpπ).map
        (HodgeAtoms.sheafToModulesIso I).inv ≫ f)
        (Scheme.IdealSheafData.pullbackSheafHom_sheafι I I.blowUpπ)
    have stepC : (Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
          ((Scheme.Modules.pullback I.blowUpπ).map I.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom) =
        ((Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
          (Scheme.Modules.pullback I.blowUpπ).map I.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom :=
      (Category.assoc _ _ _).symm
    have stepD : ((Scheme.Modules.pullback I.blowUpπ).map (HodgeAtoms.sheafToModulesIso I).inv ≫
          (Scheme.Modules.pullback I.blowUpπ).map I.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom =
        (Scheme.Modules.pullback I.blowUpπ).map
          ((HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom :=
      congrArg (fun f => f ≫ (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom)
        ((Scheme.Modules.pullback I.blowUpπ).map_comp _ _).symm
    have stepE : (Scheme.Modules.pullback I.blowUpπ).map
          ((HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom =
        (Scheme.Modules.pullback I.blowUpπ).map
          (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
            I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) ≫
          (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom :=
      congrArg (fun f => (Scheme.Modules.pullback I.blowUpπ).map f ≫
        (Scheme.Modules.pullbackObjUnitIso I.blowUpπ).hom) hinv
    exact stepA.trans (stepB.trans (stepC.trans (stepD.trans stepE)))
  refine ⟨hCart, hfst, hexc, hIqc, hC, eK, heK, e, heProj, heMap, hCflf, eBidual,
    heBidual, hN, hrank, hDD, φ, hφπ, heφπ, hchart, qI, hqI⟩

end
