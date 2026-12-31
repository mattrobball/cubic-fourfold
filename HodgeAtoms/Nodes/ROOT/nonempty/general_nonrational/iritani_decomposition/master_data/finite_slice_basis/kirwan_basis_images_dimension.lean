module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_lci_chart_exists.conormal_free_over_regular_sequence_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_exists.finite_locally_free_projective_bundle_nonempty_over_field
import Hironaka.Scheme.Smooth.SubschemeStalk
import Hironaka.Scheme.Snc.HasSncWith
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Scheme.Modules Scheme.IdealSheafData

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- With a connected smooth center of codimension at least two the ordinary
exceptional divisor is nonempty, and the ordinary blowup ambient and divisor
dimensions differ by one. -/
@[blueprint "kirwan_basis_images_dimension"]
theorem kirwanBasisImagesDimension
    (X : Over S) (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g) :
    Nonempty I.exceptionalDivisor.subscheme ∧
      h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1 := by
  classical
  haveI : IsClosedImmersion I.subschemeι := g.centerRegular.1
  -- A positive-length regular sequence on the center makes the conormal free of
  -- positive rank on a neighborhood, so its projective bundle has a point.
  have hEx : Nonempty I.exceptionalDivisor.subscheme := by
    let z : I.subscheme := Classical.choice (inferInstance : Nonempty I.subscheme)
    obtain ⟨U, hzU, rs, hrs, hker⟩ := g.centerRegular.2 z
    have hlen : 0 < rs.length := by
      by_contra hlt
      have hnil : rs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hlt)
      subst hnil
      have hbot : I.subschemeι.ker.ideal U = ⊥ := by
        rw [← hker]
        simp [Ideal.ofList]
      have hst : (stalkIdeal I.subschemeι.ker) (I.subschemeι z) = ⊥ := by
        rw [stalkIdeal_eq_map I.subschemeι.ker U (I.subschemeι z) hzU, hbot, Ideal.map_bot]
      have hk : RingHom.ker (I.subschemeι.stalkMap z).hom = ⊥ := by
        rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion]
        exact hst
      have hinj : Function.Injective (I.subschemeι.stalkMap z).hom :=
        (RingHom.injective_iff_ker_eq_bot _).mpr hk
      have hsurj : Function.Surjective (I.subschemeι.stalkMap z).hom :=
        I.subschemeι.stalkMap_surjective z
      let eStalk :=
        RingEquiv.ofBijective (I.subschemeι.stalkMap z).hom ⟨hinj, hsurj⟩
      have hdim : ringKrullDim (X.left.presheaf.stalk (I.subschemeι z)) =
          ringKrullDim (I.subscheme.presheaf.stalk z) :=
        ringKrullDim_eq_of_ringEquiv eStalk
      obtain ⟨m, hm, hmr⟩ := hcodim z
      have hcoh : Order.coheight (I.subschemeι z) = Order.coheight z := by
        have h1 := ringKrullDim_stalk_eq_coheight (I.subschemeι z)
        have h2 := ringKrullDim_stalk_eq_coheight z
        exact (by simpa [h1, h2] using hdim)
      have : (m + r : ℕ) = m := by
        exact_mod_cast (hmr.trans (hcoh.trans hm.symm))
      omega
    let M : I.subscheme.Modules := (Scheme.Hom.conormal I.subschemeι).obj
    letI : M.IsQuasicoherent := g.conormalQC
    let W : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ (U : X.left.Opens)
    have hWaff : IsAffineOpen W := U.property.preimage I.subschemeι
    haveI : IsAffine W.toScheme := hWaff
    let idx := ULift (Fin rs.length)
    let eOver :=
      Classical.choice
        (conormal_free_over_regular_sequence_open I.subschemeι U rs hrs.toIsWeaklyRegular hker)
    let eNat := (overFunctorEquiv W).app M
    let eRestrict : (restrictFunctor W.ι).obj M ≅
        SheafOfModules.free (R := W.toScheme.ringCatSheaf) idx :=
      eNat.symm ≪≫ (overEquiv W).functor.mapIso eOver.symm ≪≫
        overEquivFunctorObjFreeIso W idx
    let ePull : (pullback W.ι).obj M ≅
        SheafOfModules.free (R := W.toScheme.ringCatSheaf) idx :=
      ((restrictFunctorIsoPullback W.ι).app M).symm ≪≫ eRestrict
    haveI : Epi ePull.hom := ⟨fun g h hgh => by
      have h2 := congrArg (ePull.inv ≫ ·) hgh
      rw [ePull.inv_hom_id_assoc g, ePull.inv_hom_id_assoc h] at h2
      exact h2⟩
    let F : W.toScheme.Modules := SheafOfModules.free (R := W.toScheme.ringCatSheaf) idx
    haveI : F.IsQuasicoherent := inferInstance
    let toP : F.projectiveBundle ⟶ M.projectiveBundle :=
      projectiveBundleMap W.ι M F ePull.hom
    let wpt : W.toScheme := ⟨z, hzU⟩
    let Xκ : Scheme := Spec (W.toScheme.residueField wpt)
    haveI : Unique Xκ := inferInstance
    let pt : Xκ := default
    let f : Xκ ⟶ W.toScheme := W.toScheme.fromSpecResidueField wpt
    let Ffl : FiniteLocallyFreeSheaf W.toScheme := FiniteLocallyFreeSheaf.free W.toScheme idx
    let Efl : FiniteLocallyFreeSheaf Xκ := (FiniteLocallyFreeSheaf.pullback f).obj Ffl
    have hrank : 0 < Efl.rank pt := by
      have hpt : f pt = wpt := W.toScheme.fromSpecResidueField_apply wpt pt
      rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hpt, FiniteLocallyFreeSheaf.rank_free_apply]
      simpa [idx, Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin] using hlen
    have hPκ : Nonempty Efl.obj.projectiveBundle := by
      let D : SheafOfModules Xκ.ringCatSheaf := Efl.obj
      have hD : D.IsLocallyFree := Efl.property.1
      letI : Efl.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
      let Rκ : Type _ := Γ(Xκ, (⊤ : Xκ.Opens))
      let Msec : Type _ := Γ(Efl.obj, (⊤ : Xκ.Opens))
      have hne : Nontrivial Msec := by
        by_contra! hsub
        have : Subsingleton Γ(Efl.obj, ⊤) := hsub
        have hz := Scheme.Modules.isZero_of_subsingleton_sections_top Efl.obj
        exact hrank.ne' ((Efl.isZero_obj_iff_forall_rank_eq_zero).mp hz pt)
      let eΓ := (Scheme.ΓSpecIso (W.toScheme.residueField wpt)).commRingCatIsoToRingEquiv
      have hFld : IsField Rκ := by
        refine ⟨⟨0, 1, fun h =>
          zero_ne_one (α := ↑(W.toScheme.residueField wpt)) ?_⟩, mul_comm, ?_⟩
        · exact (map_zero eΓ).symm.trans ((congrArg eΓ h).trans (map_one eΓ))
        · intro a ha
          have hnz : eΓ a ≠ 0 := fun he => ha (eΓ.injective (he.trans (map_zero eΓ).symm))
          refine ⟨eΓ.symm (eΓ a)⁻¹, eΓ.injective ?_⟩
          rw [map_mul, eΓ.apply_symm_apply, mul_inv_cancel₀ hnz, map_one]
      letI : Field Rκ := hFld.toField
      let b := Module.Free.chooseBasis Rκ Msec
      let φ := SymmetricAlgebra.equivMvPolynomial b
      have : IsDomain (SymmetricAlgebra Rκ Msec) :=
        φ.toRingEquiv.toMulEquiv.isDomain
          (MvPolynomial (Module.Free.ChooseBasisIndex Rκ Msec) Rκ)
      obtain ⟨s, hs⟩ := exists_ne (0 : Msec)
      let t := SymmetricAlgebra.ι Rκ Msec s
      have ht : t ≠ 0 := fun ht0 =>
        hs (SymmetricAlgebra.ι_injective Rκ Msec (ht0.trans (map_zero _).symm))
      let A := SymmetricAlgebra.grading Rκ Msec
      have ht1 : t ∈ A 1 := by
        change t ∈ LinearMap.range (SymmetricAlgebra.ι Rκ Msec) ^ 1
        rw [pow_one]
        exact ⟨s, rfl⟩
      let y : ProjectiveSpectrum A :=
        ⟨⊥, Ideal.isPrime_bot, fun hmem =>
          ht (hmem (HomogeneousIdeal.mem_irrelevant_of_mem A one_pos ht1))⟩
      let V : Xκ.affineOpens := ⟨⊤, isAffineOpen_top Xκ⟩
      let ι : affineProjectiveBundle Rκ Msec ⟶ Efl.obj.projectiveBundle :=
        Limits.colimit.ι (projectiveBundleGluingData Efl.obj).functor V
      exact ⟨ι y⟩
    let G : Xκ.Modules := (pullback f).obj F
    have eGF : G ≅ (pullback f).obj F := Iso.refl _
    obtain ⟨hG, eBC, _⟩ := projective_bundle_base_change f F G eGF
    have hobj : Efl.obj = G := by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj f Ffl,
        FiniteLocallyFreeSheaf.free_obj W.toScheme idx]
    let iE : SheafOfModules.IsQuasicoherent Efl.obj := inferInstance
    let p0 : @projectiveBundle Xκ Efl.obj iE := Classical.choice hPκ
    let iG : SheafOfModules.IsQuasicoherent G :=
      hobj.rec (motive := fun H _ => SheafOfModules.IsQuasicoherent H) iE
    let pTrans : ↥(@projectiveBundle Xκ G iG) :=
      hobj.rec (motive := fun H h =>
        ↥(@projectiveBundle Xκ H
          (h.rec (motive := fun H _ => SheafOfModules.IsQuasicoherent H) iE))) p0
    let p : @projectiveBundle Xκ G hG :=
      cast (congrArg (fun i : SheafOfModules.IsQuasicoherent G =>
        ↥(@projectiveBundle Xκ G i)) (proof_irrel iG hG)) pTrans
    refine ⟨g.ordinaryExceptional.inv
      (toP ((Limits.pullback.fst F.projectiveBundleπ f) (eBC.hom p)))⟩
  refine ⟨hEx, ?_⟩
  let amb : I.blowUp ⟶ S := I.blowUpπ ≫ X.hom
  let div : I.exceptionalDivisor.subscheme ⟶ S := I.exceptionalDivisor.subschemeι ≫ amb
  haveI : SmoothOfRelativeDimension h.ordinaryAmbientDimension amb := h.ordinaryAmbientSmooth
  haveI : SmoothOfRelativeDimension h.ordinaryDivisorDimension div := h.ordinaryDivisorSmooth
  haveI : Smooth div := SmoothOfRelativeDimension.smooth h.ordinaryDivisorDimension div
  haveI : JacobsonSpace I.exceptionalDivisor.subscheme :=
    LocallyOfFiniteType.jacobsonSpace div
  haveI : Nonempty I.exceptionalDivisor.subscheme := hEx
  obtain ⟨x, -, hx⟩ :=
    nonempty_inter_closedPoints (Z := (Set.univ : Set I.exceptionalDivisor.subscheme))
      Set.univ_nonempty isOpen_univ.isLocallyClosed
  have hxcl : IsClosed ({x} : Set I.exceptionalDivisor.subscheme) :=
    mem_closedPoints_iff.mp hx
  let y : I.blowUp := I.exceptionalDivisor.subschemeι x
  have hycl : IsClosed ({y} : Set I.blowUp) := by
    have hembed :=
      (inferInstance : IsClosedImmersion I.exceptionalDivisor.subschemeι).isClosedEmbedding
    simpa [y, Set.image_singleton] using hembed.isClosed_iff_image_isClosed.mp hxcl
  have hdivC : Order.coheight x = h.ordinaryDivisorDimension :=
    coheight_eq_of_isClosed_of_smoothOfRelativeDimension div hxcl
  have hambC : Order.coheight y = h.ordinaryAmbientDimension :=
    coheight_eq_of_isClosed_of_smoothOfRelativeDimension amb hycl
  obtain ⟨a, haReg, hIa⟩ := g.ordinaryCartier.exists_stalkIdeal_eq_span_singleton y
  have hySup : y ∈ I.exceptionalDivisor.support := subschemeι_mem_support I.exceptionalDivisor x
  have hproper : (stalkIdeal I.exceptionalDivisor) y ≠ ⊤ :=
    (I.exceptionalDivisor.mem_support_iff_stalkIdeal_ne_top y).mp hySup
  have haUnit : ¬ IsUnit a := by
    intro hu
    apply hproper
    rw [hIa, Ideal.span_singleton_eq_top.mpr hu]
  have haJac : a ∈ Ring.jacobson (I.blowUp.presheaf.stalk y) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact (IsLocalRing.mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr haUnit)
  haveI : Smooth amb := SmoothOfRelativeDimension.smooth h.ordinaryAmbientDimension amb
  haveI : IsLocallyNoetherian I.blowUp := LocallyOfFiniteType.isLocallyNoetherian amb
  haveI : IsNoetherianRing (I.blowUp.presheaf.stalk y) := inferInstance
  have hdrop :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson haReg haJac
  let eQuot : (I.blowUp.presheaf.stalk y ⧸ Ideal.span {a}) ≃+*
      I.exceptionalDivisor.subscheme.presheaf.stalk x :=
    (Ideal.quotEquivOfEq hIa).symm.trans (stalkQuotientEquiv I.exceptionalDivisor x)
  have hdimEq : ringKrullDim (I.blowUp.presheaf.stalk y ⧸ Ideal.span {a}) =
      ringKrullDim (I.exceptionalDivisor.subscheme.presheaf.stalk x) :=
    ringKrullDim_eq_of_ringEquiv eQuot
  have hsum : ringKrullDim (I.exceptionalDivisor.subscheme.presheaf.stalk x) + 1 =
      ringKrullDim (I.blowUp.presheaf.stalk y) := by
    rw [← hdimEq]
    exact hdrop
  have hdivK := ringKrullDim_stalk_eq_coheight x
  have hambK := ringKrullDim_stalk_eq_coheight y
  have hdivR : ringKrullDim (I.exceptionalDivisor.subscheme.presheaf.stalk x) =
      (h.ordinaryDivisorDimension : WithBot ℕ∞) := by
    rw [hdivK, hdivC]
    rfl
  have hambR : ringKrullDim (I.blowUp.presheaf.stalk y) =
      (h.ordinaryAmbientDimension : WithBot ℕ∞) := by
    rw [hambK, hambC]
    rfl
  have hsumNat : (h.ordinaryDivisorDimension : WithBot ℕ∞) + 1 =
      (h.ordinaryAmbientDimension : WithBot ℕ∞) := by
    simpa [hdivR, hambR] using hsum
  exact_mod_cast hsumNat.symm

end HodgeAtoms
