module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_ext_carrying_theta_base_change
public import TauCeti.RingTheory.KoszulComplex.Regular
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_free_resolution
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- A weakly regular sequence admits the explicit Koszul projective resolution compatible
with the Koszul augmentation. -/
theorem koszulProjectiveResolutionOfWeaklyRegular
    {A : Type u} [CommRing A] {c : ℕ} (h : Fin c → A)
    (hh : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h)) :
    ∃ res : ProjectiveResolution
        (ModuleCat.of A (ULift.{u} (A ⧸
          Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))),
      ∃ isoK : res.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) h),
        res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A)
          (dotProductEquiv A (Fin c) h) := by
  classical
  obtain ⟨hFree, -, hExact, ⟨e0, he0⟩, hSurj, -⟩ := weakly_regular_free_resolution h hh
  let φ : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) h
  let K : ChainComplex (ModuleCat.{u} A) ℕ := TauCeti.koszulComplex φ
  let Zobj : ModuleCat.{u} A :=
    ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
  let L : ChainComplex (ModuleCat.{u} A) ℕ := (ChainComplex.single₀ (ModuleCat.{u} A)).obj Zobj
  let α : K ⟶ L := koszulAugmentationChainMap A (Fin c → A) φ
  let augSpan : ExteriorAlgebra.exteriorPower A 0 (Fin c → A) →ₗ[A]
      A ⧸ Ideal.span (Set.range φ) :=
    koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.span (Set.range φ))
  let qI : (A ⧸ Ideal.ofList (List.ofFn h)) ≃ₗ[A] A ⧸ Ideal.span (Set.range φ) :=
    Submodule.quotEquivOfEq _ _ (koszulSequenceIdeal_eq_functionalRange (A := A) h).symm
  have hqI : ∀ a : A, qI (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := fun a =>
    Submodule.quotEquivOfEq_mk _ _ _ a
  have qaug : ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
      qI (koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.ofList (List.ofFn h)) x) =
        augSpan x := by
    intro x
    have h1 : koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.ofList (List.ofFn h)) x =
        Ideal.Quotient.mk _ (ExteriorAlgebra.algebraMapInv
          (x : ExteriorAlgebra A (Fin c → A))) := by
      rw [koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    have h2 : augSpan x =
        Ideal.Quotient.mk _ (ExteriorAlgebra.algebraMapInv
          (x : ExteriorAlgebra A (Fin c → A))) := by
      show koszulDegreeZeroAugmentation A (Fin c → A) _ x = _
      rw [koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    rw [h1, h2]
    exact hqI _
  have haugSpan_surj : Function.Surjective augSpan := by
    intro b
    obtain ⟨x, hx⟩ := hSurj (qI.symm b)
    refine ⟨x, ?_⟩
    rw [← qaug x, hx]
    exact qI.apply_symm_apply b
  let E0 : (ExteriorAlgebra.exteriorPower A 0 (Fin c → A) ⧸
        LinearMap.range (TauCeti.koszulDifferential φ 0)) ≃ₗ[A]
      ULift.{u} (A ⧸ Ideal.span (Set.range φ)) :=
    e0.trans (qI.trans ULift.moduleEquiv.symm)
  have hE0 : ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
      E0 (Submodule.Quotient.mk x) = ULift.up (augSpan x) := by
    intro x
    show (ULift.moduleEquiv (R := A) (M := A ⧸ Ideal.span (Set.range φ))).symm
      (qI (e0 (Submodule.Quotient.mk x))) = ULift.up (augSpan x)
    rw [he0 x, qaug x]
    rfl
  let augMap : K.X 0 ⟶ Zobj :=
    ModuleCat.ofHom ((ULift.moduleEquiv (R := A)
      (M := A ⧸ Ideal.span (Set.range φ))).symm.toLinearMap.comp augSpan)
  have haugMap_apply : ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
      augMap.hom x = ULift.up (augSpan x) := fun x => rfl
  haveI : Epi augMap := by
    apply ConcreteCategory.epi_of_surjective
    intro b
    obtain ⟨b', hb'⟩ :=
      (ULift.moduleEquiv (R := A) (M := A ⧸ Ideal.span (Set.range φ))).symm.surjective b
    obtain ⟨x, hx⟩ := haugSpan_surj b'
    refine ⟨x, ?_⟩
    rw [haugMap_apply, hx, ← hb']
    rfl
  have hself : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Zobj).hom =
      𝟙 Zobj := rfl
  have haugf : α.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Zobj).hom =
      augMap := by
    rw [hself]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    show ULift.down ((α.f 0).hom x) = ULift.down (augMap.hom x)
    exact koszulAugmentationChainMap_f_zero_down_apply A (Fin c → A) φ x
  have hd : (K.sc' 1 0 0).f = ModuleCat.ofHom (TauCeti.koszulDifferential φ 0) := by
    change K.d (0 + 1) 0 = _
    exact TauCeti.koszulComplex_d φ 0
  let isoQuot : ModuleCat.of A
        (↑(K.X 0) ⧸ LinearMap.range ((K.sc' 1 0 0).f.hom)) ≅ Zobj := by
    rw [hd]
    change ModuleCat.of A (ExteriorAlgebra.exteriorPower A 0 (Fin c → A) ⧸
      LinearMap.range (TauCeti.koszulDifferential φ 0)) ≅ Zobj
    exact E0.toModuleIso
  let equivK : K.opcycles 0 ≅ Zobj :=
    K.opcyclesIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero ≪≫
      (K.sc' 1 0 0).moduleCatOpcyclesIso ≪≫ isoQuot
  have facK : K.pOpcycles 0 ≫ equivK.hom = augMap := by
    show K.pOpcycles 0 ≫ (K.opcyclesIsoSc' 1 0 0 (ChainComplex.prev ℕ 0)
      ChainComplex.next_nat_zero ≪≫ (K.sc' 1 0 0).moduleCatOpcyclesIso ≪≫ isoQuot).hom =
        augMap
    simp only [Iso.trans_hom, ← Category.assoc,
      HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom,
      ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show isoQuot.hom.hom (Submodule.Quotient.mk x) = augMap.hom x
    exact hE0 x
  let equivL : L.opcycles 0 ≅ Zobj :=
    (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 Zobj).symm
  have facL : L.pOpcycles 0 ≫ equivL.hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Zobj).hom :=
    HomologicalComplex.pOpcycles_singleObjOpcyclesSelfIso_inv _ _ _
  have hpK : augMap ≫ equivK.inv = K.pOpcycles 0 := by
    rw [← facK, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomp : equivK.inv ≫ HomologicalComplex.opcyclesMap α 0 ≫ equivL.hom = 𝟙 Zobj := by
    rw [← cancel_epi augMap, ← Category.assoc augMap equivK.inv _, hpK,
      HomologicalComplex.p_opcyclesMap_assoc, facL, haugf, Category.comp_id]
  haveI : IsIso (HomologicalComplex.opcyclesMap α 0) := by
    have hiso : IsIso (equivK.inv ≫ HomologicalComplex.opcyclesMap α 0 ≫ equivL.hom) := by
      rw [hcomp]
      infer_instance
    have h1 : IsIso (HomologicalComplex.opcyclesMap α 0 ≫ equivL.hom) :=
      IsIso.of_isIso_comp_left equivK.inv _
    exact IsIso.of_isIso_comp_right _ equivL.hom
  have h0iso : IsIso (HomologicalComplex.homologyMap α 0) := by
    have e : HomologicalComplex.homologyMap α 0 =
        K.homologyι 0 ≫ HomologicalComplex.opcyclesMap α 0 ≫ inv (L.homologyι 0) := by
      rw [← HomologicalComplex.homologyι_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance
  have hα : QuasiIso α := by
    refine (quasiIso_iff α).2 fun i => ?_
    by_cases hi : i = 0
    · subst hi
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact h0iso
    · have hL : L.ExactAt i :=
        HomologicalComplex.exactAt_single_obj (ComplexShape.down ℕ) 0 Zobj i hi
      exact (quasiIsoAt_iff_exactAt' α i hL).mpr (hExact i (Nat.pos_of_ne_zero hi))
  refine ⟨⟨K, ?_, α, hα⟩, Iso.refl K, ?_⟩
  · intro n
    show Projective (ModuleCat.of A (ExteriorAlgebra.exteriorPower A n (Fin c → A)))
    haveI := (hFree n).1
    infer_instance
  · show α = (Iso.refl K).hom ≫ α
    simp

end HodgeAtoms
