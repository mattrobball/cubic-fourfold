module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.Examples.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projectiveO1_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness.very_ample_iso
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.fibre_iso.cohomology_iso
import HodgeAtoms.Nodes.def.stack_layer.genus_zero

public section

open CategoryTheory AlgebraicGeometry Limits HomogeneousLocalization Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.projectiveLine
open scoped BigOperators MonObj

namespace HodgeAtoms

local notation "CSch" => Over (Spec (CommRingCat.of ℂ))

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def betaC : (standardProjectiveO1 1).1.left ≅ projectiveLine ℂ :=
  HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2))


private theorem betaC_hom_over :
    betaC.hom ≫ (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) =
    (standardProjectiveO1 1).1.hom := by
  have key : ∀ (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
      (g : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ))
      (h₁ : Function.RightInverse g f) (h₂ : Function.LeftInverse g f),
      (∀ r : ℂ, f (algebraMap ℂ (SymmetricAlgebra ℂ (Fin 2 → ℂ)) r) =
        algebraMap ℂ (MvPolynomial (Fin 2) ℂ) r) →
      (Proj.mapIso f g h₁ h₂).hom ≫
          Proj.toSpecZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ) 0))) =
        Proj.projToSpec (Fin 2) ℂ := by
    intro f g h₁ h₂ hf
    rw [Proj.mapIso_hom, Proj.map_toSpecZero_assoc, ← Spec.map_comp]
    refine congrArg (fun φ => Proj.toSpecZero _ ≫ Spec.map φ) ?_
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
    exact hf r
  rw [standardProjectiveO1_hom_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
    TauCeti.SymmetricAlgebra.projToSpec_def]
  exact key _ _ _ _ fun r =>
    AlgEquiv.commutes (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℂ (Fin 2))) r


variable (R : Type) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

private noncomputable def negOnChart (i : Fin 2) :
    Spec (.of (Away 𝒜 (coord R i))) ⟶ projectiveLine R :=
  polynomialPoint R (algebraMap R _) i (-((awayEquivPolynomial R i).symm Polynomial.X))

private theorem negOnChart_glue (i j : Fin 2) :
    pullback.fst (awayι R i) (awayι R j) ≫ negOnChart R i =
      pullback.snd (awayι R i) (awayι R j) ≫ negOnChart R j := by
  have glue : pullback.fst (awayι R 0) (awayι R 1) ≫ negOnChart R 0 =
      pullback.snd (awayι R 0) (awayι R 1) ≫ negOnChart R 1 := by
    apply Proj.pullback_fst_awayι_comp_eq_snd_comp (coord_mem R 0) one_pos
      (coord_mem R 1) one_pos
    let s := awayMap 𝒜 (coord_mem R 1) (rfl : coord R 0 * coord R 1 = _)
    let t := awayMap 𝒜 (coord_mem R 0) (mul_comm (coord R 0) (coord R 1))
    have hs : s.comp (algebraMap R _) = algebraMap R _ :=
      RingHom.ext (awayMap_algebraMap (coord_mem R 1) rfl)
    have ht : t.comp (algebraMap R _) = algebraMap R _ :=
      RingHom.ext (awayMap_algebraMap (coord_mem R 0) (mul_comm _ _))
    have hprod : s ((awayEquivPolynomial R 0).symm Polynomial.X) *
        t ((awayEquivPolynomial R 1).symm Polynomial.X) = 1 := coordinateFractions_mul R
    have hneg : s (-((awayEquivPolynomial R 0).symm Polynomial.X)) *
        t (-((awayEquivPolynomial R 1).symm Polynomial.X)) = 1 := by
      rw [map_neg, map_neg]
      exact (neg_mul_neg _ _).trans hprod
    have hrev : (0 : Fin 2).rev = 1 := by decide
    change Spec.map (CommRingCat.ofHom s) ≫ negOnChart R 0 =
      Spec.map (CommRingCat.ofHom t) ≫ negOnChart R 1
    simpa only [negOnChart, SpecMap_polynomialPoint, map_neg, hs, ht, hrev] using
      polynomialPoint_rev_of_mul_eq_one R (algebraMap R _) 0 hneg
  have glueSymm : pullback.fst (awayι R 1) (awayι R 0) ≫ negOnChart R 1 =
      pullback.snd (awayι R 1) (awayι R 0) ≫ negOnChart R 0 := by
    apply (cancel_epi (pullbackSymmetry (awayι R 0) (awayι R 1)).hom).mp
    simpa only [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      using glue.symm
  fin_cases i <;> fin_cases j
  · exact congrArg (· ≫ negOnChart R 0)
      ((cancel_mono (awayι R 0)).mp pullback.condition)
  · exact glue
  · exact glueSymm
  · exact congrArg (· ≫ negOnChart R 1)
      ((cancel_mono (awayι R 1)).mp pullback.condition)

private noncomputable def signMap : projectiveLine R ⟶ projectiveLine R :=
  (standardCover R).glueMorphisms (negOnChart R) (negOnChart_glue R)

private theorem polynomialChartι_comp_signMap (i : Fin 2) :
    polynomialChartι R i ≫ signMap R =
      Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X))) ≫ polynomialChartι R i := by
  have h : awayι R i ≫ signMap R = negOnChart R i := by
    refine (congrArg (· ≫ signMap R) (standardCover_f R i).symm).trans ?_
    exact (standardCover R).ι_glueMorphisms (negOnChart R) (negOnChart_glue R) i
  have hbase : (awayEquivPolynomial R i).toRingHom.comp (algebraMap R _) = Polynomial.C := by
    apply RingHom.ext
    intro r
    exact (awayEquivPolynomial R i).commutes r
  have hX := (awayEquivPolynomial R i).apply_symm_apply Polynomial.X
  calc
    polynomialChartι R i ≫ signMap R
      = Spec.map (CommRingCat.ofHom (awayEquivPolynomial R i).toRingHom) ≫
          negOnChart R i := by
        rw [polynomialChartι_def, RingEquiv.toCommRingCatIso_hom, Category.assoc, h,
          RingEquiv.toRingHom_eq_coe]
    _ = polynomialPoint R Polynomial.C i (-Polynomial.X) := by
        rw [negOnChart, SpecMap_polynomialPoint, map_neg, hbase]
        exact congrArg (polynomialPoint R Polynomial.C i) (congrArg (fun y => -y) hX)
    _ = _ := by rw [polynomialPoint_def]

private theorem signMap_comp_self : signMap R ≫ signMap R = 𝟙 (projectiveLine R) := by
  apply hom_ext_polynomialChartι
  intro i
  have hring : (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)).comp
        (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)) =
      RingHom.id (Polynomial R) := by
    apply Polynomial.ringHom_ext <;> simp
  rw [← Category.assoc, polynomialChartι_comp_signMap, Category.assoc,
    polynomialChartι_comp_signMap, ← Spec.map_comp_assoc]
  simp only [← CommRingCat.ofHom_comp, hring]
  simp

private theorem signMap_over : signMap R ≫ (projectiveLine R ↘ Spec (.of R)) =
    (projectiveLine R ↘ Spec (.of R)) := by
  apply hom_ext_polynomialChartι
  intro i
  rw [← Category.assoc, polynomialChartι_comp_signMap, Category.assoc, polynomialChartι_over,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => by simp

private theorem signMap_ne_one_C : signMap ℂ ≠ 𝟙 (projectiveLine ℂ) := by
  intro h
  have h2 : polynomialChartι ℂ 0 ≫ signMap ℂ = polynomialChartι ℂ 0 := by
    rw [h, Category.comp_id]
  rw [polynomialChartι_comp_signMap] at h2
  have h3 : Spec.map (CommRingCat.ofHom
        ((Polynomial.eval₂RingHom (Polynomial.C : ℂ →+* Polynomial ℂ)
          (-Polynomial.X)) : Polynomial ℂ →+* Polynomial ℂ)) = 𝟙 _ := by
    apply (cancel_mono (polynomialChartι ℂ 0)).mp
    rw [h2, Category.id_comp]
  have h3' : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (R := ℂ)
        Polynomial.C (-Polynomial.X))) =
      Spec.map (𝟙 (CommRingCat.of (Polynomial ℂ))) := by
    rw [h3, Spec.map_id]
  have h6 := Spec.map_injective h3'
  have h5 : (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X) :
        Polynomial ℂ →+* Polynomial ℂ) = RingHom.id _ := by
    have hh := congrArg CommRingCat.Hom.hom h6
    simpa using hh
  have h7 := congrFun (congrArg DFunLike.coe h5) Polynomial.X
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.id_apply] at h7
  have h8 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h7
  simp at h8
  norm_num at h8

private theorem signMap_comp_coordinatePower_two :
    signMap R ≫ coordinatePower R 2 = coordinatePower R 2 := by
  apply hom_ext_polynomialChartι
  intro i
  have hring : (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)).comp
        (Polynomial.expand R 2).toRingHom = (Polynomial.expand R 2).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [Polynomial.expand_eq_comp_X_pow]
  rw [← Category.assoc, polynomialChartι_comp_signMap, Category.assoc,
    polynomialChartι_comp_coordinatePower, ← Spec.map_comp_assoc]
  simp only [← CommRingCat.ofHom_comp, hring]



private noncomputable def xiT : PrestableMap (projectiveLine ℂ ↘ Spec (.of ℂ)) 0 where
  curve := projectiveLinePointedPrestableFamily ℂ
  map := coordinatePower ℂ 2
  w := comp_over (coordinatePower ℂ 2) (Spec (.of ℂ))

private theorem xiT_stable : xiT.IsStableMap := by
  refine PrestableMap.isStableMap_of_iso_projectiveLine_of_not_subsingleton xiT
    (Iso.refl _) ?_ ?_
  · exact Category.id_comp _
  · have hsurj := surjective_coordinatePower (n := 2) ℂ
    rw [Set.not_subsingleton_iff]
    refine Set.nontrivial_univ.mono fun x _ => ?_
    obtain ⟨a, ha⟩ := hsurj.surj x
    exact ⟨a, ha⟩

private noncomputable def curveAutC : Aut (projectiveLinePointedPrestableFamily ℂ) :=
  .of (PointedPrestableFamily.isoMk
    ⟨signMap ℂ, signMap ℂ, signMap_comp_self ℂ, signMap_comp_self ℂ⟩
    (signMap_over ℂ) (fun i => i.elim0))

private theorem curveAutC_hom_hom : curveAutC.asIso.hom.hom = signMap ℂ :=
  PointedPrestableFamily.isoMk_hom_hom _ _ _

private theorem curveAutC_ne : curveAutC ≠ 1 := by
  intro h
  apply signMap_ne_one_C
  have h2 := congr(($h).asIso.hom.hom)
  rw [curveAutC_hom_hom] at h2
  simp only [Aut.one_asIso, Iso.refl_hom, PointedPrestableFamily.id_hom] at h2
  exact h2

private noncomputable def aT : Aut xiT :=
  .of (PrestableMap.isoMk curveAutC.asIso (by
    rw [curveAutC_hom_hom]
    exact signMap_comp_coordinatePower_two ℂ))

private theorem aT_ne : aT ≠ 1 := by
  intro h
  apply curveAutC_ne
  have h2 := congrArg (PrestableMap.autToCurve xiT) h
  have h3 : PrestableMap.autToCurve xiT aT = curveAutC := by
    apply Aut.ext
    apply Iso.ext
    simp only [PrestableMap.autToCurve_apply_asIso_hom, aT]
    exact PrestableMap.isoMk_hom_curve _ _
  rw [h3, map_one] at h2
  exact h2

private noncomputable def hTgt : projectiveLine ℂ ⟶
    pullback (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
  pullback.lift betaC.inv (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) (by
    have hid : (𝟙_ CSch).hom = 𝟙 (Spec (CommRingCat.of ℂ)) := rfl
    rw [hid]
    exact (congrArg (betaC.inv ≫ ·) betaC_hom_over.symm).trans
      ((Iso.inv_hom_id_assoc betaC _).trans (Category.comp_id _).symm))

private theorem hTgt_comp_fst : hTgt ≫ pullback.fst (standardProjectiveO1 1).1.hom
    (𝟙_ CSch).hom = betaC.inv :=
  pullback.lift_fst _ _ _

private theorem hTgt_comp_snd : hTgt ≫ pullback.snd (standardProjectiveO1 1).1.hom
    (𝟙_ CSch).hom = (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) :=
  pullback.lift_snd _ _ _

private theorem hTgt_isIso : IsIso hTgt := by
  refine ⟨pullback.fst _ _ ≫ betaC.hom, ?_, ?_⟩
  · rw [hTgt, ← Category.assoc, pullback.lift_fst, Iso.inv_hom_id]
  · apply pullback.hom_ext
    · rw [hTgt, Category.assoc, pullback.lift_fst, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · have hid : (𝟙_ CSch).hom = 𝟙 (Spec (CommRingCat.of ℂ)) := rfl
      calc ((pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ betaC.hom) ≫
            hTgt) ≫ pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom
          = (pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫ betaC.hom) ≫
            (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) :=
            (Category.assoc _ _ _).trans (congrArg _ hTgt_comp_snd)
        _ = pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            (standardProjectiveO1 1).1.hom :=
            (Category.assoc _ _ _).trans (congrArg _ betaC_hom_over)
        _ = pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ≫
            𝟙 (Spec (CommRingCat.of ℂ)) :=
            (pullback.condition).trans (congrArg _ hid.symm)
        _ = pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            Category.comp_id _
        _ = 𝟙 _ ≫ pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom :=
            (Category.id_comp _).symm

private noncomputable def xiStd : PrestableMap
    (pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) 0 :=
  xiT.postcomp hTgt hTgt_comp_snd

private noncomputable def aStd : Aut xiStd := by
  haveI := hTgt_isIso
  exact xiT.postcompAut hTgt hTgt_comp_snd aT

private theorem aStd_ne : aStd ≠ 1 := by
  haveI := hTgt_isIso
  intro h
  apply aT_ne
  apply (xiT.postcompAut hTgt hTgt_comp_snd).injective
  rw [map_one]
  exact h

private theorem xiStd_stable : xiStd.IsStableMap := by
  haveI := hTgt_isIso
  exact (PrestableMap.isStableMap_postcomp_iff xiT hTgt
    hTgt_comp_snd).mpr xiT_stable

private theorem xiStd_degree : ∀ (K : Type) [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ (𝟙_ CSch).left),
    let C_s := pullback xiStd.curve.toBase s
    let p_C : C_s ⟶ xiStd.curve.total := pullback.fst xiStd.curve.toBase s
    letI : C_s.Over (Spec (CommRingCat.of K)) := ⟨pullback.snd xiStd.curve.toBase s⟩
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (p_C ≫ (xiStd.map ≫ pullback.fst (standardProjectiveO1 1).1.hom
          (𝟙_ CSch).hom))).obj (standardProjectiveO1 1).2) = 2 := by
  intro K _ _ s
  intro C_s p_C
  obtain ⟨φ, rfl⟩ : ∃ φ : ℂ →+* K, Spec.map (CommRingCat.ofHom φ) = s :=
    ⟨(Spec.preimage (show Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ)
      from s)).hom, by simp⟩
  letI : Algebra ℂ K := φ.toAlgebra
  letI : C_s.Over (Spec (CommRingCat.of K)) :=
    ⟨pullback.snd xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ))⟩
  have hmap : xiStd.map ≫ pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom =
      (coordinatePower ℂ 2 ≫ betaC.inv :
        xiStd.curve.total ⟶ (standardProjectiveO1 1).1.left) :=
    (congrArg (· ≫ pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom)
      (rfl : xiStd.map = coordinatePower ℂ 2 ≫ hTgt)).trans
      ((Category.assoc _ _ _).trans
        (congrArg (coordinatePower ℂ 2 ≫ ·) hTgt_comp_fst))
  rw [hmap]
  letI : xiStd.curve.total.Over (Spec (CommRingCat.of ℂ)) := ⟨xiStd.curve.toBase⟩
  haveI : CompactSpace xiStd.curve.total :=
    inferInstanceAs (CompactSpace (projectiveLine ℂ))
  haveI : QuasiSeparatedSpace xiStd.curve.total :=
    inferInstanceAs (QuasiSeparatedSpace (projectiveLine ℂ))
  have step1 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (coordinatePower ℂ 2 ≫ betaC.inv))).obj (standardProjectiveO1 1).2) =
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (coordinatePower ℂ 2 ≫ betaC.inv)).obj (standardProjectiveO1 1).2) := by
    have hcomp : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (p_C ≫ (coordinatePower ℂ 2 ≫ betaC.inv))).obj (standardProjectiveO1 1).2) ≅
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback p_C).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (coordinatePower ℂ 2 ≫ betaC.inv)).obj (standardProjectiveO1 1).2)) :=
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp p_C
          (coordinatePower ℂ 2 ≫ betaC.inv)).app (standardProjectiveO1 1).2).symm
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr K
      (((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.mapIso hcomp))]
    have h' : IsPullback p_C (C_s ↘ Spec (CommRingCat.of K))
        (xiStd.curve.total ↘ Spec (CommRingCat.of ℂ))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) :=
      IsPullback.of_hasPullback _ _
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_pullback h' _
  have hβinv_over : betaC.inv ≫ ((standardProjectiveO1 1).1.left ↘
        Spec (CommRingCat.of ℂ)) =
      (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) := by
    show betaC.inv ≫ (standardProjectiveO1 1).1.hom =
      (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))
    rw [← betaC_hom_over, Iso.inv_hom_id_assoc]
  have e1 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.inv).obj
          (standardProjectiveO1 1).2) =
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        (standardProjectiveO1 1).2 := by
    have h := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
      (k := ℂ) betaC.inv hβinv_over (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (standardProjectiveO1 1).2)
    rwa [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at h
  have e2 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      (standardProjectiveO1 1).2 = 1 := by
    obtain ⟨e⟩ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.basisProjComparison_pullback_twistingSheaf
      ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2)) 1
    let M : TauCeti.AlgebraicGeometry.InvertibleSheaf (projectiveLine ℂ) :=
      ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1, inferInstance⟩
    have h1 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (standardProjectiveO1 1).2 =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.hom).obj M) := by
      apply TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr
      rw [standardProjectiveO1_snd_obj,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj]
      exact e.symm
    rw [h1]
    have h2 := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
      (k := ℂ) betaC.hom (by exact betaC_hom_over)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk M)
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at h2
    rw [h2]
    exact projectiveLine.eulerDegree_twistingSheaf ℂ 1
  have hcomp2 : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (coordinatePower ℂ 2 ≫ betaC.inv)).obj (standardProjectiveO1 1).2) ≅
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (coordinatePower ℂ 2)).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.inv).obj
          (standardProjectiveO1 1).2)) :=
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
      (coordinatePower ℂ 2) betaC.inv).app (standardProjectiveO1 1).2).symm
  have hfin : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (coordinatePower ℂ 2)).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.inv).obj
            (standardProjectiveO1 1).2)) =
      2 * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.inv).obj
          (standardProjectiveO1 1).2) := by
    have h := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq
      ℂ (coordinatePower ℂ 2) (fun x => finrank_coordinatePower ℂ x)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.inv).obj
          (standardProjectiveO1 1).2))
    simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      Nat.cast_ofNat] using h
  have step2 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (coordinatePower ℂ 2 ≫ betaC.inv)).obj (standardProjectiveO1 1).2) = 2 := by
    calc TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (coordinatePower ℂ 2 ≫ betaC.inv)).obj (standardProjectiveO1 1).2)
        = TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (coordinatePower ℂ 2)).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.inv).obj
              (standardProjectiveO1 1).2)) :=
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr ℂ
            (((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι.mapIso hcomp2))
      _ = 2 * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback betaC.inv).obj
            (standardProjectiveO1 1).2) := hfin
      _ = 2 * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (standardProjectiveO1 1).2 := congrArg (2 * ·) e1
      _ = 2 * 1 := congrArg (2 * ·) e2
      _ = 2 := by norm_num
  exact step1.trans step2

private theorem xiStd_genus : HodgeAtoms.Stack.GenusZero xiStd.curve.toBase := by
  intro K _ _ s
  obtain ⟨φ, rfl⟩ : ∃ φ : ℂ →+* K, Spec.map (CommRingCat.ofHom φ) = s :=
    ⟨(Spec.preimage (show Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ)
      from s)).hom, by simp⟩
  letI : Algebra ℂ K := φ.toAlgebra
  let sq : IsPullback (projectiveLine.baseChangeProjection ℂ K)
      (projectiveLine K ↘ Spec (CommRingCat.of K))
      (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) :=
    projectiveLine.isPullback_baseChangeProjection ℂ K
  have h' : IsPullback (pullback.fst xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)))
      (pullback.snd xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)))
      (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) :=
    IsPullback.of_hasPullback _ _
  set e : projectiveLine K ≅ pullback xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)) :=
    sq.isoIsPullback _ _ h' with he
  letI : (pullback xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ))).Over
      (Spec (CommRingCat.of K)) := ⟨pullback.snd _ _⟩
  have hIsOver : e.hom ≫ (pullback xiStd.curve.toBase
        (Spec.map (CommRingCat.ofHom φ)) ↘ Spec (CommRingCat.of K)) =
      (projectiveLine K ↘ Spec (CommRingCat.of K)) := by
    rw [he]
    exact sq.isoIsPullback_hom_snd _ _ h'
  haveI : e.hom.IsOver (Spec (CommRingCat.of K)) := ⟨hIsOver⟩
  haveI : e.symm.hom.IsOver (Spec (CommRingCat.of K)) := ⟨by
    rw [he]
    calc (sq.isoIsPullback _ _ h').symm.hom ≫ (projectiveLine K ↘ Spec (CommRingCat.of K))
        = (sq.isoIsPullback _ _ h').symm.hom ≫ ((sq.isoIsPullback _ _ h').hom ≫
            pullback.snd xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ))) :=
          congrArg _ (sq.isoIsPullback_hom_snd _ _ h').symm
      _ = ((sq.isoIsPullback _ _ h').symm.hom ≫ (sq.isoIsPullback _ _ h').hom) ≫
            pullback.snd xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)) :=
          (Category.assoc _ _ _).symm
      _ = pullback.snd xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)) := by
          rw [Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
      _ = (pullback xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)) ↘
            Spec (CommRingCat.of K)) := rfl⟩
  obtain ⟨eL⟩ := HodgeAtoms.nonempty_cohomology_trivial_linearEquiv_of_iso K e.symm 1
  have hsub : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (projectiveLine K)).obj 1) := by
    have hg := projectiveLine.genus_eq_zero K
    rw [Scheme.genus_def] at hg
    exact Module.finrank_zero_iff.mp hg
  haveI hsub2 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial
          (pullback xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)))).obj 1) :=
    ⟨fun a b => eL.injective (Subsingleton.elim (eL a) (eL b))⟩
  have eunit : (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial
        (pullback xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ)))).obj ≅
      SheafOfModules.unit
        (pullback xiStd.curve.toBase (Spec.map (CommRingCat.ofHom φ))).ringCatSheaf := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj]
    exact TauCeti.SheafOfModules.freePUnitIsoUnit _
  exact ⟨fun a b => (ConcreteCategory.bijective_of_isIso
    ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor _ 1).mapIso
      eunit.symm).hom).injective (hsub2.elim _ _)⟩


/-- The degree-two projective-line example: the full GL_5 action has a
complex point with a nontrivial stabilizer. -/
@[blueprint "frame_action_p1_degree_two"]
theorem frameAction_p1_degree_two :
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
       (pol : Stack.StableMapPolarizationData Y H hH 0 2 (by decide))
       (D : Stack.FineModuliSchemeOfFramedStableMapsData Y H hH 0 2 (by decide) pol)
       (F : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.FrameChangeTransformation
         Y H hH 0 2 (by decide) pol D),
       (∀ (S : CSch) (g : S ⟶ GLC 5) (p : S ⟶ D.P),
         F.act S g p = lift g p ≫ F.isModObjAction.smul) ∧
       ∃ (p : (𝟙_ CSch) ⟶ D.P) (g : (𝟙_ CSch) ⟶ GLC 5),
         g ≠ 1 ∧ F.act (𝟙_ CSch) g p = p) := by
  haveI : IsIntegral (standardProjectiveO1 1).1.left := by
    let β := HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2))
    exact @IsIntegral.of_isIso _ _ inferInstance β.symm.hom β.symm.isIso_hom
  haveI : SmoothOfRelativeDimension 1 (standardProjectiveO1 1).1.hom :=
    HodgeAtoms.standardProjectiveO1_smoothOfRelativeDimension 1
  haveI : Smooth (standardProjectiveO1 1).1.hom :=
    SmoothOfRelativeDimension.smooth 1 (standardProjectiveO1 1).1.hom
  haveI : IsProjective (standardProjectiveO1 1).1.hom := by
    haveI : IsClosedImmersion (HodgeAtoms.standardProjectiveComparison 1).hom :=
      inferInstance
    refine ⟨⟨{ ambientDimension := 1
               immersion := (HodgeAtoms.standardProjectiveComparison 1).hom
               immersion_toBase := ?_ }⟩⟩
    let e := HodgeAtoms.standardProjectiveComparison 1
    let P := Over.mk (ProjectiveSpace.toBase (Fin (1 + 1)) (Spec (CommRingCat.of ℂ)))
    have h1 : e.hom ≫ P.hom = Proj.projToSpec (Fin (1 + 1)) ℂ :=
      IsPullback.isoPullback_hom_fst _
    have hProj : (standardProjectiveO1 1).1.hom = Proj.projToSpec (Fin (1 + 1)) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  obtain ⟨hY, hA, hH0, pol0, -, D0, _b, _a, _⟩ :=
    HodgeAtoms.HilbertGraph.framedModuli
      ({ scheme := (standardProjectiveO1 1).1.left
         structureMap := (standardProjectiveO1 1).1.hom } : SmoothProjectiveComplexVariety)
      1 (𝟙 _) 0 2 (by decide)
  let ιH := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId
    (standardProjectiveO1 1).1.left).app (standardProjectiveO1 1).2
  have hconv : ∀ (K : Type) [Field K] {X : Scheme} [X.Over (Spec (CommRingCat.of K))]
      (φ : X ⟶ (standardProjectiveO1 1).1.left),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj
            (standardProjectiveO1 1).2) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (𝟙 (standardProjectiveO1 1).1.left)).obj (standardProjectiveO1 1).2)) :=
    fun K _ X _ φ => TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr K
      (((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).mapIso ιH.symm)))
  have hH' : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ)),
      letI : (Limits.pullback (standardProjectiveO1 1).1.hom s).Over
          (Spec (CommRingCat.of K)) :=
        ⟨Limits.pullback.snd (standardProjectiveO1 1).1.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback (standardProjectiveO1 1).1.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (Limits.pullback.fst (standardProjectiveO1 1).1.hom s)).obj
            (standardProjectiveO1 1).2) := by
    intro K _ _ s
    exact HodgeAtoms.isVeryAmple_of_iso ⟨Limits.pullback.snd _ s⟩
      ⟨Limits.pullback.snd _ s⟩
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (Limits.pullback.fst _ s)).mapIso ιH) rfl (hH0 K s)
  have iso2 : (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (𝟙 (standardProjectiveO1 1).1.left)).obj (standardProjectiveO1 1).2)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (𝟙 (standardProjectiveO1 1).1.left)).obj (standardProjectiveO1 1).2))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (𝟙 (standardProjectiveO1 1).1.left)).obj (standardProjectiveO1 1).2) ≅
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          (standardProjectiveO1 1).2 (standardProjectiveO1 1).2)
        (standardProjectiveO1 1).2) :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrLeft
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrLeft ιH ≪≫
        TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrRight ιH) ≪≫
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrRight ιH
  let pol' : HodgeAtoms.Stack.StableMapPolarizationData (standardProjectiveO1 1).1
      (standardProjectiveO1 1).2 hH' 0 2 (by decide) :=
    { logDualizing := pol0.logDualizing
      sheaf := pol0.sheaf
      sheafIso := fun S ξ => pol0.sheafIso S ξ ≪≫
        TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductCongrRight
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback _).mapIso iso2)
      fiber_veryAmple_and_degree := fun S ξ hstable hdeg K _ _ s =>
        pol0.fiber_veryAmple_and_degree S ξ hstable
          (fun K' _ _ s' => by
            letI : (pullback ξ.of.obj.curve.toBase s').Over (Spec (CommRingCat.of K')) :=
              ⟨pullback.snd _ s'⟩
            exact (hconv K' _).symm.trans (hdeg K' s')) K s
      pullbackIso := pol0.pullbackIso
      pullbackIso_id := pol0.pullbackIso_id
      pullbackIso_comp := pol0.pullbackIso_comp
      pushforward_locallyFree_rank := fun S ξ hstable hdeg =>
        pol0.pushforward_locallyFree_rank S ξ hstable
          (fun K' _ _ s' => by
            letI : (pullback ξ.of.obj.curve.toBase s').Over (Spec (CommRingCat.of K')) :=
              ⟨pullback.snd _ s'⟩
            exact (hconv K' _).symm.trans (hdeg K' s')) }
  let D' : HodgeAtoms.Stack.FineModuliSchemeOfFramedStableMapsData (standardProjectiveO1 1).1
      (standardProjectiveO1 1).2 hH' 0 2 (by decide) pol' :=
    { P := D0.P
      finiteType := D0.finiteType
      quasiCompact := D0.quasiCompact
      u_univ := D0.u_univ
      u_univ_stable := D0.u_univ_stable
      u_univ_degree := fun K _ _ s => by
        letI : (pullback D0.u_univ.of.obj.curve.toBase s).Over (Spec (CommRingCat.of K)) :=
          ⟨pullback.snd _ s⟩
        exact (hconv K _).trans (D0.u_univ_degree K s)
      frame_univ := D0.frame_univ
      pullbackObj := D0.pullbackObj
      pullbackObj_eq := D0.pullbackObj_eq
      pullback_stable := D0.pullback_stable
      pullback_degree := fun S a K _ _ s => by
        letI : (pullback (D0.pullbackObj S a).of.obj.curve.toBase s).Over
            (Spec (CommRingCat.of K)) :=
          ⟨pullback.snd _ s⟩
        exact (hconv K _).trans (D0.pullback_degree S a K s)
      pullbackCurveHom := D0.pullbackCurveHom
      pullbackCurve_isPullback := D0.pullbackCurve_isPullback
      pullbackCurve_markings := D0.pullbackCurve_markings
      pullbackCurve_f := D0.pullbackCurve_f
      pullbackFrame := D0.pullbackFrame
      pullbackFrame_compat := D0.pullbackFrame_compat
      framed_aut_eq_refl := fun S v hstab vdeg frame iso c hc hpb hm hcf hcbase hframe =>
        D0.framed_aut_eq_refl S v hstab
          (fun K _ _ s => by
            letI : (pullback v.of.obj.curve.toBase s).Over (Spec (CommRingCat.of K)) :=
              ⟨pullback.snd _ s⟩
            exact (hconv K _).symm.trans (vdeg K s)) frame iso c hc hpb hm hcf
          hcbase hframe
      universal_bijection := fun S v hstab vdeg frame =>
        D0.universal_bijection S v hstab
          (fun K _ _ s => by
            letI : (pullback v.of.obj.curve.toBase s).Over (Spec (CommRingCat.of K)) :=
              ⟨pullback.snd _ s⟩
            exact (hconv K _).symm.trans (vdeg K s)) frame }
  obtain ⟨F, hform, -, hstab, -⟩ := frameAction_general
    (standardProjectiveO1 1).1 (standardProjectiveO1 1).2 hH' 0 2 (by decide) pol' D'
  let v : HodgeAtoms.Stack.MarkedMapObject (standardProjectiveO1 1).1.hom
      (𝟙_ CSch).hom 0 := ⟨⟨xiStd, xiStd_genus⟩⟩
  obtain ⟨𝒰, h𝒰⟩ := pol'.pushforward_locallyFree_rank (𝟙_ CSch) v xiStd_stable
    xiStd_degree
  have : Subsingleton (𝟙_ CSch).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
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
  let M := (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj
    (pol'.sheaf (𝟙_ CSch) v).obj
  let J := ULift.{0} (Fin (3 * 2 + 0 - 1))
  let ψ : (Scheme.Modules.pullback (𝒰.f i)).obj
        (SheafOfModules.free (R := (𝟙_ CSch).left.ringCatSheaf) J) ≅
      (Scheme.Modules.pullback (𝒰.f i)).obj M :=
    SheafOfModules.pullbackObjFreeIso (𝒰.f i).toRingCatSheafHom J ≪≫ φ.symm
  let frame_v : SheafOfModules.free (R := (𝟙_ CSch).left.ringCatSheaf) J ≅ M :=
    (Scheme.Modules.pullback (𝒰.f i)).preimageIso ψ
  obtain ⟨⟨p, hp1, -⟩, -⟩ := D'.universal_bijection (𝟙_ CSch) v xiStd_stable
    xiStd_degree frame_v
  obtain ⟨iso_p, -⟩ := hp1
  let iso_sub : v.of ≅ v.of := (ObjectProperty.ι _).preimageIso aStd.asIso
  let a_v : Aut v := .of ⟨CategoryTheory.CoreHom.mk iso_sub,
    CategoryTheory.CoreHom.mk iso_sub.symm, by ext <;> simp, by ext <;> simp⟩
  have ha_v : a_v ≠ 1 := by
    intro h
    apply aStd_ne
    have h2 : iso_sub = Iso.refl v.of := by
      have hh := congr(($h).asIso.hom.iso)
      simpa [a_v] using hh
    have h3 : (ObjectProperty.ι _).mapIso iso_sub = aStd.asIso := by
      apply Iso.ext
      show (ObjectProperty.ι _).map iso_sub.hom = aStd.asIso.hom
      exact Functor.map_preimage _ _
    rw [h2] at h3
    exact Aut.ext (by simpa using h3.symm)
  let b : Aut (D'.pullbackObj (𝟙_ CSch) p) :=
    .of (iso_p ≪≫ a_v.asIso ≪≫ iso_p.symm)
  have hb : b ≠ 1 := by
    intro h
    apply ha_v
    have hh : iso_p ≪≫ a_v.asIso ≪≫ iso_p.symm = Iso.refl _ := by
      have hcc := congr(($h).asIso)
      simpa only [b, Aut.one_asIso] using hcc
    apply Aut.ext
    simp only [Aut.one_asIso]
    calc a_v.asIso = iso_p.symm ≪≫ (iso_p ≪≫ a_v.asIso ≪≫ iso_p.symm) ≪≫ iso_p := by
          simp
      _ = iso_p.symm ≪≫ Iso.refl _ ≪≫ iso_p := by rw [hh]
      _ = Iso.refl v := by simp
  obtain ⟨ρ, hρinj, -, hρfix⟩ := hstab (𝟙_ CSch) p
  refine ⟨hH', pol', D', F, hform, p, ρ b, ?_, ?_⟩
  · intro hρ1
    apply hb
    apply hρinj
    rw [hρ1, map_one]
  · exact (hρfix _).mpr ⟨b, rfl⟩



end HodgeAtoms
