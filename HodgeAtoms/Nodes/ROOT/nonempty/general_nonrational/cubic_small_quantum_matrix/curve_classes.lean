module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.positive_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.degree_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.degree_monoid_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
public import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.structure_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
import Oka.AlgebraicGeometry.Modules.AffineVanishing
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra


@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes"]
theorem curve_classes
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let X := («def.cubic_fourfold» F hF hhom hSmooth).2.1.left
    let f := («def.cubic_fourfold» F hF hhom hSmooth).2.1.hom
    letI : IsProjective f := HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    let OX : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
      ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth,
        by
          dsimp [HodgeAtoms.restrictedSerreBundle]
          let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
            HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
          exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
            _ _ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
    (∀ (x : X) (hx : Order.height x = 1),
        (1 : ℤ) ≤ _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f OX
          ((_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence X).symm (Finsupp.single ⟨x, hx⟩ 1))) ∧
    (∀ Z Z' : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X,
        (∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
          _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f L Z =
          _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f L Z') ↔
          _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f OX Z =
          _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f OX Z') ∧
    ∃ e : (_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses f) ≃+ ℕ,
      (∀ (z : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X)
          (hz : QuotientAddGroup.mk z ∈ _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses f),
          ((e ⟨QuotientAddGroup.mk z, hz⟩ : ℕ) : ℤ) =
            _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f OX z) ∧
      (∀ (ℓ' : Fin 4 → MvPolynomial (Fin 6) ℂ),
          (hℓ' : ∀ i, ℓ' i ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1) →
          (hind' : LinearIndependent ℂ ℓ') →
          (hcontain' : F ∈ Ideal.span (Set.range ℓ')) →
          ∃ (x : X) (hx : Order.height x = 1),
            IsGenericPoint
              (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
                (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom).base x)
              (ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (Set.range ℓ')) ∧
            _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f OX
              ((_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence X).symm
                (Finsupp.single ⟨x, hx⟩ 1)) = 1 ∧
            ∀ d : ℕ,
              ((e.symm d :
                (_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses f)) :
                  _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X ⧸
                    (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
                      (_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f L).ker)) =
              d • QuotientAddGroup.mk
                ((_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence X).symm
                  (Finsupp.single ⟨x, hx⟩ 1))) := by
  intro X f OX
  classical
  have hProj : IsProjective f := HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  have hCompact : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group in
  obtain ⟨ℓ, hℓ, hind, hcont, -⟩ := lineExistsAndDegree F hF hhom hSmooth
  have hstruct : HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫ Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) = f := by
    obtain ⟨-, -, -, -, -, -, -, eL, eP, e1, -, -, -, -, -, -, -, hincS, -⟩ :=
      lineDegree ℓ hℓ hind F hF hhom hcont
    rw [← Proj.toSpecCoeff_def, ← lineDegreeStructureMap]
    exact hincS
  have hpos : ∀ (x : X) (hx : Order.height x = 1),
      (1 : ℤ) ≤ oneCyclePairing f OX ((curveEquivalence X).symm (Finsupp.single ⟨x, hx⟩ 1)) := by
    intro x hx
    obtain ⟨C, hO, hCc, i, hi, hif, hg⟩ := exists_integral_curve_representative f x hx
    have hi' := hi
    rw [oneCyclePairing_single_eq_eulerDegree f OX x hx C i hif hg]
    obtain ⟨-, -, -, hB⟩ := positive_degree.2.1 F hF hhom hSmooth
    have hdim : Order.krullDim (C : Type) = (1 : WithBot ℕ∞) := by
      rw [← topologicalKrullDim_eq_krullDim]
      exact Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ) (X := C)
    have hstr : (C ↘ Spec (.of ℂ)) =
        (i ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) ≫ Proj.toSpecZero
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) := by
      rw [← hif]
      exact (congrArg (fun t => i ≫ t) hstruct).symm.trans
        (Category.assoc i (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) _).symm
    obtain ⟨-, -, -, -, -, -, -, h1⟩ := hB C hCc.toIsIntegral hdim i (C ↘ Spec (.of ℂ)) hi hstr
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,
      Scheme.Modules.eulerCharBelow_two ℂ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj OX).obj,
      show Scheme.Modules.eulerCharBelow ℂ C (SheafOfModules.unit C.ringCatSheaf) 2 = _ from
        Scheme.Modules.eulerCharBelow_two ℂ (X := C) (SheafOfModules.unit C.ringCatSheaf)]
    exact h1
  have hscale : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X, ∃ k : ℤ,
      ∀ z, oneCyclePairing f L z = k * oneCyclePairing f OX z := by
    intro L
    obtain ⟨eP, heP, hadd, -, hL⟩ := cubicFourfoldPicardRestriction F hF hhom hSmooth
    obtain ⟨k, hk, -⟩ := hL L
    have he1 : eP 1 = TauCeti.AlgebraicGeometry.LineBundleClass.mk OX := by
      exact (heP 1).trans ((TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom_apply _ _).trans
        ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ _).trans
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
            ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj _ _)⟩)))
    let eH : Multiplicative ℤ →* TauCeti.AlgebraicGeometry.LineBundleClass
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left :=
      MonoidHom.mk' (fun a => eP a.toAdd) (fun a b => hadd a.toAdd b.toAdd)
    have hzpow : eP k = eP 1 ^ k := by
      have h := map_zpow eH (Multiplicative.ofAdd 1) k
      have hk1 : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
      rw [hk1] at h
      exact h
    have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk OX ^ k := by
      exact hk.symm.trans (hzpow.trans (congrArg (fun a => a ^ k) he1))
    have hone : ∀ y : {y : X // Order.height y = 1},
        oneCyclePairing f L ((curveEquivalence X).symm (Finsupp.single y 1)) =
          k * oneCyclePairing f OX ((curveEquivalence X).symm (Finsupp.single y 1)) := by
      rintro ⟨x, hx⟩
      obtain ⟨C, hO, hCc, i, hi, hif, hg⟩ := exists_integral_curve_representative f x hx
      have hi' := hi
      rw [oneCyclePairing_single_eq_eulerDegree f L x hx C i hif hg,
        oneCyclePairing_single_eq_eulerDegree f OX x hx C i hif hg]
      exact cubicFourfoldCurveDegreeScaling F hF hhom hSmooth C i hi hif.symm L k hclass
    refine ⟨k, fun z => ?_⟩
    obtain ⟨g, rfl⟩ := (curveEquivalence X).symm.surjective z
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
    | single y n =>
      have hsn : Finsupp.single y n = n • Finsupp.single y (1 : ℤ) := by simp
      rw [hsn, map_zsmul, map_zsmul, map_zsmul, hone y, smul_eq_mul, smul_eq_mul]
      ring
  have hb : ∀ Z Z' : oneCycleGroup X,
      (∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        oneCyclePairing f L Z = oneCyclePairing f L Z') ↔
        oneCyclePairing f OX Z = oneCyclePairing f OX Z' := by
    intro Z Z'
    refine ⟨fun h => h OX, fun h L => ?_⟩
    obtain ⟨k, hk⟩ := hscale L
    rw [hk, hk, h]
  have hline : ∀ (ℓ' : Fin 4 → MvPolynomial (Fin 6) ℂ),
      (∀ i, ℓ' i ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1) →
      LinearIndependent ℂ ℓ' → F ∈ Ideal.span (Set.range ℓ') →
      ∃ (x : X) (hx : Order.height x = 1),
        IsGenericPoint
          (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
            (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom).base x)
          (ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (Set.range ℓ')) ∧
        oneCyclePairing f OX ((curveEquivalence X).symm (Finsupp.single ⟨x, hx⟩ 1)) = 1 := by
    intro ℓ' hℓ' hind' hcont'
    have habs : ∀ (Lc : Scheme.{0}) (hO : Lc.Over (Spec (.of ℂ))) (_ : Lc.IsCurveOver ℂ)
        (jX : Lc ⟶ X) (j : Lc ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)),
        IsClosedImmersion j → jX ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom = j →
        jX ≫ f = (Lc ↘ Spec (.of ℂ)) →
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback jX
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk OX)) = 1 →
        (∀ p : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ),
          (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from p) ∈
            ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (Set.range ℓ') ↔ p ∈ Set.range j.base) →
        ∃ (x : X) (hx : Order.height x = 1),
          IsGenericPoint
            (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
              (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom).base x)
            (ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (Set.range ℓ')) ∧
          oneCyclePairing f OX ((curveEquivalence X).symm (Finsupp.single ⟨x, hx⟩ 1)) = 1 := by
      intro Lc hO hc jX j hj hfac hover hdeg hrange
      have hincC : IsClosedImmersion (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) :=
        cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
      have hcomp : IsClosedImmersion (jX ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) := by
        rw [hfac]
        exact hj
      have hmono : Mono (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) := inferInstance
      have hsep : IsSeparated (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) := inferInstance
      have hjX : IsClosedImmersion jX :=
        @IsClosedImmersion.of_comp _ _ _ jX (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
          hcomp hsep
      have hdim := topologicalKrullDim_eq_height_of_isClosedImmersion jX
      have hx : Order.height (jX.base (genericPoint Lc)) = 1 := by
        have h1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := ℂ) (X := Lc)
        rw [hdim] at h1
        exact_mod_cast h1
      refine ⟨jX.base (genericPoint Lc), hx, ?_, ?_⟩
      · have hcl := j.isClosedEmbedding.closure_image_eq {genericPoint Lc}
        rw [Set.image_singleton, (genericPoint_spec Lc).def, Set.image_univ] at hcl
        have hpt : (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom).base
            (jX.base (genericPoint Lc)) = j.base (genericPoint Lc) := by
          rw [← hfac]
          rfl
        have hgp : IsGenericPoint (j.base (genericPoint Lc))
            (ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (Set.range ℓ')) := by
          refine hcl.trans ?_
          ext p
          exact (hrange p).symm
        rw [← hpt] at hgp
        exact hgp
      · rw [oneCyclePairing_single_eq_eulerDegree f OX _ hx Lc jX hover rfl]
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at hdeg
        exact hdeg
    obtain ⟨-, -, -, -, -, hIℓ, hIstd, eLines, ePoly, eP1, hj, -, hinc, hfacL, hXo,
      -, -, -, -, -, -, hcurve, -, -, OXInv, OLInv, hOX, -, -, -, -, -, -, -, -, -, -,
      hdeg1, -⟩ := lineDegree ℓ' hℓ' hind' F hF hhom hcont'
    obtain ⟨isoOX⟩ := hOX
    refine habs _ ⟨_⟩ hcurve _ _ hj hfacL hXo ?_ ?_
    · have hmk : TauCeti.AlgebraicGeometry.LineBundleClass.mk OX =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk OXInv :=
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr ⟨isoOX.symm⟩
      rw [hmk]
      exact hdeg1
    · intro p
      let _ : GradedRing (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span (Set.range ℓ'))) :=
        TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ hIℓ
      refine Iff.trans ?_ (mem_range_proj_map_iff _ _
        (fun b => Ideal.Quotient.mk_surjective b) p).symm
      constructor
      · intro hp a ha
        have hmem : a ∈ Ideal.span (Set.range ℓ') := Ideal.Quotient.eq_zero_iff_mem.1 ha
        exact (Ideal.span_le.2 hp) hmem
      · rintro h _ ⟨i, rfl⟩
        exact h _ (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨x₀, hx₀, -, h₀⟩ := hline ℓ hℓ hind hcont
  have hK : ∀ z, z ∈ (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      (oneCyclePairing f L).ker) ↔ oneCyclePairing f OX z = 0 := by
    intro z
    simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    refine ⟨fun h => h OX, fun h L => ?_⟩
    obtain ⟨k, hk⟩ := hscale L
    rw [hk, h, mul_zero]
  have hnn : ∀ z : oneCycleGroup X,
      (QuotientAddGroup.mk z : oneCycleGroup X ⧸ (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        (oneCyclePairing f L).ker)) ∈ effectiveNumericalCurveClasses f →
      0 ≤ oneCyclePairing f OX z := by
    intro z hz
    let D := QuotientAddGroup.lift (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      (oneCyclePairing f L).ker) (oneCyclePairing f OX) (fun w hw => (hK w).1 hw)
    have hle : effectiveNumericalCurveClasses f ≤
        AddSubmonoid.comap D
          { carrier := {x : ℤ | 0 ≤ x}, zero_mem' := show (0 : ℤ) ≤ 0 from le_rfl,
            add_mem' := fun {a b} ha hb => show (0 : ℤ) ≤ a + b from add_nonneg ha hb } := by
      rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses_eq]
      rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClassesOverField_def]
      refine (AddSubmonoid.closure_le).2 ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨n, hheight, hn⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp y.property
      have hn' : n = 1 := Int.ofNat.inj hn
      have hy : Order.height y.val = 1 := by simpa [hn'] using hheight
      change (0 : ℤ) ≤ oneCyclePairing f OX
        ((curveEquivalence X).symm (Finsupp.single ⟨y.val, hy⟩ 1))
      exact zero_le_one.trans (hpos y.val hy)
    exact hle hz
  obtain ⟨e, he⟩ := exists_addEquiv_nat_of_degree _ (oneCyclePairing f OX) hK
    (effectiveNumericalCurveClasses f) hnn _
    (curveCycle_mem_effectiveNumericalCurveClasses f x₀ hx₀) h₀
  refine ⟨hpos, hb, e, he, ?_⟩
  intro ℓ' hℓ' hind' hcont'
  obtain ⟨x, hx, hgen, h1⟩ := hline ℓ' hℓ' hind' hcont'
  refine ⟨x, hx, hgen, h1, fun d => ?_⟩
  let s : effectiveNumericalCurveClasses f :=
    ⟨_, curveCycle_mem_effectiveNumericalCurveClasses f x hx⟩
  have hs : e s = 1 := by
    have := he _ (curveCycle_mem_effectiveNumericalCurveClasses f x hx)
    rw [h1] at this
    exact_mod_cast this
  have hsymm : e.symm d = d • s := by
    rw [AddEquiv.symm_apply_eq, map_nsmul, hs]
    simp
  rw [hsymm]
  rfl

end HodgeAtoms
