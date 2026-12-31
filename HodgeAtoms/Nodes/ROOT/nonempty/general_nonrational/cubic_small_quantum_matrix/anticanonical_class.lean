module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Data.Finsupp.Interval
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.ProperAction.Basic

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The anticanonical class of a smooth cubic fourfold is `3` times the hyperplane class,
in rational cohomology and on every curve degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    [AlgebraicGeometry.LocallyOfFiniteType
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [AlgebraicGeometry.QuasiCompact
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [T2Space
      (AlgebraicGeometry.ComplexPoint
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)]
    [SecondCountableTopology
      (AlgebraicGeometry.ComplexPoint
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)] :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    let X : AlgebraicGeometry.Scheme := Y.left
    let f := Y.hom
    letI : IsProjective f :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    haveI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    let hSeparated : AlgebraicGeometry.Scheme.IsSeparated X := by
      rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.hom]
      infer_instance
    let i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
      HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let O_X : ℤ → X.Modules :=
      fun k => (Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k)
    let OX1 : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
      ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hSmooth,
        by
          dsimp [HodgeAtoms.restrictedSerreBundle]
          let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
            HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
          exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
            _ _ i
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let ω : X.Modules := HodgeAtoms.canonicalSheaf Y 4
    let hO3 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (O_X 3) :=
      @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
        _ _ i (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 3)
        (HodgeAtoms.projectiveSpaceTwistInvertible 3)
    let hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ω.dual := by
      obtain ⟨e⟩ :=
        («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf»
          F hF hhom hSmooth).1
      exact TauCeti.SheafOfModules.IsInvertible.of_iso (e := e.symm) (h := hO3)
    let N : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨ω.dual, hInv⟩
    (Nonempty (N.obj ≅ O_X 3) ∧
      HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass
        Y hSeparated N =
      3 • HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass
        Y hSeparated OX1) ∧
    (∀ (C : AlgebraicGeometry.Scheme.{0})
        [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ]
        (j : CategoryTheory.Over.mk (C ↘ Spec (.of ℂ)) ⟶ Y),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (⟨(Scheme.Modules.pullback j.left).obj N.obj,
            @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
              C X j.left N.obj N.2⟩) =
        3 * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (⟨(Scheme.Modules.pullback j.left).obj OX1.obj,
            @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
              C X j.left OX1.obj OX1.2⟩)) ∧
    (∀ (Z : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X),
      _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f N Z =
        3 * _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f OX1 Z) := by
  intro Y X f hSeparated i O_X OX1 ω hO3 hInv N
  have hSheaf := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf»
    F hF hhom hSmooth
  obtain ⟨⟨e3⟩, ⟨ecube⟩⟩ := hSheaf
  have eN3 : N.obj ≅ O_X 3 := e3
  let cube : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct OX1 OX1) OX1
  have hcubeObj : cube.obj =
      TauCeti.SheafOfModules.tensorProduct X.sheaf
        (TauCeti.SheafOfModules.tensorProduct X.sheaf (O_X 1) (O_X 1)) (O_X 1) := by
    simp only [cube, TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj]
    rfl
  have eCubeSheaf : N.obj ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf
        (TauCeti.SheafOfModules.tensorProduct X.sheaf (O_X 1) (O_X 1)) (O_X 1) :=
    eN3 ≪≫ ecube
  have eCube : N.obj ≅ cube.obj := eCubeSheaf ≪≫ eqToIso hcubeObj.symm
  have : AlgebraicGeometry.Smooth Y.hom := hSmooth
  have : AlgebraicGeometry.LocallyOfFiniteType Y.hom :=
    ‹AlgebraicGeometry.LocallyOfFiniteType
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom›
  have : AlgebraicGeometry.QuasiCompact Y.hom :=
    ‹AlgebraicGeometry.QuasiCompact
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom›
  have : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    ‹T2Space (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)›
  have : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ‹SecondCountableTopology (AlgebraicGeometry.ComplexPoint
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)›
  have hChern := first_chern_class_additive Y hSeparated N cube OX1 OX1
  have hChernIso := hChern.1 (ObjectProperty.isoMk _ eCube)
  have hChernPow : HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass Y hSeparated cube =
      (3 : ℤ) • HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass Y hSeparated OX1 :=
    hChern.2.2 3 (by norm_num)
  have hDegree : ∀ (C : AlgebraicGeometry.Scheme.{0})
      [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ]
      (j : CategoryTheory.Over.mk (C ↘ Spec (.of ℂ)) ⟶ Y),
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (⟨(Scheme.Modules.pullback j.left).obj N.obj,
            @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
              C X j.left N.obj N.2⟩) =
        3 * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (⟨(Scheme.Modules.pullback j.left).obj OX1.obj,
            @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
              C X j.left OX1.obj OX1.2⟩) := by
    intro C _ _ j
    simpa using
      («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive» C).2
        Y j 3 (by norm_num) N.obj OX1.obj N.2 OX1.2 eCubeSheaf
  refine ⟨⟨⟨eN3⟩, ?_⟩, hDegree, ?_⟩
  · exact hChernIso.trans (hChernPow.trans (by norm_cast))
  · open _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing in
    intro Z
    have hgeneral : ∀ {k : Type} [Field k] {V : AlgebraicGeometry.Scheme.{0}}
        (g : V ⟶ Spec (.of k)) [IsProper g]
        (L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf V) (n : ℤ),
        (∀ (C : AlgebraicGeometry.Scheme.{0}) (_ : C.Over (Spec (.of k)))
            (_ : C.IsCurveOver k) (ii : C ⟶ V),
          ii ≫ g = (C ↘ Spec (.of k)) →
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ii).obj L) =
            n * TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ii).obj L')) →
        oneCyclePairing g L = n • oneCyclePairing g L' := by
      intro k _ V g _ L L' n h
      classical
      have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace g
      have hv : ∀ (M : TauCeti.AlgebraicGeometry.InvertibleSheaf V)
          (x : {x : V // Order.height x = 1}),
          letI : (Classical.choose
              (exists_integral_curve_representative g x.1 x.2)).Over (Spec (.of k)) :=
            Classical.choose (Classical.choose_spec
              (exists_integral_curve_representative g x.1 x.2))
          oneCyclePairing g M
              ((one_cycle_group.curveEquivalence V).symm (Finsupp.single x 1)) =
            TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                (Classical.choose (Classical.choose_spec (Classical.choose_spec
                  (Classical.choose_spec
                    (exists_integral_curve_representative g x.1 x.2)))))).obj M) := by
        intro M x
        simp [oneCyclePairing_eq, FreeAddCommGroup.lift_apply_of]
      refine ((oneCyclePairing_basis_and_unique g L).2 _ ?_).symm
      intro x
      rw [AddMonoidHom.smul_apply, hv L' x, smul_eq_mul]
      exact (h _ _
        (Classical.choose (Classical.choose_spec (Classical.choose_spec
          (exists_integral_curve_representative g x.1 x.2)))) _
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec
            (exists_integral_curve_representative g x.1 x.2))))).2.1).symm
    have : IsProjective f := HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    have hext : oneCyclePairing f N = (3 : ℤ) • oneCyclePairing f OX1 :=
      hgeneral f N OX1 3 fun C i₁ i₂ ii hc => @hDegree C i₁ i₂ (Over.homMk ii hc)
    simpa using DFunLike.congr_fun hext Z

end HodgeAtoms
