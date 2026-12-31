module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.minus_one_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-- Step: the normal bundle pulls back to `O(-1)` under any `P¹` identification. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_normal_bundle"]
theorem HodgeAtoms.minusOneCurveNormalBundle
    (S : SmoothProjectiveComplexVariety)
    [ConnectedSpace S.scheme]
    [SmoothOfRelativeDimension 2 S.structureMap]
    (E : Scheme) [IsIntegral E]
    (f : E ⟶ Spec ↧ℂ)
    (i : E ⟶ S.scheme) [IsClosedImmersion i]
    (hOver : i ≫ S.structureMap = f)
    (hDim : topologicalKrullDim E = 1)
    (hMinus :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
        ℂ S.scheme S.structureMap E f i hOver hDim) :
    let hCart : i.ker.IsEffectiveCartierIdeal :=
      HodgeAtoms.integral_curve_cartier S.over E i hDim
    let OE :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        i.ker hCart
    let N := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj OE
    let A := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
    letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
    let P1 := Proj A
    let p1 : P1 ⟶ Spec ↧ℂ :=
      Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    (∀ ι : P1 ≅ E, ι.hom ≫ f = p1 →
      Nonempty
        (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.hom).obj N).obj ≅
          Proj.twistingSheaf A (-1 : ℤ))) := by
  intro hCart OE N A P1 p1 ι hι
  letI : E.Over (Spec ↧ℂ) := ⟨f⟩
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  letI : P1.Over (Spec ↧ℂ) := ⟨Proj.toSpecCoeff A⟩
  have hp1 : p1 = Proj.toSpecCoeff A := by
    simp [p1, Proj.toSpecCoeff_def]
  have hιOver : ι.hom ≫ f = Proj.toSpecCoeff A := hι.trans hp1
  have hN : N.eulerDegree ℂ = -1 := by
    simpa only [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve,
      TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk] using hMinus.1
  have hιdeg : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.hom).obj N).eulerDegree ℂ = -1 := by
    have hdegree := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
      (k := ℂ) ι.hom hιOver (TauCeti.AlgebraicGeometry.LineBundleClass.mk N)
    calc
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback ι.hom
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk N)) := by
          simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
            TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk N) := hdegree
      _ = N.eulerDegree ℂ := by rw [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
      _ = -1 := hN
  let c : P1 ≅ TauCeti.AlgebraicGeometry.projectiveLine ℂ :=
    HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2))
  let φ : TauCeti.AlgebraicGeometry.projectiveLine ℂ ≅ P1 := c.symm
  letI : (TauCeti.AlgebraicGeometry.projectiveLine ℂ).Over (Spec ↧ℂ) :=
    ⟨TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec ↧ℂ⟩
  have hφ : φ.hom ≫ Proj.toSpecCoeff A =
      TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec ↧ℂ := by
    exact (HodgeAtoms.projMvPolynomialIsoProjSym_inv_isOver (k := ℂ) (n := 1)).comp_over
  let L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.hom).obj N
  let L' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ.hom).obj L
  have hL' : L'.eulerDegree ℂ = -1 := by
    have hdegree := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
      (k := ℂ) φ.hom hφ (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
    calc
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L') := by
          rw [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback φ.hom
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) := by
          rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := hdegree
      _ = L.eulerDegree ℂ := by rw [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
      _ = -1 := hιdeg
  have hclass : Nonempty (L'.obj ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-1)) :=
    (TauCeti.AlgebraicGeometry.projectiveLine.nonempty_iso_twistingSheaf_iff ℂ L' (-1)).2 hL'
  have htwist : Nonempty
      ((Scheme.Modules.pullback φ.hom).obj (Proj.twistingSheaf A (-1)) ≅
        Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-1)) := by
    let j := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.basisProjComparison_pullback_twistingSheaf
      ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2)) (-1)
    obtain ⟨j⟩ := j
    let cancel : (Scheme.Modules.pullback φ.hom).obj
        ((Scheme.Modules.pullback φ.inv).obj
          (Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-1))) ≅
          Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-1) :=
      (Scheme.Modules.pullbackComp φ.hom φ.inv).app _ ≪≫
        eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj _)
          φ.hom_inv_id) ≪≫
        (Scheme.Modules.pullbackId (TauCeti.AlgebraicGeometry.projectiveLine ℂ)).app _
    exact ⟨((Scheme.Modules.pullback φ.hom).mapIso j).symm ≪≫ cancel⟩
  have hIso : Nonempty (L'.obj ≅
      (Scheme.Modules.pullback φ.hom).obj (Proj.twistingSheaf A (-1))) := by
    obtain ⟨iL⟩ := hclass
    obtain ⟨iT⟩ := htwist
    exact ⟨iL ≪≫ iT.symm⟩
  have hModuleIso : Nonempty ((Scheme.Modules.pullback φ.hom).obj L.obj ≅
      (Scheme.Modules.pullback φ.hom).obj (Proj.twistingSheaf A (-1))) := by
    obtain ⟨iL⟩ := hIso
    exact ⟨(eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj φ.hom L)).symm ≪≫ iL⟩
  obtain ⟨iL⟩ := hModuleIso
  let iBack := (Scheme.Modules.pullback φ.inv).mapIso iL
  let cancelL : (Scheme.Modules.pullback φ.inv).obj
      ((Scheme.Modules.pullback φ.hom).obj L.obj) ≅ L.obj :=
    (Scheme.Modules.pullbackComp φ.inv φ.hom).app L.obj ≪≫
      eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj L.obj) φ.inv_hom_id) ≪≫
      (Scheme.Modules.pullbackId P1).app L.obj
  let cancelT : (Scheme.Modules.pullback φ.inv).obj
      ((Scheme.Modules.pullback φ.hom).obj (Proj.twistingSheaf A (-1))) ≅
      Proj.twistingSheaf A (-1) :=
    (Scheme.Modules.pullbackComp φ.inv φ.hom).app (Proj.twistingSheaf A (-1)) ≪≫
      eqToIso (congrArg
        (fun g => (Scheme.Modules.pullback g).obj (Proj.twistingSheaf A (-1)))
        φ.inv_hom_id) ≪≫
      (Scheme.Modules.pullbackId P1).app (Proj.twistingSheaf A (-1))
  change Nonempty (L.obj ≅ Proj.twistingSheaf A (-1))
  exact ⟨cancelL.symm ≪≫ iBack ≪≫ cancelT⟩
