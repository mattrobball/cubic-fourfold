module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every invertible sheaf on the complex projective line has Picard class an integer power of
the class of the Serre twist `O(1)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_power_classification.picard_generator"]
theorem projectiveLineSerre_class_generated :
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
    letI : P.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      ⟨Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin 2) ℂ).toCommRingCatIso.op).symm.hom⟩
    ∀ L : InvertibleSheaf P,
      ∃ n : ℤ, LineBundleClass.mk L = LineBundleClass.mk (projectiveLineSerreTwist 1) ^ n := by
  dsimp only
  intro L
  let e := basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2))
  let t : InvertibleSheaf (projectiveLine ℂ) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1,
      inferInstance⟩
  have hgen : ∀ a : LineBundleClass (projectiveLine ℂ), ∃ n : ℤ,
      a = LineBundleClass.mk t ^ n := by
    intro a
    let d := projectiveLine.picardDegreeEquiv ℂ
    refine ⟨d (Additive.ofMul a), ?_⟩
    have h := d.symm_apply_apply (Additive.ofMul a)
    change d.symm (d (Additive.ofMul a)) = Additive.ofMul a at h
    have hs : d.symm (d (Additive.ofMul a)) =
        Additive.ofMul (LineBundleClass.mk t ^ d (Additive.ofMul a)) := by
      calc
        _ = d.symm (d (Additive.ofMul a) • (1 : ℤ)) := by simp
        _ = d (Additive.ofMul a) • d.symm 1 := map_zsmul d.symm _ _
        _ = _ := by simp [d, t]
    exact Additive.ofMul.injective (h.symm.trans hs)
  have ht : LineBundleClass.pullbackEquiv e (LineBundleClass.mk t) =
      LineBundleClass.mk (projectiveLineSerreTwist 1) := by
    rw [LineBundleClass.pullbackEquiv_apply, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    change Nonempty ((Scheme.Modules.pullback e.hom).obj t.obj ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1)
    let b := Pi.basisFun ℂ (Fin 2)
    let q := SymmetricAlgebra.equivMvPolynomial b
    let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) ℂ :=
      ⟨q.toRingEquiv.toRingHom, fun h =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Fin 2 → ℂ) b _ _).2 h⟩
    let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f (show Function.RightInverse q.symm q from q.apply_symm_apply).surjective
    dsimp only [e, basisProjComparison, t]
    rw [Proj.mapIso_hom]
    change Nonempty ((Scheme.Modules.pullback (Proj.map f hf)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1)
    exact ⟨asIso (Proj.pullbackTwistingSheafMap f hf 1)⟩
  obtain ⟨n, hn⟩ := hgen ((LineBundleClass.pullbackEquiv e).symm (LineBundleClass.mk L))
  refine ⟨n, ?_⟩
  have := congrArg (LineBundleClass.pullbackEquiv e) hn
  simpa only [MulEquiv.apply_symm_apply, map_zpow, ht] using this

end HodgeAtoms

end
