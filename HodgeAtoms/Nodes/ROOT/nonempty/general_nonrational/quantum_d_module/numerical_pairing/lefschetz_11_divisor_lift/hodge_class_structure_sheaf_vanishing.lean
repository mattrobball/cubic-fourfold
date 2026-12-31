module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedInjectiveModel

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.hodge_filtration_zero_form_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.exponential_inclusion_zero_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.rational_comparison_at_given_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] AlgebraicGeometry.ComplexPoint.complexHasExt

/-- Let `x` be an integral singular class on a smooth projective complex variety whose rational
image is a Hodge class of type `(1,1)`. Then any lift `z` of `x` to the degree-two cohomology of
the first term of the exponential sequence maps to zero in the cohomology of the holomorphic
structure sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.hodge_class_structure_sheaf_vanishing"]
theorem hodgeIntegralClass_structureSheaf_vanishing
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (hY : «def.projective_variety» Y.left Y.hom)
    (x : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2)
    (z : Sheaf.H (exponentialSequence d (ComplexPoint Y)).X₁ 2)
    (hz : ((Abelian.Ext.mk₀ ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom)).postcomp _ (add_zero 2) z :
        (TopCat.Sheaf.const (TopCat.of (ComplexPoint Y)) (AddCommGrpCat.of ℤ)).H 2) =
      SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) 2 x) :
    letI : IsProjective Y.hom := hY.2
    letI : CompactSpace (ComplexPoint Y) := inferInstance
    let T := TopCat.of (ComplexPoint Y)
    let eQ := Classical.choose (rationalSheafSingularCoefficientCompatibility Y d 2)
    eQ.symm ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom x)) ∈
        AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ Y 1 →
      Sheaf.H.map (exponentialSequence d (ComplexPoint Y)).f 2 z = 0 := by
  dsimp only
  have : IsProjective Y.hom := hY.2
  have : CompactSpace (ComplexPoint Y) := inferInstance
  let T := TopCat.of (ComplexPoint Y)
  let cQ := rationalSheafSingularCoefficientCompatibility Y d 2
  let q := (Classical.choose cQ).symm
    ((integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom x))
  intro hq
  change q ∈ AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ Y 1 at hq
  have hF : AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ Y 2 q ∈
      AlgebraicGeometry.ComplexPoint.hodgeFiltrationComplexSubmodule Y 1 2 := by
    exact (show AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ Y 2 q ∈
      AlgebraicGeometry.ComplexPoint.hodgePiece Y 1 1 2 from hq).1
  let S := exponentialSequence d (ComplexPoint Y)
  let c : AddCommGrpCat.{0} ⥤ TopCat.Sheaf AddCommGrpCat.{0} T :=
    TopCat.Sheaf.constantFunctor T
  let coefficientIso : AddCommGrpCat.of (ULift.{0} ℤ) ≅ AddCommGrpCat.of ℤ :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso
  let lift := c.map coefficientIso.hom
  let rat := c.map (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)
  have hz' : Sheaf.H.map lift 2 z =
      SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) 2 x := hz
  have hq' : q = Sheaf.H.map rat 2
      (SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) 2 x) :=
    rationalComparison_atGivenDimension Y d 2 x
  have hq_lift : Sheaf.H.map (lift ≫ rat) 2 z = q :=
    (Sheaf.H.map_comp_apply lift rat z).trans
      ((congrArg (Sheaf.H.map rat 2) hz').trans hq'.symm)
  let toZeroForms := AlgebraicGeometry.ComplexPoint.fieldToComplexConstantSheaf ℚ Y ≫
    AlgebraicGeometry.ComplexPoint.constantsToHolomorphicDeRhamZeroSheaf Y d
  obtain ⟨e, he⟩ := exponentialInclusion_zeroForms Y d
  change S.f ≫ e.hom = (lift ≫ rat) ≫ toZeroForms at he
  have hzero : Sheaf.H.map (S.f ≫ e.hom) 2 z = 0 := by
    calc
      _ = Sheaf.H.map ((lift ≫ rat) ≫ toZeroForms) 2 z :=
        congrArg (fun f => Sheaf.H.map f 2 z) he
      _ = Sheaf.H.map toZeroForms 2 (Sheaf.H.map (lift ≫ rat) 2 z) :=
        Sheaf.H.map_comp_apply (lift ≫ rat) toZeroForms z
      _ = Sheaf.H.map toZeroForms 2 q := congrArg (Sheaf.H.map toZeroForms 2) hq_lift
      _ = 0 := hodgeFiltration_zeroForm_vanishing Y d ℚ 2 q hF
  have he_zero := (Sheaf.H.map_comp_apply S.f e.hom z).symm.trans hzero
  let s := Sheaf.H.map S.f 2 z
  change s = 0
  calc
    s = Sheaf.H.map (𝟙 S.X₂) 2 s := (Sheaf.H.map_id_apply s).symm
    _ = Sheaf.H.map (e.hom ≫ e.inv) 2 s :=
      congrArg (fun f => Sheaf.H.map f 2 s) e.hom_inv_id.symm
    _ = Sheaf.H.map e.inv 2 (Sheaf.H.map e.hom 2 s) :=
      Sheaf.H.map_comp_apply e.hom e.inv s
    _ = Sheaf.H.map e.inv 2 0 := congrArg (Sheaf.H.map e.inv 2) he_zero
    _ = 0 := map_zero _

end HodgeAtoms
