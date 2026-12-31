module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.minus_one_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_p1_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_normal_bundle

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-- Let `S` be a smooth connected projective surface over `ℂ`, and let `E` be a `(-1)`-curve on
`S` in the sense of
`ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number`: an integral
curve on `S` with `E · E = -1` and `K_S · E = -1`. Since `S` is smooth, `E` is an effective Cartier
divisor on `S`. Let `O_S(E)` be its invertible sheaf, the dual of the ideal sheaf of `E`, and let
`N_{E/S} = O_S(E)|_E` be the restriction of that sheaf to `E` (the normal sheaf of `E` in `S`).
Then there is an isomorphism of `ℂ`-schemes `ι : P^1_ℂ → E`, and for every isomorphism of
`ℂ`-schemes `ι : P^1_ℂ → E` the invertible sheaf `ι^* N_{E/S}` on `P^1_ℂ` is isomorphic to
`O_{P^1_ℂ}(-1)`. Here `P^1_ℂ` is `Proj` of the standard graded polynomial ring `ℂ[x, y]`, and
`O(-1)` is the degree `-1` local-fraction sheaf on that `Proj`. Thus `E` is an exceptional curve
of the first kind. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.minus_one_curve_exceptional"]
theorem HodgeAtoms.minusOneCurveExceptional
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
    (∃ ι : P1 ≅ E, ι.hom ≫ f = p1) ∧
      (∀ ι : P1 ≅ E, ι.hom ≫ f = p1 →
        Nonempty
          (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.hom).obj N).obj ≅
            Proj.twistingSheaf A (-1 : ℤ))) := by
  intro hCart OE N A P1 p1
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra
  obtain ⟨ι, hι⟩ := HodgeAtoms.minusOneCurveP1Iso S E f i hOver hDim hMinus
  let b : P1 ≅ TauCeti.AlgebraicGeometry.projectiveLine ℂ :=
    HodgeAtoms.basisProjComparison ℂ (Fin 2 → ℂ) (Fin 2) (Pi.basisFun ℂ (Fin 2))
  have hb : b.inv ≫ Proj.toSpecCoeff A =
      (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec ↧ℂ) :=
    (HodgeAtoms.projMvPolynomialIsoProjSym_inv_isOver (k := ℂ) (n := 1)).comp_over
  refine ⟨⟨b ≪≫ ι, ?_⟩, HodgeAtoms.minusOneCurveNormalBundle S E f i hOver hDim hMinus⟩
  have hp1 : p1 = Proj.toSpecCoeff A := by simp [p1, Proj.toSpecCoeff_def]
  simp only [Iso.trans_hom, Category.assoc, hι, ← hb, Iso.hom_inv_id_assoc, hp1]
