module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular AlgebraicGeometry
open scoped TensorProduct
open scoped ContDiff Manifold

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear

/- The hyperplane powers `P^a` of a smooth cubic fourfold, for `a` up to 4, are nonzero in rational
singular cohomology. `P^0 = 1` and `P^{a+1} = P^a ∪ P`, where `P` is the rational hyperplane class. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero"]
theorem hyperplane_powers_nonzero
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let R := ModuleCat.of ℚ ℚ
    let H (k : ℕ) := T.singularCohomology R ℚ R k
    let p : H 2 :=
      (HodgeAtoms.integralCoefficientMap T 2).hom
        ((HodgeAtoms.cochainModelComparison ℤ T 2).hom h)
    let pow : (a : ℕ) → H (2 * a) := (HodgeAtoms.singularCohomologyCupPower T p).1
    ∀ a, a ≤ 4 → pow a ≠ 0 := by
  intro Y _ _ L _ T _ R _ p pow a ha hzero
  have : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  have : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : ConnectedSpace Y.left := inferInstance
  let H' : ℕ → Type := fun n ↦ T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
  let c22 : H' 4 := T.singularCup ℚ (λ_ R).inv (λ_ R).hom 2 2 4 rfl p p
  let c : H' 8 := T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 4 8 rfl c22 c22
  have key : HodgeAtoms.rationalIntegration 4 Y
      (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 8
        ((HodgeAtoms.cochainModelComparison ℚ T 8).inv c)) = (3 : ℚ) :=
    hyperplane_powers_intersection_number F hF hhom hSmooth
  have hcup := (HodgeAtoms.singularCohomologyCupAlgebra T ℚ).1
  have hof : DirectSum.of H' (2 * a) (pow a) = DirectSum.of H' 2 p ^ a :=
    (HodgeAtoms.singularCohomologyCupPower T p).2.2.2.1 a
  have h22 : DirectSum.of H' 2 p * DirectSum.of H' 2 p = DirectSum.of H' 4 c22 := hcup 2 2 p p
  have h44 : DirectSum.of H' 4 c22 * DirectSum.of H' 4 c22 = DirectSum.of H' 8 c :=
    hcup 4 4 c22 c22
  have h8 : DirectSum.of H' 8 c = DirectSum.of H' 2 p ^ 4 := by
    rw [← h44, ← h22]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hpa : DirectSum.of H' 2 p ^ a = 0 := by
    rw [← hof, hzero, map_zero]
  have hc : c = 0 := by
    apply DirectSum.of_injective (β := H') 8
    rw [h8, map_zero]
    exact pow_eq_zero_of_le ha hpa
  rw [hc] at key
  simp at key

end
