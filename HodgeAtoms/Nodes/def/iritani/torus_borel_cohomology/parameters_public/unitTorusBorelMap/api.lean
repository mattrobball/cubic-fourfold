module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- On a class `[v, z]`, the comparison of finite models keeps the single vector `v ()`. -/
@[blueprint "HodgeAtoms.unitTorusBorelMap_mk"]
theorem unitTorusBorelMap_mk (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] (n : ℕ)
    (v : TorusVectors Unit n) (z : Z) :
    letI := unitTorusAction Z
    (unitTorusBorelMap Z n).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v z) =
      TauCeti.BalancedProduct.mk ℂˣ (v ()) z :=
  (rfl)

/-- The comparison of finite models for the one-coordinate torus is a homeomorphism. -/
@[blueprint "HodgeAtoms.isIso_unitTorusBorelMap"]
theorem isIso_unitTorusBorelMap (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] (n : ℕ) :
    IsIso (unitTorusBorelMap Z n) := by
  letI := unitTorusAction Z
  have hc : Continuous (fun p : (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × Z =>
      (Quotient.mk (MulAction.orbitRel (Unit → ℂˣ) (TorusVectors Unit n × Z))
        ((fun _ => p.1 : TorusVectors Unit n), p.2))) :=
    continuous_quotient_mk'.comp
      ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd)
  let g : borelApproximation Z n ⟶ torusBorelApproximation Unit Z n :=
    TopCat.ofHom
      { toFun := Quotient.lift
          (fun p : (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × Z =>
            TauCeti.BalancedProduct.mk (Unit → ℂˣ) (E := TorusVectors Unit n)
              (fun _ => p.1) p.2) (by
            rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
            obtain rfl : t • b = a := congrArg Prod.fst ht
            obtain rfl : t • y' = y := congrArg Prod.snd ht
            have h := TauCeti.BalancedProduct.mk_smul_left (G := Unit → ℂˣ)
              (E := TorusVectors Unit n) (A := Z) (fun _ : Unit => t) (fun _ => b)
              ((fun _ : Unit => t) • y')
            rw [inv_smul_smul] at h
            exact h)
        continuous_toFun := Continuous.quotient_lift hc _ }
  refine ⟨⟨g, ?_, ?_⟩⟩
  · ext p
    induction p using TauCeti.BalancedProduct.ind with
    | h v z => rfl
  · ext p
    induction p using TauCeti.BalancedProduct.ind with
    | h v z => rfl

end HodgeAtoms
