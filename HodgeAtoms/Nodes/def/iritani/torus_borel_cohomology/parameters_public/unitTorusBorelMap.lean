module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusAction

public noncomputable section

open CategoryTheory

namespace HodgeAtoms


/-- The map `[v, z] ↦ [v (), z]` from the finite Borel model of the one-coordinate torus to the
finite Borel model of `ℂˣ`. -/
def unitTorusBorelMap (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] (n : ℕ) :
    letI := unitTorusAction Z
    torusBorelApproximation Unit Z n ⟶ borelApproximation Z n :=
  letI := unitTorusAction Z
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors Unit n × Z => TauCeti.BalancedProduct.mk ℂˣ (p.1 ()) p.2) (by
          rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
          obtain rfl : t • b = a := congrArg Prod.fst ht
          obtain rfl : t () • y' = y := congrArg Prod.snd ht
          change TauCeti.BalancedProduct.mk ℂˣ (t () • b ()) (t () • y') =
            TauCeti.BalancedProduct.mk ℂˣ (b ()) y'
          rw [TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp
          (((continuous_apply ()).comp continuous_fst).prodMk continuous_snd)) _ }


section



end





end HodgeAtoms
