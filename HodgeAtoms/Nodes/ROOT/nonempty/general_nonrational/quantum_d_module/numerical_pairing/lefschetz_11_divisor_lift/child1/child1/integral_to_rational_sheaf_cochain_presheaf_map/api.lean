module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map_exists

public section

open CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- Unfolding equation for the chosen coefficient-extension map. -/
@[blueprint "HodgeAtoms.integralToRationalSheafCochainPresheafMap_def"]
theorem integralToRationalSheafCochainPresheafMap_def (X : TopCat.{0}) :
    integralToRationalSheafCochainPresheafMap X =
      Classical.choose (integralToRationalSheafCochainPresheafMap_exists ℤ ℚ (Int.castRingHom ℚ) X) := by
  rfl

/-- Degreewise coefficient extension acts on each singular simplex by casting its integral
cochain value to `ℚ`. -/
@[blueprint "HodgeAtoms.integralToRationalSheafCochainPresheafMap_spec"]
theorem integralToRationalSheafCochainPresheafMap_spec (X : TopCat.{0})
    (n : ℕ) (U : (Opens X)ᵒᵖ)
    (f : ((AlgebraicTopology.Singular.openSingularChainComplexFunctor ℤ X).obj
      U.unop).X n ⟶ ModuleCat.of ℤ ℤ)
    (σ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).ιChainComplex
          (R := ModuleCat.of ℚ ℚ) σ ≫
        ModuleCat.ofHom
          ((((integralToRationalSheafCochainPresheafMap X).f n).app U).hom f.hom :
            AlgebraicTopology.Singular.OpenCochains ℚ X U n)).hom 1) =
      (Int.castRingHom ℚ)
        (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) σ ≫ f).hom 1) := by
  simpa [integralToRationalSheafCochainPresheafMap] using
    (Classical.choose_spec (integralToRationalSheafCochainPresheafMap_exists ℤ ℚ (Int.castRingHom ℚ) X)).1 n U f σ

end HodgeAtoms
