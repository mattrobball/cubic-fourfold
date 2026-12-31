module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.is_moving_euler_correction

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The restricted moving Euler correction is given by an equivariant bundle presentation with
terms in degrees minus one and zero only, whose two moving weight Euler caps have the prescribed
ratio. -/
theorem restrictedMovingEulerCorrection_iff {k : Type u} [Field k] (r : ℕ) {S : Scheme.{u}}
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (OnBase F))
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (X : AffineEquivariantDMStack k r)
    (π : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X (OnBase F).X)
    (y x : LocalizedEquivariantChow X) :
    RestrictedMovingEulerCorrection r F hF E desc X π y x ↔
      ∃ V : EquivariantVectorBundlePresentation
          (hDerivedProd := smallEtaleHasDerivedCategory _)
          (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
          (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
          (groupSchemeActionProduct_isDeligneMumford
            (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
          (groupSchemeActionTriple_isDeligneMumford
            (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1) E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
          MovingWeightEulerRatio X F hF.1 π
            (V.complex.X (-1)) (V.quasicoherent (-1)) (V.lin (-1))
            (V.complex.X 0) (V.quasicoherent 0) (V.lin 0) y x := by
  rfl

end HodgeAtoms
