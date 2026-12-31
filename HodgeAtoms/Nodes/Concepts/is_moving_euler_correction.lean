module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Identify the moving part using a two-term equivariant resolution of the marked object. -/
@[blueprint "is_moving_euler_correction"]
def IsMovingEulerCorrection {k : Type u} [Field k] (r : ℕ) {S : Scheme.{u}}
    (F : FppfSliceStack S)
    (hF : IsDeligneMumford (OnBase F).X) (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    {desc : _}
    (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      E desc)
    (X : AffineEquivariantDMStack k r)
    (π : StackInGroupoids.Hom (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
      X.stack X.action).X (OnBase F).X)
    (y x : LocalizedEquivariantChow X) : Prop :=
  (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
  MovingWeightEulerRatio X F hF π
    (V.complex.X (-1)) (V.quasicoherent (-1)) (V.lin (-1))
    (V.complex.X 0) (V.quasicoherent 0) (V.lin 0) y x

end HodgeAtoms
