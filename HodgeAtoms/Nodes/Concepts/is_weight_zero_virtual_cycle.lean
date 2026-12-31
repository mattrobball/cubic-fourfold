module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {r : ℕ}

set_option quotPrecheck false in
local notation "OverStack" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OverStack F))
    {X Y B : StackOver (Spec (CommRingCat.of k))} (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    {b : ℤ} (hB : SmoothAlgebraicStackOfDimension B b)
    (i : StackOver.Hom (OverStack F) X) (j : StackOver.Hom B Y)
    (p : StackOver.Hom X Y) (q : StackOver.Hom (OverStack F) B)
    (cell : (i.left ≫ p.left : (OverStack F).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      q.left ≫ j.left)
    (A : RelativeDmCotangentPresentation p.left) (C : RelativeDmCotangentPresentation q.left)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hY)
    {desc : _}
    (W : SplitTorusWeightSummandsObjData r F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
    (P : GlobalTwoTermPresentation (OverStack F).X hF.1 (W.summand 1))


set_option cleanup.letToHave false in
/-- Characterize the fixed cycle by its full weight-zero morphism and cone. -/
@[blueprint "is_weight_zero_virtual_cycle"]
def IsWeightZeroVirtualCycle (r₁ r₀ : ℕ)
    (y : EquivariantChowGroup
      (⟨F, trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val,
        hF⟩ : AffineEquivariantDMStack k r) (b + (r₀ : ℤ) - r₁)) : Prop :=
  ∃ (d : _) (hd : IsTorsorQuotientCoconeEvaluation
    (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
    (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    (𝟙 _) d),
  let cycle := fixedWeightVirtualClass F hF hX hY hB i j p q cell A C φ W P r₁ r₀ hd
  ∃ h₀ h₁ H, y = cycle h₀ h₁ H

end HodgeAtoms
