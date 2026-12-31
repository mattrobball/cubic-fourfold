module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.Concepts.fixed_full_obstruction_weight_zero_morphism_public.fixedFullObstructionWeightZeroMorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData

@[expose] public noncomputable section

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
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Behrend–Fantechi class of the zero-weight obstruction
morphism, lifted along the trivial action on the fixed stack. -/
@[blueprint "fixed_weight_virtual_class"]
def fixedWeightVirtualClass (r₁ r₀ : ℕ)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) d) :
    let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hY) (hB := hB.1)
      i.left j.left cell A C φ W
    ∀ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
      (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)),
      let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hB.1 C _ P φ₀ h₀ h₁
      BehrendFantechiConeWitness hF hB q E r₁ r₀ →
        EquivariantChowGroup
          (⟨F, trivialCoherentAction (yonedaGrp.obj
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val, hF⟩ :
            AffineEquivariantDMStack k r) (b + (r₀ : ℤ) - r₁) := by
  intro φ₀ h₀ h₁ E H
  exact trivialEquivariantChowLift r F hF hd _ (behrendFantechiVirtualClass hF hB q E H)

end HodgeAtoms
