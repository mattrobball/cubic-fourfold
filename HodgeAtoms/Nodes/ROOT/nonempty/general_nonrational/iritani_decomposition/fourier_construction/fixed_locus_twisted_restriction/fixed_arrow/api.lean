module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.Concepts.a33e322483824102c5c221fa

import all HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
import all HodgeAtoms.Nodes.Concepts.is_fixed_virtual_localization_term
import all HodgeAtoms.Nodes.Concepts.localized_restricted_weight_zero_cycle
import all HodgeAtoms.Nodes.Concepts.restricted_weight_zero_cycle
import all HodgeAtoms.Nodes.Concepts.is_weight_zero_virtual_cycle
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- Recover the ordinary fixed obstruction class before the moving Euler correction
from the absolute term of a coherent component contribution. -/
theorem bigJFixed_fixed_arrow {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {X : StackOver (Spec (CommRingCat.of k))} (hX : IsDeligneMumford X.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of k))))
    (i : StackOver.Hom (OnBase F) X) (A : RelativeDmCotangentPresentation X.toBase)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hS)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (G(k,r)).X
      hF.1 (trivialDmStackGroupAction G(k,r) F) ((dmStackDerivedPullback i.left hX hF.1).obj K)
      (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r))
    (hx : AbsoluteRestrictedVirtualLocalizationTerm r F hF hX hS i A φ desc
      (trivialEquivariantDMStack F hF r) x) :
    let S := Spec (CommRingCat.of k)
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let q : StackOver.Hom (OnBase F) base := StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl)
    let j : StackOver.Hom base base := 𝟙 base.toOver
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let G := trivialEquivariantDMStack F hF r
    ∃ (hB : SmoothAlgebraicStackOfDimension base 0)
      (cell : (i.left ≫ X.toBase : (OnBase F).X.toSchPseudofunctor ⟶ base.X.toSchPseudofunctor) ≅
        q.left ≫ j.left)
      (C : RelativeDmCotangentPresentation q.left)
      (W : SplitTorusWeightSummandsObjData r F hF.1
        ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
      (P : GlobalTwoTermPresentation (OnBase F).X hF.1 (W.summand 1)),
      let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hB.1)
        i.left j.left cell A C φ W
      ∃ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
        (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)),
        let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hB.1 C _ P φ₀ h₀ h₁
        ∃ (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness hF hB q E r₁ r₀)
          (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
            (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) d)
          (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
            (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) d'),
          RestrictedMovingEulerCorrection r F hF ((dmStackDerivedPullback i.left hX hF.1).obj K)
            desc G (trivialActionQuotientProjection T F d' hd').left
            (localizedHomogeneousChowClass G _ (trivialEquivariantChowLift r F hF hd _
              (behrendFantechiVirtualClass hF hB q E H))) x := by
  intro S base q j T G
  obtain ⟨hB, cell, π, ⟨d', hd', hπ⟩, y, ⟨r₁, r₀, z, ⟨C, W, P, d, hd, h₀, h₁, H, hz⟩,
    hy⟩, hm⟩ := hx
  refine ⟨hB, cell, C, W, P, h₀, h₁, r₁, r₀, H, d, hd, d', hd', ?_⟩
  have hp := eq_of_heq hπ
  have he := eq_of_heq hy
  subst π y z
  exact hm

end HodgeAtoms
