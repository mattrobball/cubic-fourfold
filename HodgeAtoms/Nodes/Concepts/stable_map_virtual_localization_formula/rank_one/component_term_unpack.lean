module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.full_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_class
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_arrow
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.euler_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_arrow_restriction

/-!
# Unpacking the fixed obstruction arrow of a component
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The conclusion of `bigJFixed_fixed_arrow`, with the base stack, its structure map, the
identity cell and the full fixed morphism written out instead of let-bound. -/
theorem bigJFixed_fixed_arrow_unpacked {k : Type} [Field k] (r : ℕ)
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
    ∃ (hB : SmoothAlgebraicStackOfDimension (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))) 0)
      (cell : (i.left ≫ X.toBase : (OnBase F).X.toSchPseudofunctor ⟶ (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))).X.toSchPseudofunctor) ≅
        (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))).left ≫ (𝟙 (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))).toOver : StackOver.Hom (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))).left)
      (C : RelativeDmCotangentPresentation (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))).left)
      (W : SplitTorusWeightSummandsObjData r F hF.1
        ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
      (P : GlobalTwoTermPresentation (OnBase F).X hF.1 (W.summand 1)),
      ∃ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hB.1) i.left (𝟙 (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))).toOver : StackOver.Hom (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))).left cell A C φ W)))
        (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hB.1) i.left (𝟙 (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))).toOver : StackOver.Hom (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))).left cell A C φ W))),
        ∃ (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness hF hB (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))) (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hB.1 C _ P (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hB.1) i.left (𝟙 (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))).toOver : StackOver.Hom (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))).left cell A C φ W) h₀ h₁) r₁ r₀)
          (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
            (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) (𝟙 _) d)
          (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
            (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) (𝟙 _) d'),
          RestrictedMovingEulerCorrection r F hF ((dmStackDerivedPullback i.left hX hF.1).obj K)
            desc (trivialEquivariantDMStack F hF r) (trivialActionQuotientProjection (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F d' hd').left
            (localizedHomogeneousChowClass (trivialEquivariantDMStack F hF r) _ (trivialEquivariantChowLift r F hF hd _
              (behrendFantechiVirtualClass hF hB (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))) (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hB.1 C _ P (fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hB.1) i.left (𝟙 (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))).toOver : StackOver.Hom (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))) (⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))).left cell A C φ W) h₀ h₁) H))) x :=
  bigJFixed_fixed_arrow r F hF hX hS i A φ desc x hx

end HodgeAtoms
