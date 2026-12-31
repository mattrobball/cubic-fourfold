module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.term_of_cohomology

/-!
# The absolute localization term, for the structure map of the component

The weight-zero obstruction morphism is written for the structure map of the component and the
identity of the base.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The absolute localization term, with the weight-zero obstruction morphism written for the
structure map of the component and a complex equal to the restricted one. -/
theorem exists_absoluteTerm_of_fixedMorphism {k : Type} [Field k] (r : ℕ)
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
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction G(k,r) F)
      (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF.1)
      ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l))
    (C : RelativeDmCotangentPresentation (OnBase F).toBase)
    (h :
      let φ₀ := fixedFullObstructionWeightZeroMorphism (f := X.toBase) (g := (OnBase F).toBase)
        (hX := hX) (hF := hF.1) (hS := hS) (hB := hS) i.left
        (𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
        (eqToIso (Over.w i) ≪≫ (Pseudofunctor.StrongTrans.rightUnitor (OnBase F).toBase).symm) A C φ
        (mkSplitTorusWeightSummandsObjData r F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K)
          desc)
      IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀) ∧
        Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)) :
    ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r F hF hX hS i A φ desc
      (trivialEquivariantDMStack F hF r) x :=
  exists_absoluteTerm_of_cohomology r F hF hX hS i A φ desc V hV C h.1 h.2

end HodgeAtoms
