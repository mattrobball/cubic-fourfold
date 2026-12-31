module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_presentation

/-!
# The moving part of a complex equal to an equivariantly presented one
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

/-- If `K` has an equivariant two-term presentation by vector bundles and `K' = K`, then the moving
part of `K'` has a two-term presentation whose descent isomorphism is that of `K`. -/
theorem exists_movingTwoTermPresentation_of_eq {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, 1)).X
      hF.1 (trivialDmStackGroupAction Spl(k, 1) F) K
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (V : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction Spl(k, 1) F)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase F) hF.1) K desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l))
    {K' : DerivedCategory (DifferentialStackModules (OnBase F).X)} (h : K' = K) :
    ∃ R : MovingTwoTermPresentation F hF K', h ▸ R.descent.descentIso = desc.descentIso := by
  subst h
  obtain ⟨R, hR⟩ := exists_movingTwoTermPresentation F hF _ desc V hV
  exact ⟨R, congrArg (fun d => d.descentIso) hR⟩

end HodgeAtoms
