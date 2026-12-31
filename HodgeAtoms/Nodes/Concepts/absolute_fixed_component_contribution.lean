module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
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
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- Compute a fixed contribution from the given absolute obstruction arrow and
the descent of its source on the ambient action groupoid. -/
@[blueprint "absolute_fixed_component_contribution"]
def AbsoluteFixedComponentContribution {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {M : StackOver (Spec (CommRingCat.of k))} (i : StackOver.Hom (OnBase F) M)
    (hM : IsDeligneMumford M.X) (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of k))))
    (act : DmStackGroupAction (G := (T(k,r)).X) M.X M.toBase)
    (hTM : IsDeligneMumford (groupSchemeActionProduct (T(k,r)).X M).X)
    (A : RelativeDmCotangentPresentation M.toBase)
    {K : DerivedCategory (DifferentialStackModules M.X)} (φ : K ⟶ A.cotangentObject hM hS)
    (δ : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor (T(k,r)).X M) hM hTM).obj K ≅
      (dmStackDerivedPullback act.smul hM hTM).obj K)
    (X' : AffineEquivariantDMStack k r) (x : LocalizedEquivariantChow X') : Prop := by
  let S := Spec (CommRingCat.of k)
  let Z := OnBase F
  let G := splitTorusOver S (ULift.{0} (Fin r))
  let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
  let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
  let actF := trivialDmStackGroupAction G F
  let proj := groupSchemeActionProjectionPseudofunctor (T(k,r)).X M
  let projF := groupSchemeActionProjectionPseudofunctor G.X Z
  let coord := schemeStackMap (splitTorusOverSpecIso k (ULift (Fin r))).hom.hom.hom.left
  exact ∃ desc : EquivariantActionGroupoidDescent S G.X hF.1 actF ((dmStackDerivedPullback i.left hM hF.1).obj K)
      hGZ (smallEtaleHasDerivedCategory _) hGGZ (smallEtaleHasDerivedCategory _),
    IsRestrictedActionGroupoidIso i.left coord (actFst (G := (T(k,r)).X) M.toBase) (actFst (G := G.X) Z.toBase)
      proj act.smul projF actF.smul hM hF.1 hTM hGZ K δ desc.descentIso ∧
    AbsoluteRestrictedVirtualLocalizationTerm r F hF hM hS i A φ desc X' x

end HodgeAtoms
