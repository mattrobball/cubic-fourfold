module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.Concepts.moving_weight_bundle_presentation
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import TauCeti.CategoryTheory.Comma.Over
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.movingWeightBundle_topChernCap_isUnit_of_surj
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "GTor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

variable {k : Type u} [Field k] {r : ℕ} (F : FppfSliceStack (Spec (CommRingCat.of k)))
  (hF : IsSeparatedDMFiniteType (OnBase F))

/-- A separated finite-type Deligne–Mumford stack with the trivial action of the split torus. -/
def trivialEquivariantDMStack (r : ℕ) : AffineEquivariantDMStack k r :=
  ⟨F, trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val, hF⟩

variable {H : DifferentialStackModules (OnBase F).X}
  {hH : (SheafOfModules.isQuasicoherent
    (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H}
  {lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
    (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
    (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
    (groupSchemeActionProduct_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
    (groupSchemeActionTriple_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
    H}
  (N : MovingWeightBundlePresentation r F hF.1 H hH lin)

variable {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
  (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) desc)

/-- The bundle on the trivial-action quotient presented by moving weight pieces. -/
@[no_expose] def movingBundleOnTrivialQuotient :
    StackFiniteLocallyFreeModule (stackActionQuotient (GTor k r) F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val)).X :=
  movingWeightBundle (trivialEquivariantDMStack F hF r)
    (trivialActionQuotientProjection (GTor k r) F desc hdesc).left N.characters N.bundle

/-- The rank of the bundle is the sum of the ranks of its pieces. -/
theorem movingBundleOnTrivialQuotient_rank :
    ∀ x, ∀ t : x.base, ((movingBundleOnTrivialQuotient F hF N hdesc).pullback x).rank t =
      (N.characters.attach.map N.rank).sum := by
  intro x t
  show ((movingWeightBundle (trivialEquivariantDMStack F hF r)
    (trivialActionQuotientProjection (GTor k r) F desc hdesc).left N.characters
    N.bundle).pullback x).rank t = (N.characters.attach.map N.rank).sum
  exact movingWeightBundle_rank (trivialEquivariantDMStack F hF r)
    (trivialActionQuotientProjection (GTor k r) F desc hdesc).left N.characters N.bundle
    N.rank N.hasRank x t

/-- The top Chern cap of the moving bundle is invertible after character localization. -/
theorem movingBundle_topChernCap_isUnit :
    IsUnit (localizedEquivariantChernCap (trivialEquivariantDMStack F hF r)
      (movingBundleOnTrivialQuotient F hF N hdesc) (N.characters.attach.map N.rank).sum) := by
  exact HodgeAtoms.Stack.movingWeightBundle_topChernCap_isUnit_of_surj F hF hdesc
    N.characters (fun χ hχ h0 => N.moving (h0 ▸ hχ)) N.bundle N.rank N.hasRank
    (fun Y hY n => HodgeAtoms.Stack.projProductHyperplanePullbackSurj_holds Y hY n)

end HodgeAtoms

