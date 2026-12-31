module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_resolution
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

/-- Promote the cohomological calculation through the prescribed descent. -/
theorem bigJFixed_moving_of_weights
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hX : IsDeligneMumford (OnBase X).X)
    (A_coh : CoherentGroupPresheafAction (yonedaGrp.obj (T(ℂ,1))) X.val)
    (actStrict : StrictSliceGroupAction (T(ℂ,1)) X.val)
    (act : DmStackGroupAction (G := (T(ℂ,1)).X) (OnBase X).X (OnBase X).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X)
    (α : (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val).action ⟶ A_coh.action)
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)}
    (δ : _)
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (hv : ∀ u : StackOver.Hom (OnBase F) (OnBase X),
      Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
        ((dmStackDerivedPullback u.left hX hF.1).obj K)))
    (he : bigJFixedMovingData 1 F hF X hX A_coh actStrict act hTX α (K := K) δ
      (bigJFixedWeightGeometry F hF D i V χ f)) :
    bigJFixedMovingData 1 F hF X hX A_coh actStrict act hTX α (K := K) δ
      (bigJFixedMovingPresentation F hF D i V χ f) := by
  unfold bigJFixedMovingData at he ⊢
  exact fun θ hθ desc hdesc => bigJFixed_weight_resolution F hF D i V χ f _ desc (hv (coherentActionUnderlyingMap T(ℂ,1) F
    (trivialCoherentAction (yonedaGrp.obj T(ℂ,1)) F.val) X A_coh α)) (he θ hθ desc hdesc)

end HodgeAtoms
