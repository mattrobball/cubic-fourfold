module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.index_spectral
import Mathlib.CategoryTheory.Adjunction.Additive
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

/-- The sections of a character retract. Let `N` on `W` be a character retract
of the pullback of `K` along `p` for an operator `d₀`. Then the sections of `N`
on the curve `U` over `M` are a character retract of the sections of `K`, for
the operator induced by `d₀`. -/
theorem bigJFixed_sections_spectral {M U W Y : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hW : IsDeligneMumford W)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (p : StackInGroupoids.Hom W Y) (π : StackInGroupoids.Hom U M)
    (F : StackInGroupoids.Hom U W) (K : D[Y]) {N : D[W]}
    (R₀ : Retract N ((dmStackDerivedPullback p hY hW).obj K))
    (d₀ : (dmStackDerivedPullback p hY hW).obj K ⟶ (dmStackDerivedPullback p hY hW).obj K)
    (h : bigJFixed_spectral_retract d₀ R₀) :
    bigJFixed_spectral_retract
      ((R*(π,hM,hU)).map (((dmDerivedPullbackCompIso p F hY hW hU).app K).hom ≫
        (dmStackDerivedPullback F hW hU).map d₀ ≫
        ((dmDerivedPullbackCompIso p F hY hW hU).app K).inv))
      (((R₀.map (dmStackDerivedPullback F hW hU)).trans
        ((dmDerivedPullbackCompIso p F hY hW hU).app K).symm.retract).map (R*(π,hM,hU))) := by
  have adj : dmStackDerivedPullback π hM hU ⊣ R*(π,hM,hU) :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).derivedAdj
  have hL : (dmStackDerivedPullback π hM hU).Additive := dmStackDerivedPullback_additive π hM hU
  have hR : (R*(π,hM,hU)).Additive := adj.right_adjoint_additive
  have hF : (dmStackDerivedPullback F hW hU).Additive := dmStackDerivedPullback_additive F hW hU
  exact bigJFixed_spectral_map (R*(π,hM,hU)) _ _
    (bigJFixed_spectral_transport _ ((dmDerivedPullbackCompIso p F hY hW hU).app K) _
      (bigJFixed_spectral_map (dmStackDerivedPullback F hW hU) d₀ R₀ h))

end HodgeAtoms.Stack
