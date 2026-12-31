module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

namespace HodgeAtoms


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Behrend–Fantechi big fppf dual, obtained by derived pullback along `v`
and contravariant derived internal Hom into the big fppf structure sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex"]
def DmStackDualComplex
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site)) :
    letI := derived_monoidal_structure (FlatRing(site))
    (cT : MonoidalClosed (DerivedCategory.{1} Modules(FlatRing(site)))) →
    (DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))ᵒᵖ ⥤
      DerivedCategory.{1} Modules(FlatRing(site)) := by
  intro cT
  let R := EtaleRing(F, hF, hStk)
  let T := FlatRing(site)
  letI := derived_monoidal_structure T
  letI := cT
  exact (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
    (MonoidalClosed.internalHom.flip).obj (𝟙_ _)

end HodgeAtoms
