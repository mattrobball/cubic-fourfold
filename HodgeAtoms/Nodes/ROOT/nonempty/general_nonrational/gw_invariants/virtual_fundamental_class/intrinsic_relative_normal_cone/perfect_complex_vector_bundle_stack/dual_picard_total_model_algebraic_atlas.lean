module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_algebraic_atlas_chart
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.smooth_atlas_from_family

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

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

/-- The slice extension of a groupoid-valued fppf stack `G` on the slice whose total category
models the dual Picard stack of a perfect complex of amplitude `[-1,0]` has a smooth atlas. -/
@[blueprint "dual_picard_total_model_algebraic_atlas"]
theorem dualPicardTotalModelAlgebraicAtlas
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
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hStack : G.IsStack (Scheme.fppfTopology.over S))
    (π : G ⟶ F)
    (e : G.CoGrothendieck ≌ (dmStackDualPicard F hF hStk site hDM v E).CoGrothendieck)
    (hProj : Nonempty
      (e.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π)) :
    Nonempty (SmoothAtlas (StackOver.ofSlice G hG hStack).X.toSchPseudofunctor) := by
  obtain ⟨ι, V, vc, hvc, hsurj, hpres⟩ := hE
  refine smoothAtlas_from_local_fiber_atlases hDM.isAlgebraicStack V vc hvc hsurj
    (StackOver.ofSliceMap hG hF hStack hStk π).left (fun i => ?_)
  exact Classical.choice
    (dualPicardTotalModelAlgebraicAtlasChart F hF hStk site hDM v hv E
      ⟨ι, V, vc, hvc, hsurj, hpres⟩ G hG hStack π e hProj (vc i) (hpres i)).nonempty_smoothAtlas

end HodgeAtoms
