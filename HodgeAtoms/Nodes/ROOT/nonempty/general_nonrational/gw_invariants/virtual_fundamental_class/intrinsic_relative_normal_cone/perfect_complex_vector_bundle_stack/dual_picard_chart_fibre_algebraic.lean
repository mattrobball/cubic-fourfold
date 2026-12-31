module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_algebraic_atlas_chart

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

/-- Over a chart of the Deligne–Mumford stack on which the perfect complex of amplitude
`[-1,0]` has a two-term presentation, the 2-fibre product of the slice extension of a
groupoid-valued fppf stack `G` whose total category models the dual Picard stack with the
chart over the base stack is an algebraic stack. -/
@[blueprint "dual_picard_chart_fibre_algebraic"]
theorem dualPicardChartFibreAlgebraic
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
    (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hStack : G.IsStack (Scheme.fppfTopology.over S))
    (π : G ⟶ F)
    (e : G.CoGrothendieck ≌ (dmStackDualPicard F hF hStk site hDM v E).CoGrothendieck)
    (hProj : Nonempty
      (e.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π))
    (ι : Type 0) (V : ι → Scheme.{0})
    (vc : ∀ i, TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack (V i))
      (StackOver.ofSlice F hF hStk).X)
    (hvEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (vc i))
    (hvJoint : ∀ (T : Scheme.{0})
      (t : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack T)
        (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (i : ι) (R : SpaceRep (vc i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hpres : ∀ i, HasLocalPresentation hDM E (vc i)) :
    ∀ i, IsAlgebraicStack (twoFibreProductStack
      (StackOver.ofSliceMap hG hF hStack hStk π).left (vc i)) := by
  intro i
  exact dualPicardTotalModelAlgebraicAtlasChart F hF hStk site hDM v hv E
    ⟨ι, V, vc, hvEtale, hvJoint, hpres⟩ G hG hStack π e hProj (vc i) (hpres i)

end HodgeAtoms
