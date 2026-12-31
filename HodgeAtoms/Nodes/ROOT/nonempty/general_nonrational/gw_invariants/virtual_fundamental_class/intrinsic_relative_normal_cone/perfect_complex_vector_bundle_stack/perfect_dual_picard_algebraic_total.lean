module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_algebraic

@[expose] public noncomputable section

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

set_option maxHeartbeats 1000000 in
/-- The Grothendieck total category of the Picard stack of the derived dual of a
perfect complex of amplitude `[-1,0]` has an algebraic stack model over the source. -/
@[blueprint "perfect_dual_picard_algebraic_total"]
theorem perfectDualPicardAlgebraicTotal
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
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E) :
    let P := dmStackDualPicard F hF hStk site hDM v E
    ∃ (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
      (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
      (hStack : G.IsStack (Scheme.fppfTopology.over S))
      (π : G ⟶ F)
      (e : G.CoGrothendieck ≌ P.CoGrothendieck),
      Nonempty
        (e.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ≅
          Pseudofunctor.CoGrothendieck.map π) ∧
        IsAlgebraicStack (StackOver.ofSlice G hG hStack).X := by
  obtain ⟨G, hG, hStack, π, e, hProj⟩ :=
    dualPicardTotalModel F hF hStk site hDM v E hE
  have hAlg : IsAlgebraicStack (StackOver.ofSlice G hG hStack).X :=
    dualPicardTotalModelAlgebraic F hF hStk site hDM v hv E hE G hG hStack π e hProj
  exact ⟨G, hG, hStack, π, e, hProj, hAlg⟩

end HodgeAtoms
