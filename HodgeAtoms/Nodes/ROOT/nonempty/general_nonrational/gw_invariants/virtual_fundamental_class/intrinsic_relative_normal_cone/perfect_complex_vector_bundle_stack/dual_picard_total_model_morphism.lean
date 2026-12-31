module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_of_fibred_functor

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

/-- Step of `dual_picard_total_model`: the morphism to the base stack and the
over-total-category compatibility, from the total-category equivalence over the
base. -/
@[blueprint "dual_picard_total_model_morphism"]
theorem dualPicardTotalModelMorphism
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
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (e : G.CoGrothendieck ≌ (dmStackDualPicard F hF hStk site hDM v E).CoGrothendieck)
    (hover : e.functor ⋙ (Pseudofunctor.CoGrothendieck.forget
        (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F) =
        Pseudofunctor.CoGrothendieck.forget G) :
    ∃ (π : G ⟶ F),
      Nonempty (e.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π) := by
  obtain ⟨π, hπ, -⟩ := strongTrans_of_fibredFunctor hF
    (e.functor ⋙ Pseudofunctor.CoGrothendieck.forget
      (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down)
    (eqToIso hover)
  exact ⟨π, ⟨hπ.symm⟩⟩

end HodgeAtoms
