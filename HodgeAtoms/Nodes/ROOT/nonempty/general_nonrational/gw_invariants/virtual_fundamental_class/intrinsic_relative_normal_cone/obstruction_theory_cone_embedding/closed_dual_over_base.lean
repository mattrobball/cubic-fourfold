module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_total_full_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.closed_image_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_image_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

open TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map forget)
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

set_option backward.isDefEq.respectTransparency false in

/-- A map presenting the derived dual of an obstruction theory is a closed
immersion over an arbitrary base scheme. -/
theorem dualPicardMap_closed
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
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1)]
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1)]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (A : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hA : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM A)
    (B : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hBle : ∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj B))
    (hBqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf EtaleRing(F, hF, hStk))
      ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj B))
    (f : A ⟶ B)
    (h0 : IsIso ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) 0).map f))
    (hm1 : Epi ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-1)).map f))
    (α : dmStackDualPicard F hF hStk site hDM v B ⟶ dmStackDualPicard F hF hStk site hDM v A)
    (ha : IsDerivedDualPicardMap F hF hStk site hDM v A B f α)
    {N V : StackInGroupoids.{0}}
    (n : N.toSchPseudofunctor.CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hDM v B).CoGrothendieck)
    (w : V.toSchPseudofunctor.CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hDM v A).CoGrothendieck)
    (_hn : Nonempty (n.functor ⋙ forget (dmStackDualPicard F hF hStk site hDM v B) ⋙
      AsSmall.down ⋙ forget F ⋙ Over.forget S ≅ forget N.toSchPseudofunctor))
    (hw : Nonempty (w.functor ⋙ forget (dmStackDualPicard F hF hStk site hDM v A) ⋙
      AsSmall.down ⋙ forget F ⋙ Over.forget S ≅ forget V.toSchPseudofunctor))
    (g : StackInGroupoids.Hom N V)
    (hg : Nonempty (n.functor ⋙ map α ≅ map g ⋙ w.functor)) :
    Stack.IsClosedImmersion (X := N) (Y := V) g := by
  have ha' := (isDerivedDualPicardMap_iff (F := F) (hF := hF) (hStk := hStk)
    (site := site) (hX := hDM) (v := v) (E := A) (L := B) f α).mp ha
  dsimp only at ha'
  rcases ha' with ⟨maps, chain, hG, hheq⟩
  obtain ⟨_, hfull, hfaith, _⟩ := dualPicardCriterionTotalFullFaithful
    F hF hStk site hDM v A hA B hBle f h0 hm1 _ _ rfl maps chain hG α hheq
  obtain ⟨e⟩ := hg
  have hf : (map g).Full := Functor.Full.of_comp_faithful_iso e.symm
  have hi : (map g).Faithful := Functor.Faithful.of_comp_iso e.symm
  let q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  refine closed_image_of_total_presentation g (fun b =>
    ⟨component_full_of_coGrothendieck_map_full g hf b.as,
     component_faithful_of_coGrothendieck_map_faithful g hi b.as⟩) α
    (dmStackDualPicard_isGroupoid F hF hStk site hDM v A)
    (q ⋙ forget F ⋙ Over.forget S) ?_ n.functor w.functor e hw.some ?_
  · intro U
    let _ : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    have : q.IsEquivalence := AsSmall.equiv.isEquivalence_inverse
    have hsite := (flatSlice_ringedSchemeSite F site (q.obj U)).1
    have hp := Functor.isEquivalence_trans (Over.post (X := U) q)
      (Over.post (forget F) ⋙ Over.iteratedSliceForward (q.obj U).base)
    exact hp.essSurj
  · exact dualPicard_image_closed F hF hStk site hDM v A hA B hBle hBqc f h0 hm1
      _ _ rfl maps chain hG α hheq

end HodgeAtoms
