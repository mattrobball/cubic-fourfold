module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_homogeneous_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_first_projection

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped DirectSum
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- Over a locally Noetherian base scheme, with the Deligne–Mumford stack locally
of finite type over it and `v` the canonical ringed-topos morphism, a closed
substack of the vector-bundle stack of a perfect complex of amplitude `[-1,0]`
that is invariant under the Picard scalar action is étale-locally cut out by a
homogeneous ideal in a cone-stack presentation. -/
@[blueprint "dual_picard_invariant_substack_homogeneous_presentation"]
theorem dualPicardInvariantSubstackHomogeneousPresentation
    {Base : Scheme.{0}}
    [IsLocallyNoetherian Base]
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (StackOver.ofSlice F hF hStk))
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v)
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    {Ecal : StackInGroupoids.{0}}
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hX v E).CoGrothendieck)
    (hScalar :
      let Fl := SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))
      let K := (DmStackDualComplex F hF hStk site hX v (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op E)
      let Krep : CochainComplex Fl ℤ := (DerivedCategory.Q (C := Fl)).objPreimage K
      let trunc := (goodTruncationArrow Fl).obj Krep
      ComparesDerivedPicardScalarAction F hF hStk site trunc
        (V := Ecal) (π := π) action (dmStackDualPicard F hF hStk site hX v E)
        (dmStackDualPicardZero F hF hStk site hX v E) model)
    (D : ClosedSubstack Ecal)
    (hD : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (c : T.as.unop.presheaf.obj (op ⊤))
      (x : Ecal.toSchPseudofunctor.obj T),
      D.objects.prop T x → D.objects.prop T ((action.m T.as.unop c).obj x)) :
    HasHomogeneousConePresentation (X := StackOver.ofSlice F hF hStk) π action D := by
  obtain ⟨U, u, huEt, huSurj, pres, sU, hsU, cone, h, hh, hh_over, hh_charts, atlas, hatlas⟩ :=
    dualPicardChartPresentation F hF hStk site hX finiteX v hv E hE π action model hScalar
  obtain ⟨J_hom, J, hJcompat, hJchart, hJcart⟩ :=
    dualPicardHomogeneousIdealOfPresentation (hh := hh) (hh_over := hh_over) (hh_charts := hh_charts) action hatlas D hD
  obtain ⟨⟨eProj, mProj⟩, hOver, hmOver, hunit, hzero, hmul, hres⟩ :=
    action.existsPullbackFirstProjections u (HodgeAtoms.schemeStackMap sU) hsU
  refine ⟨U, u, huEt, huSurj, pres, sU, hsU, cone, h, hh, hh_over, hh_charts,
    action.pullback u (HodgeAtoms.schemeStackMap sU) hsU, atlas, J_hom, J,
    ⟨eProj, mProj, hOver, hmOver, hunit, hzero, hmul, hres⟩,
    hatlas, hJcompat, hJchart, hJcart⟩

end HodgeAtoms
