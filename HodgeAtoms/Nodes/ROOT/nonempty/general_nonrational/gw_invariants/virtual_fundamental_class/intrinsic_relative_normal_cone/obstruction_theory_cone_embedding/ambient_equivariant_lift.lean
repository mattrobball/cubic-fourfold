module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.obstructionConeEmbeddingData
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import Mathlib.Analysis.Complex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_equivariant_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_dual_reindex

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

theorem ambientEquivariantLift_reindex
    {N V C D E G I J : Type*} [Category* N] [Category* V] [Category* C] [Category* D]
    [Category* E] [Category* G] [Category* I] [Category* J]
    (a : N ⥤ I) (i : I ⥤ C) (b : V ⥤ J) (j : J ⥤ D)
    (m : N ⥤ V) (r : C ⥤ E) (t : D ⥤ G)
    (f : C ⥤ D) (g : E ⥤ G) (B : V ⥤ G)
    (h : (a ⋙ i) ⋙ f ≅ m ⋙ (b ⋙ j)) (k : f ⋙ t ≅ r ⋙ g) (l : b ⋙ j ⋙ t ≅ B) :
    Nonempty ((a ⋙ i ⋙ r) ⋙ g ≅ m ⋙ B) := by
  exact ⟨Functor.isoWhiskerRight (Functor.associator a i r).symm g ≪≫
    Functor.associator (a ⋙ i) r g ≪≫ Functor.isoWhiskerLeft (a ⋙ i) k.symm ≪≫
    (Functor.associator (a ⋙ i) f t).symm ≪≫ Functor.isoWhiskerRight h t ≪≫
    Functor.associator m (b ⋙ j) t ≪≫ Functor.isoWhiskerLeft m (Functor.associator b j t ≪≫ l)⟩

theorem ambientEquivariantLift_transport
    {Base : Scheme.{0}} {X V : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {πV : StackInGroupoids.Hom V X}
    (B : Cones.PointedContractingA1Action X V πV p)
    (n n' : Σ Z : StackInGroupoids.{0}, StackInGroupoids.Hom Z X)
    (e : n = n') (h : n.1 = n'.1)
    (A : Cones.PointedContractingA1Action X n'.1 n'.2 p)
    {C D : Type*} [Category* C] [Category* D]
    (a : n.1.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (a' : n'.1.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (ha : (h ▸ a : n'.1.toSchPseudofunctor.CoGrothendieck ⥤ C) = a')
    (g : C ⥤ D) (b : V.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (m : Cones.EquivariantMorphism A B)
    (hm : a' ⋙ g ≅ Pseudofunctor.CoGrothendieck.map m.φ ⋙ b) :
    ∃ m' : Cones.EquivariantMorphism
      (cast (congrArg (fun z => Cones.PointedContractingA1Action X z.1 z.2 p) e.symm) A) B,
      Nonempty (a ⋙ g ≅ Pseudofunctor.CoGrothendieck.map m'.φ ⋙ b) := by
  subst n
  change a = a' at ha
  subst a'
  exact ⟨m, ⟨hm⟩⟩

theorem ambientEquivariantLift_flat {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (D : IntrinsicConeDescentSiteData F hF hStk site)
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X}
    {πV : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X}
    (A : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X N πN (StackOver.ofSlice F hF hStk).toBase)
    (B : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V πV (StackOver.ofSlice F hF hStk).toBase) :
    let X := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let bc := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ D.eSite.inverse
    ∀ (P Q : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1,2})
      (LP : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P)
      (LQ : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Q)
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (D.eSite.functor.op.toPseudofunctor.comp P)).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (D.eSite.functor.op.toPseudofunctor.comp Q)).CoGrothendieck)
      (target : V.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck),
      comparesIntrinsicConeScalarAction A
        (linearPicard_siteEquivalence D.eSite D.hSite ⟨_, D.hR⟩ (FlatRing(site)) D.rSite P LP).choose bc a →
      comparesIntrinsicConeScalarAction B
        (linearPicard_siteEquivalence D.eSite D.hSite ⟨_, D.hR⟩ (FlatRing(site)) D.rSite Q LQ).choose bc b →
      (b.functor ⋙ totalStackComparison (X := X) (D.eSite.functor.op.toPseudofunctor.comp Q) ⋙
        coGrothendieckPrecomp D.eSite.functor Q ≅ target) →
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      PicardStackScalarCompatibility LP LQ M →
      ∃ m : Cones.EquivariantMorphism A B,
        Nonempty ((a.functor ⋙ totalStackComparison (X := X) (D.eSite.functor.op.toPseudofunctor.comp P) ⋙
          coGrothendieckPrecomp D.eSite.functor P) ⋙ Pseudofunctor.CoGrothendieck.map M.toStrongTrans ≅
          Pseudofunctor.CoGrothendieck.map m.φ ⋙ target) := by
  refine fun P Q LP LQ a b target hA hB hb M hM => ?_
  obtain ⟨M', ⟨hM'⟩, ⟨hr⟩⟩ := reindex_linear D.eSite D.hSite ⟨_, D.hR⟩
    (FlatRing(site)) D.rSite P Q LP LQ M hM
  obtain ⟨m, ⟨hm⟩⟩ := nativeEquivariantLift F hF hStk site D A B a b _ _ hA hB M' hM'
  exact ⟨m, ambientEquivariantLift_reindex _ _ _ _ _ _ _ _ _ _ hm hr hb⟩

set_option cleanup.letToHave false in
/-- A scalar-compatible Picard morphism from the descent model to a target modeled on the same site lifts to an equivariant map whose total functor realizes the given morphism. -/
theorem obstructionAmbientEquivariantLift.{u₁, u₂}
    {Base : Scheme.{0}}
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A)
    (ambientOverEq : (⟨descent.coneWitness.coneWithAction.1.ambient, descent.coneWitness.coneWithAction.1.ambientProjection⟩ :
      Σ V : StackInGroupoids.{0}, StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X) =
    ⟨descent.coneWitness.localData.1.normal,
      descent.coneWitness.localData.1.projection⟩)
    (V : StackInGroupoids.{0})
    (π : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (model : V.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V π (StackOver.ofSlice F hF hStk).toBase)
    (_hnative :
    let O := FlatRing(site)
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let eSite := descent.setup.siteData.eSite
    let Pic := eSite.functor.op.toPseudofunctor.comp P
    let linearPicard :=
        (linearPicard_siteEquivalence eSite descent.setup.siteData.hSite ⟨_, descent.setup.siteData.hR⟩ O descent.setup.siteData.rSite P linearFlat).choose
    let projection := totalStackProj Pic
    ∃ nativeModel : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck,
        Nonempty (nativeModel.functor ⋙ totalStackComparison (X := Fbig) Pic ⋙
          coGrothendieckPrecomp eSite.functor P ≅ model.functor) ∧
        Nonempty (nativeModel.functor ⋙ Pseudofunctor.CoGrothendieck.map projection ≅
          Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F ⋙
            AsSmall.up ⋙ eSite.inverse) ∧
        comparesIntrinsicConeScalarAction action linearPicard
          (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse) nativeModel)
    (M : PicardStackMorphism _ _
      (fun z => descent.setup.linear.linearFlat.monoidal z.as.unop) (fun z => linearFlat.monoidal z.as.unop)
      (fun z => descent.setup.linear.linearFlat.symmetric z.as.unop) (fun z => linearFlat.symmetric z.as.unop)
      (fun f => descent.setup.linear.linearFlat.restrictionMonoidal f) (fun f => linearFlat.restrictionMonoidal f))
    (_hM : PicardStackScalarCompatibility descent.setup.linear.linearFlat linearFlat M) :
    let ambientAction := cast (congrArg (fun V =>
      HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
        V.1 V.2 (StackOver.ofSlice F hF hStk).toBase) ambientOverEq.symm)
      descent.coneWitness.localData.1.action
    ∃ m : Cones.EquivariantMorphism ambientAction action,
      Nonempty (descent.coneWitness.coneWithAction.1.ambientComparison ⋙
        Pseudofunctor.CoGrothendieck.map M.toStrongTrans ≅
        Pseudofunctor.CoGrothendieck.map m.φ ⋙ model.functor) := by
  obtain ⟨b, ⟨hb⟩, _, hB⟩ := _hnative
  have hA := descent.model.scalarComparison
  rw [descent.setup.picard.linearPicardEq] at hA
  obtain ⟨m, ⟨hi⟩⟩ := ambientEquivariantLift_flat F hF hStk site descent.setup.siteData
    descent.coneWitness.localData.1.action action _ P descent.setup.linear.linearFlat linearFlat
    descent.model.model b model.functor hA hB hb M _hM
  have ha := descent.model.ambientComparisonEq
  rw [descent.setup.reindex.reindexFunctor] at ha
  exact ambientEquivariantLift_transport action _ _ ambientOverEq descent.coneEq.ambientEq
    descent.coneWitness.localData.1.action descent.coneWitness.coneWithAction.1.ambientComparison
    _ ha (Pseudofunctor.CoGrothendieck.map M.toStrongTrans) model.functor m hi

end HodgeAtoms.Stack
