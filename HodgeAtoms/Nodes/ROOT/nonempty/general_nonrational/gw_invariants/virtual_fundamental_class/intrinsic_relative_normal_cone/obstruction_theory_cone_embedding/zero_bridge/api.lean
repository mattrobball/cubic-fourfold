module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.hasLinearPicardEquivalence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.hasLinearPicardEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.tie_zero.api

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

set_option cleanup.letToHave false in
/-- The derived dual Picard stack admits a linear structure matching its specified zero, with both a linear and a derived comparison to the good truncation quotient. -/
theorem derivedDualLinearPicardBridgeOfTie
    {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (EtaleRing(F, hF, hStk)) (FlatRing(site)))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) :
    ∃ L : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) (dmStackDualPicard F hF hStk site hX v E),
      MatchesPicardZero L (dmStackDualPicardZero F hF hStk site hX v E) ∧
      hasLinearPicardEquivalence L ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          v
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op E)))).hom).choose) ∧
      hasDerivedLinearPicardEquivalence F hF hStk site hX
      v E
      (dmStackDualPicard F hF hStk site hX v E) rfl
      ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          v
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op E)))) rfl
      ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          v
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op E)))).hom).choose) rfl L := by
  classical
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
  letI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
  let AD := (DmStackDualComplex F hF hStk site hX v
    (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)
  let M := (moduleQuotient_linearPicard (FlatRing(site))
    ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage AD)).hom).choose
  have tie := derivedTie_zero (FlatRing(site)) AD (dmStackDualPicard F hF hStk site hX v E)
  specialize tie (by
    refine (HodgeAtoms.dmStackDualPicard_eq_diagram F hF hStk site hX v E).trans ?_
    apply congrArg (fun A => (derivedPicardDiagram FlatTopology(F, site) A).diagram)
    rfl)
  specialize tie (dmStackDualPicardZero F hF hStk site hX v E)
  obtain ⟨u, hu, hw, hz⟩ := tie (by
      unfold dmStackDualPicardZero
      have hc {α β : Type 2} (e : α = β) (x : β) : HEq (e.mpr x) x := by cases e; rfl
      refine HEq.trans (hc _ _) ?_
      dsimp only [AD]
      congr!)
  obtain ⟨L, pic, hp, he, sc, hm, ha⟩ :=
    linearPicardTransport M u hu
      (fun c => HodgeAtoms.dmStackDualPicard_isGroupoid F hF hStk site hX v E c)
      (HodgeAtoms.dmStackDualPicard_isStack F hF hStk site hX v E)
  refine ⟨L, hz L pic hp, ⟨pic, he, sc, hm, ha⟩, pic, he, ⟨sc, hm, ha⟩, ?_⟩
  unfold linearPicardComparisonMatchesDerived
  rw [← hp] at hw
  exact hw

end HodgeAtoms.Stack
