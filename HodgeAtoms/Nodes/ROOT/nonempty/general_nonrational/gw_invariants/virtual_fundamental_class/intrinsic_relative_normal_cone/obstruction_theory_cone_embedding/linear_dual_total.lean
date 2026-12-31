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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_derived_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api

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

attribute [local irreducible] Functor.objPreimage goodTruncationArrow transportComplexZero in
set_option cleanup.letToHave false in
/-- For two complexes with derived linear comparisons to the good truncation quotients, a derived dual Picard map agrees on total categories up to isomorphism with a scalar-compatible Picard morphism. -/
theorem linear_dual_total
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
    (E B : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) (φ : E ⟶ B)
    (α : (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) B) ⟶ (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E))
    (_hα : IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E B φ α)
    (LB : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) B))
    (LE : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E))
    (_hB : hasDerivedLinearPicardEquivalence F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) B
      (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) B) rfl
      ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op B)))) rfl
      ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op B)))).hom).choose) rfl LB)
    (_hE : hasDerivedLinearPicardEquivalence F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E
      (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E) rfl
      ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op E)))) rfl
      ((@moduleQuotient_linearPicard _ _ _ FlatRing(site) _
      (fun _ => inferInstance)
      (fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
        (FlatTopology(F, site).over U)) _ _ ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op E)))).hom).choose) rfl LE) :
    ∃ M : PicardStackMorphism _ _
      (fun z => LB.monoidal z.as.unop) (fun z => LE.monoidal z.as.unop)
      (fun z => LB.symmetric z.as.unop) (fun z => LE.symmetric z.as.unop)
      (fun f => LB.restrictionMonoidal f) (fun f => LE.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility LB LE M) ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map M.toStrongTrans ≅
        Pseudofunctor.CoGrothendieck.map α) := by
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let dual := DmStackDualComplex F hF hStk site hX v
    (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))
  let : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
  let : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
  obtain ⟨G,c,hG,hα⟩ := (isDerivedDualPicardMap_iff F hF hStk site hX v φ α).mp _hα
  obtain ⟨U,hU,⟨kU,_⟩,hBU⟩ := (hasDerivedLinearPicardEquivalence_iff F hF hStk site hX v B _ rfl _ rfl _ rfl LB).mp _hB
  obtain ⟨V,hV,⟨kV,_⟩,hEV⟩ := (hasDerivedLinearPicardEquivalence_iff F hF hStk site hX v E _ rfl _ rfl _ rfl LE).mp _hE
  have core := linearDerivedRoof_transport FlatRing(site) (dual.obj (op B)) (dual.obj (op E))
    (dual.map φ.op) hG
    (ddpm_dmStackDualPicard_eq_diagram F hF hStk site hX v B)
    (ddpm_dmStackDualPicard_eq_diagram F hF hStk site hX v E)
    α hα LB LE
  have step := core U V hU hV kU kV
  exact step
    (derivedTie_of_linearPicardComparison F hF hStk site hX B LB U hBU)
    (derivedTie_of_linearPicardComparison F hF hStk site hX E LE V hEV)

end HodgeAtoms.Stack
