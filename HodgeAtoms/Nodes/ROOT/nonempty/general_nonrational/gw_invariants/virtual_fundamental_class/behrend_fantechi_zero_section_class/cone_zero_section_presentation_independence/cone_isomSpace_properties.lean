module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.ConePresentationPackage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.cone_quotient_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.cone_isom_descent
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_isom_space_of_separated_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.quasi_comp_of_pullbacks

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe u

local notation "B" => Spec (CommRingCat.of ℂ)

open Opposite MonoidalClosed Pseudofunctor.CoGrothendieck
attribute [local instance] CategoryTheory.uliftCategory

open TauCeti.AlgebraicGeometry.Spaces in
/-- The Isom presheaf of a space representation is the pointwise isomorphism presheaf, over
the base. -/
private theorem isomSpace_iso_isomPointwise_toBase {F : SchPseudofunctor.{0}} {T : Scheme.{0}}
    {a b : (schemeStack T).toSchPseudofunctor ⟶ F} (R : SpaceRep a b) :
    ∃ iso : R.isomSpace ≅ StacksBridge.isomPointwise a b,
      iso.hom ≫ StacksBridge.isomPointwiseToBase a b = R.isomToBase := by
  obtain ⟨iso, h, -⟩ := StacksBridge.isomSpace_iso_isomPointwise R
  refine ⟨iso, ?_⟩
  ext V r
  obtain ⟨i, hi⟩ := h V r
  change (StacksBridge.isomPointwiseToBase a b).app V (iso.hom.app V r) = R.isomToBase.app V r
  rw [hi, StacksBridge.isomPointwiseToBase_app]

section
variable {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {hF : ∀ U : (Over B)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over B)}
  (site : @StackBigFlatSite B F (fun T => hF (op T)))

local notation "Xₛ" => StackOver.ofSlice F hF hStk

/-- The Isom space of two maps to the ambient cone stack of a
presentation-compatible closed subcone stack over a separated finite-type
Deligne--Mumford stack is separated, quasi-compact and locally of finite
type over the test scheme, for two maps with the same structure map to the
base. -/
@[blueprint "cone_stack_isom_space_properties"]
theorem cone_isomSpace_properties
    (hX : IsDeligneMumford (Xₛ).X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Xₛ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Xₛ)
    {Ecal : StackInGroupoids.{0}}
    (cone : PresentationCompatibleClosedSubconeStack Xₛ Ecal)
    {P : Scheme.{0}}
    (a b : StackInGroupoids.Hom (schemeStack P) Ecal)
    (hC : (⟨Ecal, cone.p.vcomp (Xₛ).toBase⟩ : StackOver (Spec (CommRingCat.of ℂ))).str
          ((a.app (.mk (op P))).toFunctor.obj
            (show ULift.{1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩)) =
        (⟨Ecal, cone.p.vcomp (Xₛ).toBase⟩ : StackOver (Spec (CommRingCat.of ℂ))).str
          ((b.app (.mk (op P))).toFunctor.obj
            (show ULift.{1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩)))
    (R : SpaceRep a b) :
    IsSeparatedHom R.isomToBase ∧ IsQuasiCompactHom R.isomToBase ∧
      HoldsViaSome @LocallyOfFiniteType R.isomToBase := by
  have hsep := (dmFiniteTypeProperStacks_isSeparated_iff _).mp hX.2.1
  obtain ⟨Rp, -⟩ := (hsep.1.diagonal P (a.vcomp cone.p)).2.2 P (b.vcomp cone.p)
  obtain ⟨Z, f, isoZ, hf, hfb⟩ := finite_isomSpace_of_separated_dm (Xₛ) hX.1 hX.2.1 P
    (a.vcomp cone.p) (b.vcomp cone.p) hC Rp
  have hproper := hsep.2 P (a.vcomp cone.p) (b.vcomp cone.p) hC Rp
  obtain ⟨isoRp, hRp⟩ := isomSpace_iso_isomPointwise_toBase Rp
  obtain ⟨isoR, hR⟩ := isomSpace_iso_isomPointwise_toBase R
  have halg : IsAlgebraicSpace (StacksBridge.isomPointwise a b) :=
    IsAlgebraicSpace.of_iso isoR (relativeDiagonalTest_isomSpace_algebraic R)
  have halg' : IsAlgebraicSpace
      (StacksBridge.isomPointwise (a.vcomp cone.p) (b.vcomp cone.p)) :=
    IsAlgebraicSpace.of_iso isoRp (relativeDiagonalTest_isomSpace_algebraic Rp)
  let zh := isoZ ≪≫ isoRp
  have hzh : zh.hom ≫ StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p) =
      CategoryTheory.yoneda.map f := by
    show (isoZ.hom ≫ isoRp.hom) ≫ _ = _
    rw [Category.assoc, hRp, hfb]
  obtain ⟨U, u, huEt, huSurj, pres, -⟩ := cone.homogeneous_ideal_pullback
  have hprops := fun (W : Scheme.{0}) (z : CategoryTheory.yoneda.obj W ⟶
      StacksBridge.isomPointwise (a.vcomp cone.p) (b.vcomp cone.p)) =>
    isomPointwise_comp_properties cone.p u huEt huSurj
      (fun W s a' b' σ σ' hL => coneU_isomSpace_properties pres
        (TauCeti.Stack.twoFiberProduct.lift cone.p u a' (HodgeAtoms.schemeStackMap s) σ)
        (TauCeti.Stack.twoFiberProduct.lift cone.p u b' (HodgeAtoms.schemeStackMap s) σ')
        (s := s)
        ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd cone.p u a' (HodgeAtoms.schemeStackMap s) σ⟩
        ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd cone.p u b' (HodgeAtoms.schemeStackMap s) σ'⟩
        hL)
      a b halg halg' z
  have hrsep : IsSeparatedHom
      (StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p)) :=
    isSeparatedHom_of_iso isoRp.symm (by rw [← hRp]; exact isoRp.inv_hom_id_assoc _) hproper.1
  have hrqc : IsQuasiCompactHom
      (StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p)) :=
    isQuasiCompactHom_of_iso isoRp.symm (by rw [← hRp]; exact isoRp.inv_hom_id_assoc _)
      hproper.2.1.1
  set φ := isomPointwiseComp cone.p a b with hφdef
  have hφ : φ ≫ StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p) =
      StacksBridge.isomPointwiseToBase a b := isomPointwiseComp_toBase cone.p a b
  have h1 := isSeparatedHom_comp_of_pullbacks φ _ (fun W z => ⟨pullback φ z, pullback.fst φ z,
    pullback.snd φ z, IsPullback.of_hasPullback φ z, (hprops W z).1⟩) hrsep
  have h2 := isQuasiCompactHom_comp_of_pullbacks φ _ halg halg' hrqc (fun W z => ⟨pullback φ z,
    pullback.fst φ z, pullback.snd φ z, IsPullback.of_hasPullback φ z, (hprops W z).2.1⟩)
  have h3 : HoldsViaSome @LocallyOfFiniteType
      (φ ≫ StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p)) := by
    obtain ⟨π, hπ⟩ := (hprops Z zh.hom).2.2
    refine ⟨⟨π.U, π.a ≫ pullback.fst φ zh.hom,
      π.isEtaleAtlas.comp_iso (asIso (pullback.fst φ zh.hom))⟩, ?_⟩
    have hcomp : (π.a ≫ pullback.fst φ zh.hom) ≫ φ ≫
          StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p) =
        CategoryTheory.yoneda.map
          (CategoryTheory.yoneda.preimage (π.a ≫ pullback.snd φ zh.hom) ≫ f) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.yoneda.map_preimage, Category.assoc,
        Category.assoc, pullback.condition_assoc, hzh]
    show LocallyOfFiniteType (CategoryTheory.yoneda.preimage
      ((π.a ≫ pullback.fst φ zh.hom) ≫ φ ≫
        StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p)))
    rw [hcomp, CategoryTheory.yoneda.preimage_map]
    haveI := hf
    exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ hπ inferInstance
  have he : isoR.hom ≫ φ ≫
      StacksBridge.isomPointwiseToBase (a.vcomp cone.p) (b.vcomp cone.p) = R.isomToBase := by
    rw [hφ, hR]
  exact ⟨isSeparatedHom_of_iso isoR he h1, isQuasiCompactHom_of_iso isoR he h2,
    holdsViaSome_lft_of_iso isoR he h3⟩

end

end HodgeAtoms.Stack
