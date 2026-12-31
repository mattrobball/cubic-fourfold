module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_square_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A differential on the section is invertible when the projection and
the composite with the section both induce invertible differentials. -/
theorem bigJFixed_section_differential
    {B G Y : Scheme.{0}} (y : Y ⟶ B) (X : StackOver B) (P : StackOver G)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P.X)
    (σ : StackInGroupoids.Hom (schemeStack Y) P.X)
    (p : StackInGroupoids.Hom P.X X.X)
    (s : B ⟶ G) (hs : σ.vcomp P.toBase = schemeStackMap (y ≫ s))
    (he : StackInGroupoids.Hom.IsFiberwiseEquiv (X := schemeStack Y) (Y := X.X) (σ.vcomp p))
    (hp : Cell(schemeStack Y, schemeStack B; (σ.vcomp p).vcomp X.toBase,
      (schemeStackMap y).vcomp (Pseudofunctor.StrongTrans.id (schemeStack B).toSchPseudofunctor))) :
    let hB := schemeStack_isDeligneMumford B
    let hG := schemeStack_isDeligneMumford G
    let hY := schemeStack_isDeligneMumford Y
    let y' := schemeStackMap y
    let Ω := dmBaseDifferentials hX X.toBase
    let N := dmBaseDifferentials hP P.toBase
    let V := dmBaseDifferentials hY y'
    ∀ (d : (dmModulePullback p hX hP).obj Ω ≅ N),
      DmRelativeDifferentialOnSections hB hX hG hP X.toBase P.toBase p d.hom →
      ∃ t : (dmModulePullback σ hP hY).obj N ≅ V,
        DmRelativeDifferentialOnSections hG hP hB hY P.toBase y' σ t.hom := by
  intro hB hG hY y' Ω N V d hd
  let k := Pseudofunctor.StrongTrans.id (schemeStack B).toSchPseudofunctor
  have cart : IsTwoCartesian (σ.vcomp p) y' X.toBase k :=
    Stack.isTwoCartesian_of_isFiberwiseEquiv he
      (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack B)) hp.hom.as
      (fun U => ⟨hp.inv.as.app U,
        congrArg (fun x => x.as.app U) hp.hom_inv_id,
        congrArg (fun x => x.as.app U) hp.inv_hom_id⟩)
  obtain ⟨t, ht⟩ := (dmRelativeDifferentialOnSquare hG hP hB hY P.toBase y' σ
    (schemeStackMap s) (eqToIso (hs.trans (schemeStackMap_comp_eq y s)))).exists
  have : IsIso t := isIso_dmRelativeDifferential_of_comp hB hG hB hY hP hX
    y' P.toBase X.toBase σ p k hp cart ht hd
  exact ⟨asIso t, ht⟩

end HodgeAtoms
