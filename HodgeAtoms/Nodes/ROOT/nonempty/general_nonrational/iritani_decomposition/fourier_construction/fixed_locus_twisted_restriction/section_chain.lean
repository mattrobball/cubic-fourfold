module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Chain rule comparing the action on a section with the projection
on that section preceded by a base automorphism. -/
theorem bigJFixed_section_chain
    {B G Y : Scheme.{0}} (y : Y ⟶ B) (X : StackOver B) (P : StackOver G)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P.X)
    (σ : StackInGroupoids.Hom (schemeStack Y) P.X)
    (p : StackInGroupoids.Hom P.X X.X) (a : StackInGroupoids.Hom P.X X.X)
    (g : StackInGroupoids.Hom (schemeStack Y) (schemeStack Y))
    (η : Cell(schemeStack Y, X.X; σ.vcomp a, g.vcomp (σ.vcomp p)))
    (ha : Cell(schemeStack Y, schemeStack B; (σ.vcomp a).vcomp X.toBase,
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
    ∀ (e : (dmModulePullback a hX hP).obj Ω ≅ N),
      DmRelativeDifferentialOnSections hB hX hG hP X.toBase P.toBase a e.hom →
    ∀ (t : (dmModulePullback σ hP hY).obj N ≅ V),
      DmRelativeDifferentialOnSections hG hP hB hY P.toBase y' σ t.hom →
    ∀ (D : (dmModulePullback g hY hY).obj V ≅ V),
      DmRelativeDifferentialOnSections hB hY hB hY y' y' g D.hom →
    (dmModulePullbackComp σ a hY hP hX).inv.app Ω ≫
      (dmModulePullback σ hP hY).map e.hom ≫ t.hom =
    (etalePullbackTwoIso hX hY η).hom.app Ω ≫
      (dmModulePullbackComp g (σ.vcomp p) hY hY hX).inv.app Ω ≫
      (dmModulePullback g hY hY).map
        ((dmModulePullbackComp σ p hY hP hX).inv.app Ω ≫
          (dmModulePullback σ hP hY).map d.hom ≫ t.hom) ≫ D.hom := by
  intro hB hG hY y' Ω N V d hd e he t ht D hD
  exact dmRelativeDifferentialOnSections_unique hB hX hB hY X.toBase y' (σ.vcomp a)
    (Pseudofunctor.StrongTrans.id (schemeStack B).toSchPseudofunctor) ha
    (dmRelativeDifferentialChainRule hB hG hB hY hP hX y' P.toBase X.toBase σ a ht he)
    (dmRelativeDifferentialOnSections_twoIso hB hX hB hY X.toBase y' η _
      (dmRelativeDifferentialChainRule hB hB hB hY hY hX y' y' X.toBase g (σ.vcomp p) hD
        (dmRelativeDifferentialChainRule hB hG hB hY hP hX y' P.toBase X.toBase σ p ht hd)))

end HodgeAtoms
