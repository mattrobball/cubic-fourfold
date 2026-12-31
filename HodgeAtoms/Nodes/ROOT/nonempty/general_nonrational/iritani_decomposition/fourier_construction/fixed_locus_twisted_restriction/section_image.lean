module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_retract
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_base
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open scoped MonObj
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2


/-- The product point used by the restricted retract lies over the given
family up to the comparison of the chosen section with the projection. -/
theorem bigJFixed_section_image {S : Scheme.{0}} {G T : Grp (Over S)}
    (F : StackOver S) (ρ : G.X ⟶ T.X)
    (s : StackInGroupoids.Hom F.X (groupSchemeActionProduct G.X F).X)
    (u : Cell(F.X,F.X;s.vcomp (groupSchemeActionProjectionPseudofunctor G.X F),
      𝟙 F.X.toSchPseudofunctor))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : F.X.toSchPseudofunctor.obj V) :
    let k := groupSchemeActionProductChangeGroup ρ F
    let y := (k.app V).toFunctor.obj ((s.app V).toFunctor.obj x)
    Nonempty (y.snd ≅ x) := by
  intro k y
  have h : y.snd = ((s.app V).toFunctor.obj x).snd :=
    congrArg (fun j => (j.app V).toFunctor.obj ((s.app V).toFunctor.obj x))
      (groupSchemeActionProductChangeGroup_snd ρ F)
  exact ⟨eqToIso h ≪≫ (Cat.Hom.toNatIso
    (show (s.vcomp (groupSchemeActionProjectionPseudofunctor G.X F)).app V ≅
      (Pseudofunctor.StrongTrans.id F.X.toSchPseudofunctor).app V from
      ⟨u.hom.as.app V,u.inv.as.app V,congrArg (fun m => m.as.app V) u.hom_inv_id,
        congrArg (fun m => m.as.app V) u.inv_hom_id⟩)).app x⟩

end HodgeAtoms.Stack
