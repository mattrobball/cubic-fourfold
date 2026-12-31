module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fix_unit
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_unit

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
set_option cleanup.letToHave false

/-- If the original fixing cell followed by the comparison is equality
transport at the test point, the changed cells differ by equality transport. -/
theorem bigJFixed_changed_fixing {S : Scheme.{0}} {G : Grp (Over S)} (T : Grp (Over S)) (F X : FppfSliceStack S)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    {a act : St (groupSchemeActionProduct T.X (OnBase X)).X ⟶ St (OnBase X).X}
    (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp a)) (θ : a ≅ act)
    (ρ : G.X ⟶ T.X)
    (V : Scheme.{0}) (x : (St (groupSchemeActionProduct G.X (OnBase F)).X).obj ⟨op V⟩) :
    let m := (groupSchemeActionProductMap T.X i).left
    let k := groupSchemeActionProductChangeGroup ρ (OnBase F)
    let y := F(k,⟨op V⟩).obj x
    (∃ c, cellAt (fix ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) m θ).hom ⟨op V⟩ y = eqToHom c) →
    let b := changeGroupProjectionCell (G := G) (T := T) ρ F X i
    let z := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i.left)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫
      changeGroupActionCell (G := G) (T := T) ρ F X i fix θ
    ∃ c, cellAt b.inv ⟨op V⟩ x = eqToHom c ≫ cellAt z.inv ⟨op V⟩ x := by
  intro m k y h b z
  have r := @bigJFixed_change_unit
      (St (groupSchemeActionProduct G.X (OnBase F)).X)
      (St (groupSchemeActionProduct T.X (OnBase F)).X)
      (St (groupSchemeActionProduct T.X (OnBase X)).X)
      (St (OnBase F).X) (St (OnBase X).X)
      (groupSchemeActionProductChangeGroup ρ (OnBase F)) (groupSchemeActionProductMap T.X i).left (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) i.left
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) act a
      (groupSchemeActionProductMap_projections T.X i).2.symm
      fix θ ((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left)
      ((trivialDmStackGroupAction G F).smul.vcomp i.left)
      (congrArg (fun l => Pseudofunctor.StrongTrans.vcomp l i.left)
        (groupSchemeActionProductChangeGroup_snd ρ (OnBase F)).symm)
      (congrArg (fun l => Pseudofunctor.StrongTrans.vcomp l i.left)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm)
      (congrArg (fun l => Pseudofunctor.StrongTrans.vcomp l i.left)
        ((trivialDmStackGroupAction_smul_eq_proj G F).trans
          (groupSchemeActionProductChangeGroup_snd ρ (OnBase F)).symm))
      ⟨op V⟩ x h
  extract_lets -descend at r
  rename_i b₀ z₀
  have hb : b = b₀ := rfl
  have hz : z = z₀ := rfl
  rw [hb,hz]
  exact r
end HodgeAtoms.Stack
