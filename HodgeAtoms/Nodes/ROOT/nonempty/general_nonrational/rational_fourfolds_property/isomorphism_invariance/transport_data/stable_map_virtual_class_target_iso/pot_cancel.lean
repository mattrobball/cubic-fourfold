module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap_theories
public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ps" Z:max => StackInGroupoids.toSchPseudofunctor Z
namespace RelativePerfectObstructionTheory
variable {X X' X'' B : StackInGroupoids.{0}} {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
  {hX'' : IsDeligneMumford X''} {hB : IsAlgebraicStack B}
  {p : Ps X ⟶ Ps B} {p' : Ps X' ⟶ Ps B} {p'' : Ps X'' ⟶ Ps B}

/-- For two composable squares over the identity, compatibility of perfect
obstruction theories for the first and the composite implies compatibility
for the second. -/
theorem IsBaseChangeCompatible.cancel
    {E : RelativePerfectObstructionTheory p hX hB} {E' : RelativePerfectObstructionTheory p' hX' hB}
    {E'' : RelativePerfectObstructionTheory p'' hX'' hB}
    {g : Ps X' ⟶ Ps X} {g' : Ps X'' ⟶ Ps X'}
    {e : g ≫ p ≅ p' ≫ 𝟙 (Ps B)} {e' : g' ≫ p' ≅ p'' ≫ 𝟙 (Ps B)}
    (e'' : (g' ≫ g) ≫ p ≅ p'' ≫ 𝟙 (Ps B))
    (he : (α_ g' g p ≪≫
      whiskerLeftIso g' e ≪≫
      (α_ g' p' (𝟙 (Ps B))).symm ≪≫
      whiskerRightIso e' (𝟙 (Ps B)) ≪≫ α_ p'' (𝟙 (Ps B)) (𝟙 (Ps B))) ≪≫
        whiskerLeftIso p'' (λ_ (𝟙 (Ps B))) = e'')
    (h : E.IsBaseChangeCompatible E' g (𝟙 (Ps B)) e)
    (ht : E.IsBaseChangeCompatible E'' (g' ≫ g) (𝟙 (Ps B)) e'') :
    E'.IsBaseChangeCompatible E'' g' (𝟙 (Ps B)) e' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨z, hz⟩ := ht
  have hp := (relativeDmCotangent_pasting hX hX' hX'' hB hB hB g (𝟙 (Ps B)) g'
    (𝟙 (Ps B)) e e' E.presentation E'.presentation E''.presentation).2.1
  have hb := relativeDmCotangentDescent_val_congr_bottom _ _ _ E.presentation E''.presentation
    hX hX'' hB hB he
  let K := dmDerivedPullbackCompIso g g' hX hX' hX''
  let J := dmStackDerivedPullback g' hX' hX''
  refine ⟨(J.mapIso c).symm ≪≫ (K.app _).symm ≪≫ z, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc]
  apply (Iso.inv_comp_eq _).mpr
  apply (Iso.inv_comp_eq _).mpr
  rw [hz]
  symm
  have hn := K.hom.naturality E.morphism
  have hq := hb.symm.trans hp
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hq).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hn).symm
  simp only [Iso.app_hom, Functor.mapIso_hom, Category.assoc, Functor.comp_map]
  refine congrArg (K.hom.app _ ≫ ·) ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hc]

end RelativePerfectObstructionTheory

end HodgeAtoms.Stack
