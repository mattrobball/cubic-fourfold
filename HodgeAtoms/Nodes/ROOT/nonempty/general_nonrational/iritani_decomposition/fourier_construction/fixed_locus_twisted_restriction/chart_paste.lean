module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
namespace HodgeAtoms.Stack
open RelativeDmCotangentPresentationMap

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

variable {X S X' S' X'' S'' : StackInGroupoids.{u}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}
  {C : RelativeDmCotangentPresentation f''}
variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
  {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
  {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
variable (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
    B C g' h' e')
variable (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
    A B g h e)

/-- The three chosen comparison cells on the relative cotangent charts
obey the pasting identity with the chosen source and base compositors. -/
theorem bigJFixed_chart_paste :
    let dP := (P.totalSquares hX hX' hS hS').1.choose_spec.choose
    let dP' := (P'.totalSquares hX' hX'' hS' hS'').1.choose_spec.choose
    let dPa := ((P'.comp P).totalSquares hX hX'' hS hS'').1.choose_spec.choose
    let σP := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose
    let σQ := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.2.choose
    RingedToposChartCellPastes dPa dP dP' σP σQ := by
  intro dP dP' dPa σP σQ
  have c := sourceMap_comp hX hX' hX'' hS hS' hS'' P' P
  have t := (P.totalSquares hX hX' hS hS').1
  have u := (P'.totalSquares hX' hX'' hS' hS'').1
  have v := ((P'.comp P).totalSquares hX hX'' hS hS'').1
  with_reducible_and_instances
    exact SimplicialSpaceEtaleSite.chartCellPastes_pinned_public _ _ _ _ _ _ _ _ _
      c.1 c.2.1 t.choose u.choose v.choose dPa dP dP' σP σQ
      v.choose_spec.choose_spec t.choose_spec.choose_spec u.choose_spec.choose_spec
      (c.2.2.1.choose_spec c.1) (c.2.2.2.choose_spec c.2.1)

end HodgeAtoms.Stack
