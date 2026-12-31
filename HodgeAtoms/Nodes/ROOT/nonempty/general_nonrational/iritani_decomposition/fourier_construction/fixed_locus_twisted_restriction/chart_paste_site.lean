module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon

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
obey the pasting identity with the chosen source and canonical site compositors. -/
theorem bigJFixed_chart_paste_site :
    let dP := (P.totalSquares hX hX' hS hS').1.choose_spec.choose
    let dP' := (P'.totalSquares hX' hX'' hS' hS'').1.choose_spec.choose
    let dPa := ((P'.comp P).totalSquares hX hX'' hS hS'').1.choose_spec.choose
    let σP := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose
    let w := (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.1
    let σQ := (SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso _ _ _ w).choose
    RingedToposChartCellPastes dPa dP dP' σP σQ := by
  intro dP dP' dPa σP w σQ
  have c := sourceMap_comp hX hX' hX'' hS hS' hS'' P' P
  have he : σQ = c.2.2.2.choose := by
    apply ringedIso_eq_of_beta_hom
    intro A
    exact congrArg (fun k => k.hom.app A)
      ((SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso _ _ _ w).choose_spec.trans
        (c.2.2.2.choose_spec w).symm)
  rw [he]
  exact bigJFixed_chart_paste hX hX' hX'' hS hS' hS'' P' P

end HodgeAtoms.Stack
