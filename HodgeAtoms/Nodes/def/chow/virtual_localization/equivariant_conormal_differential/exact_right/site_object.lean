module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- On a Deligne–Mumford stack, an étale object `W` represented by a scheme `U₁` with a map to an
étale object `V` is isomorphic to one coming from a scheme étale over `V`. -/
theorem exists_iso_relativeChartSiteFunctor_obj {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U₁ : Scheme.{u}) (eW : W.V ≅ AlgSpace.ofScheme.obj U₁) (h : W ⟶ V) :
    ∃ T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object),
      T.U = U₁ ∧ Nonempty (W ≅ (relativeChartSiteFunctor V).obj T) := by
  have hhEt : IsEtaleSpaceHom (EtaleSiteHom.φ h) := etaleSiteHom_isEtale X hX h
  let T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object) :=
    { object := ⟨W.V, ofPresheafHom (EtaleSiteHom.φ h).hom,
        (isEtaleSpaceHom_iff (EtaleSiteHom.φ h)).mp hhEt⟩
      U := U₁
      chart := eW }
  let k : W ⟶ (relativeChartSiteFunctor V).obj T :=
    ⟨𝟙 W.V, h.iso ≪≫ (𝟙 ((relativeChartSiteFunctor V).obj T) : EtaleSiteHom _ _).iso⟩
  have : IsIso k.φ := inferInstanceAs (IsIso (𝟙 W.V))
  have : IsIso k := etaleSiteHom_isIso_of_underlying_isIso k
  exact ⟨T, rfl, ⟨asIso k⟩⟩

end HodgeAtoms
