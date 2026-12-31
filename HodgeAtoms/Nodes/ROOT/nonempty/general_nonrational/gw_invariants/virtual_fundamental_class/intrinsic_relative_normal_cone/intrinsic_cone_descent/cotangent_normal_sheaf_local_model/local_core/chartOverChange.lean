module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe u

/-- Restriction of étale charts along a map of charts commutes with passage
to the slice. The comparison acts by the identity on the underlying spaces. -/
theorem chartOver_change {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (g : V ⟶ U)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (Pseudofunctor.ofPresheafMap g.φ.hom)) :
    let Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨V.V, Pseudofunctor.ofPresheafMap g.φ.hom, h⟩
    let L := sliceChartFunctor hX V ⋙ Over.map g
    let R := sliceChartFunctor (algebraicSpace_isDeligneMumford U.V) Z ⋙
      Over.forget Z ⋙ sliceChartFunctor hX U
    ∃ e : L ≅ R, ∀ Q, EtaleSiteHom.φ (e.hom.app Q).left = 𝟙 Q.V := by
  intro Z L R
  have hφ (Q : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor) :
      (𝟙 (R.obj Q).left.V) ≫ (R.obj Q).hom.φ = EtaleSiteHom.φ (L.obj Q).hom := by
    rw [Category.id_comp]
    rfl
  choose a ha wa using fun Q => chart_overLift (L.obj Q).hom (R.obj Q).hom (𝟙 Q.V) (hφ Q)
  have hi (Q) : IsIso (a Q) := by
    refine @etaleSiteHom_isIso_of_underlying_isIso _ _ _ _ (a Q) ?_
    rw [ha]
    exact (inferInstance : IsIso (𝟙 Q.V))
  let e (Q) : L.obj Q ≅ R.obj Q := Over.isoMk (asIso (a Q)) (wa Q)
  refine ⟨NatIso.ofComponents e ?_, ha⟩
  intro Q Q' f
  apply Over.OverMorphism.ext
  apply chartHom_eq_of_comp_eq (R.obj Q').hom _ ((Over.w _).trans (Over.w _).symm)
  change (L.map f).left.φ ≫ (a Q').φ = (a Q).φ ≫ (R.map f).left.φ
  rw [ha, ha]
  exact (Category.comp_id f.φ).trans (Category.id_comp f.φ).symm

end HodgeAtoms.Stack.CotangentLocal
