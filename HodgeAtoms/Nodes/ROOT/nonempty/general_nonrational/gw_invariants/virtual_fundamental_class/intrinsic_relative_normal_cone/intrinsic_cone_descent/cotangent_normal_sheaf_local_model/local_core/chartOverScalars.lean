module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.chart_restriction_invertible_of_etale_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The chart-change isomorphism on sites preserves the scalar
identifications, since its components act identically on spaces. -/
theorem chartOver_scalars {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (g : V ⟶ U)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (Pseudofunctor.ofPresheafMap g.φ.hom)) :
    let Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨V.V, Pseudofunctor.ofPresheafMap g.φ.hom, h⟩
    let L := sliceChartFunctor hX V ⋙ Over.map g
    let R := sliceChartFunctor (algebraicSpace_isDeligneMumford U.V) Z ⋙
      Over.forget Z ⋙ sliceChartFunctor hX U
    let hU := algebraicSpace_isDeligneMumford U.V
    let F := sliceChartFunctor hU Z ⋙ Over.forget Z
    ∀ (e : L ≅ R) (Q : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor),
    EtaleSiteHom.φ (e.hom.app Q).left = 𝟙 Q.V →
    ∀ x : (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor).obj.obj (op Q),
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.map
      (e.hom.app Q).left.op
        ((normalChartSliceStructureIso hX U).inv.hom.app (op (F.obj Q))
          ((normalChartSliceStructureIso hU Z).inv.hom.app (op Q) x)) =
      (normalChartSliceStructureIso hX V).inv.hom.app (op Q) x := by
  intro Z L R hU F e Q he x
  let J := etaleTopology (ofAlgSpace V.V).toSchPseudofunctor
  have hs : Presheaf.IsSheaf J (structurePresheaf (ofAlgSpace V.V).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf (ofAlgSpace V.V))
  let s : globalFunctions Q.V.obj := (isoSheafify J hs).inv.app (op Q) x
  have hx : x = (toSheafify J (structurePresheaf (ofAlgSpace V.V).toSchPseudofunctor)).app (op Q) s := by
    have h := IsIso.inv_hom_id_apply ((isoSheafify J hs).hom.app (op Q)) x
    rw [NatIso.inv_hom_app] at h
    simpa only [isoSheafify_hom] using h.symm
  rw [hx]
  erw [normalChartSliceStructureIso_inv_toSheafify hX V Q s,
    normalChartSliceStructureIso_inv_toSheafify hU Z Q s,
    normalChartSliceStructureIso_inv_toSheafify hX U (F.obj Q) s]
  exact (toSheafify_structurePresheaf_map_of_id Q.V (L.obj Q).left.v (R.obj Q).left.v
    (L.obj Q).left.isEtale (R.obj Q).left.isEtale (e.hom.app Q).left he s).symm

end HodgeAtoms.Stack.CotangentLocal
