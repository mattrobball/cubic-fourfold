module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_iso_of_sectionwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.point_value
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_geometric
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_scalar
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_ring
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_cancel
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

set_option backward.isDefEq.respectTransparency false in
theorem markedSliceRinged (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (h : isNormalizedSliceRestriction R U r e ρ)
    {D : Type (u + 1)} [SmallCategory D] {K : GrothendieckTopology D}
    {T : Sheaf K CommRingCat.{u+1}} (f g : RingedToposMorphism (R.over U) T)
    (a : RingedToposMorphism.Iso (r.comp f) (r.comp g))
    (t : ⊤_ (Sheaf (J.over U) (Type (u+1))) ⟶
      (J.overPullback (Type (u+1)) U).obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj U)))
    (ht : ∀ (A : Over U) x, (t.hom.app (op A)) x =
      ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj U)).app (op A.left) A.hom)
    (eT : f.geometric.L.obj (⊤_ _) ≅ g.geometric.L.obj (⊤_ _)) :
    let d : J.overPullback (Type (u+1)) U ⋙ f.geometric.L ≅ J.overPullback (Type (u+1)) U ⋙ g.geometric.L :=
      Functor.isoWhiskerRight e.symm f.geometric.L ≪≫ a.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight e g.geometric.L
    f.geometric.L.map t ≫ d.hom.app ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj U)) =
      eT.hom ≫ g.geometric.L.map t →
    ∃ b : RingedToposMorphism.Iso f g, ∀ X, b.toGeometricIso.alpha.hom.app (r.geometric.L.obj X) =
      a.toGeometricIso.alpha.hom.app X := by
  intro d ha
  have : IsIso r.structureMap := (markedRestrictionRing R U r e
    (fun W p hp => markedRestrictionScalar R U r e ρ h p hp)).1
  obtain ⟨b, hb⟩ := markedSliceGeometric f.geometric g.geometric d t ht eT ha
  have he (X) : b.alpha.hom.app (r.geometric.L.obj X) = a.toGeometricIso.alpha.hom.app X := by
    rw [← cancel_mono (g.geometric.L.map (e.hom.app X)), ← b.alpha.hom.naturality, hb]
    change f.geometric.L.map (e.hom.app X) ≫ f.geometric.L.map (e.inv.app X) ≫
      a.toGeometricIso.alpha.hom.app X ≫ g.geometric.L.map (e.hom.app X) = _
    erw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id_app, f.geometric.L.map_id, Category.id_comp]
  obtain ⟨c, hc⟩ := markedRingedCancel r f g a b he
  exact ⟨c, hc.symm ▸ he⟩
end HodgeAtoms.Stack
