module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.point_transpose
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.underlying_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.point_value
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false in
/-- The universal test point simultaneously computes the reindexed
structure map and the normalized module comparison. -/
theorem markedReindexPoint
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (R : Sheaf J CommRingCat.{u+1}) (S : Sheaf K CommRingCat.{u+1})
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (a : F.op ⋙ R.obj ≅ S.obj)
    (φ : RingedToposMorphism R S)
    (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) K J) :
    let t : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u+1} K J).obj (ringCatSheaf R) :=
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let N := SheafOfModules.pushforward.{u+1} t
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    ∀ (Φ : modulePullback R S φ ≅ N),
      (∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj R)).hom.app V z)) →
      (∀ (adj : modulePullback R S φ ⊣ moduleDirectImage φ),
      adj = modulePullbackDirectImageAdjunction R S φ → ∀ M,
      HEq (U.map (adj.homEquiv M (N.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app (N.obj M))
        (φ.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) →
      ∀ V : D, ∃ p : (φ.geometric.L.obj
        ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj (F.obj V)))).obj.obj (op V),
        (∀ c, cotangentPulledBackRingSections φ.geometric φ.structureMap p c = a.hom.app (op V) c) ∧
        ∀ (M : SheafOfModules.{u+1} (ringCatSheaf R)) (s : M.val.obj (op (F.obj V))),
          (Φ.hom.app M).val.app (op V) (modulePullbackPointValue φ M p s) = s := by
  intro t N U Φ ha hΦ V
  obtain ⟨p,hp⟩ := markedPointTranspose φ.geometric F e V
  have cancel (X : Sheaf J (Type (u+1))) (x : X.obj.obj (op (F.obj V))) :
      (e.hom.app X).hom.app (op V) ((e.inv.app X).hom.app (op V) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f : (F.sheafPushforwardContinuous (Type (u+1)) K J).obj X ⟶
        (F.sheafPushforwardContinuous (Type (u+1)) K J).obj X => f.hom)
        (e.inv_hom_id_app X)) (op V)) x
  refine ⟨p, ?_, ?_⟩
  · intro c
    let A := sheafCompose J (forget CommRingCat.{u+1})
    let B := sheafCompose K (forget CommRingCat.{u+1})
    refine (evaluateDirectImageSection_ring φ.geometric φ.structureMap p c).symm.trans ?_
    have h := hp (A.obj R) (B.obj S) (B.map φ.structureMap) c
    rw [← RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget] at h
    exact h.trans ((ha _ _).trans (congrArg (a.hom.app (op V)) (cancel (A.obj R) c)))
  · intro M s
    refine (evaluateDirectImageSection_homEquiv φ M (N.obj M) (Φ.hom.app M) p s).symm.trans ?_
    have h := hp (U.obj M) _ (e.hom.app (U.obj M)) s
    have h' := eq_of_heq (hΦ _ rfl M)
    rw [← h'] at h
    exact h.trans (cancel (U.obj M) s)

end HodgeAtoms.Stack
