module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false in
/-- On every test, dual comparison takes the evaluation of a pair of
reindexed sections to its image under the given ring isomorphism. -/
theorem markedReindexEvaluation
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
      letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
      ∀ (M : SheafOfModules.{u+1} (ringCatSheaf R)) (V : D)
        (s : M.val.obj (op (F.obj V))) (x : (SheafOfModules.dual M).val.obj (op (F.obj V))),
        evaluateSheafDualSection S ((modulePullback R S φ).obj M) V
          ((Φ.inv.app M).val.app (op V) s)
          ((monoidalInternalDualComparison (modulePullback R S φ) M).val.app (op V)
            ((Φ.inv.app (SheafOfModules.dual M)).val.app (op V) x)) =
          a.hom.app (op V) (evaluateSheafDualSection R M (F.obj V) s x) := by
  intro t N U Φ ha hΦ M V s x
  obtain ⟨p,hr,hm⟩ := markedReindexPoint R S F a φ e Φ ha hΦ V
  have h (B : SheafOfModules.{u+1} (ringCatSheaf R)) (z : B.val.obj (op (F.obj V))) :
      (Φ.inv.app B).val.app (op V) z = modulePullbackPointValue φ B p z := by
    refine (congrArg ((Φ.inv.app B).val.app (op V)) (hm B z).symm).trans ?_
    exact congrArg (fun f => f.val.app (op V) (modulePullbackPointValue φ B p z))
      (Φ.hom_inv_id_app B)
  rw [h M s, h _ x]
  exact (evaluateSheafDualSection_pointValue φ M p s x).trans (hr _)

end HodgeAtoms.Stack
