module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.slice_map_struct.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation for reindexing with the comparison normalized by the unit. -/
theorem reindexEvaluationOfMate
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
    (he : φ.geometric.L = F.sheafPushforwardContinuous (Type (u+1)) K J) :
    let e := eqToIso he
    let t : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u+1} K J).obj (ringCatSheaf R) :=
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let N := SheafOfModules.pushforward.{u+1} t
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    ∀ (Φ : modulePullback R S φ ≅ N),
      (∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj R)).hom.app V z)) →
      (∃ (N' : SheafOfModules.{u+1} (ringCatSheaf R) ⥤ SheafOfModules.{u+1} (ringCatSheaf S))
          (Φ' : modulePullback R S φ ≅ N'), N' = N ∧ HEq Φ' Φ ∧
        ∀ M, HEq (U.map ((modulePullbackDirectImageAdjunction R S φ).homEquiv M
        (N'.obj M) (Φ'.hom.app M))) (φ.geometric.adj.unit.app (U.obj M))) →
      letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
      ∀ (M : SheafOfModules.{u+1} (ringCatSheaf R)) (V : D)
        (s : M.val.obj (op (F.obj V))) (x : (SheafOfModules.dual M).val.obj (op (F.obj V))),
        evaluateSheafDualSection S ((modulePullback R S φ).obj M) V
          ((Φ.inv.app M).val.app (op V) s)
          ((monoidalInternalDualComparison (modulePullback R S φ) M).val.app (op V)
            ((Φ.inv.app (SheafOfModules.dual M)).val.app (op V) x)) =
          a.hom.app (op V) (evaluateSheafDualSection R M (F.obj V) s x) := by
  intro e t N U Φ ha hm
  refine markedReindexEvaluation R S F a φ e Φ ha ?_
  rintro adj rfl X
  obtain ⟨N', Φ', hn, hp, hm⟩ := hm
  subst N'
  obtain rfl := eq_of_heq hp
  have mate := hm X
  have aux {A B : Type (u+2)} [Category.{u+1} A] [Category.{u+1} B] {E F : A ⥤ B}
      (p : E = F) (Y : A) {Z : B} (f : Z ⟶ E.obj Y) :
      HEq (f ≫ (eqToIso p).hom.app Y) f := by
    subst p
    simp
  refine (aux (moduleDirectImage_comp_underlying φ) _ _).trans ?_
  apply HEq.symm
  dsimp only [e]
  rw [Adjunction.homEquiv_unit]
  conv_lhs => rhs; rhs; rw [eqToIso.hom, eqToHom_app]
  rw [eqToHom_map]
  refine (comp_eqToHom_heq _ _).trans ?_
  exact mate.symm

set_option backward.isDefEq.respectTransparency false in
/-- The transpose on slice sections agrees with the monoidal comparison
for pullback along a slice map. -/
theorem overMapDualEvaluation
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    {U V : C} (j : V ⟶ U) (T : Sheaf J CommRingCat.{u+1})
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u+1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify (J.over V) AddCommGrpCat.{u+1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (M : SheafOfModules.{u+1} (ringCatSheaf (T.over U)))
    (B : Over V) (z : M.val.obj (op ((Over.map j).obj B)))
    (x : (SheafOfModules.dual M).val.obj (op ((Over.map j).obj B))) :
    let φ := sliceMapRingedMorphism T j
    let Φ := sliceMapRingedMorphism_modulePullbackIso T j
    let P := modulePullback (T.over U) (T.over V) φ
    letI : P.Monoidal := modulePullbackMonoidal _ _ φ
    evaluateSheafDualSection (T.over V) (P.obj M) B
      ((Φ.inv.app M).val.app (op B) z)
      ((monoidalInternalDualComparison P M).val.app (op B)
        ((Φ.inv.app (SheafOfModules.dual M)).val.app (op B) x)) =
      evaluateSheafDualSection (T.over U) M ((Over.map j).obj B) z x := by
  intro φ Φ P
  refine reindexEvaluationOfMate (T.over U) (T.over V) (Over.map j)
    (eqToIso (by rfl)) φ (sliceMapRingedMorphism_geometric_L T j) Φ ?_ ?_ M B z x
  · intro W c
    have e := sliceMapRingedMorphism_struct_underlying T j
    rw [RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id] at e
    have ee := congrArg (fun f => f.hom.app W) e
    exact ConcreteCategory.congr_hom ee c
  · refine ⟨SheafOfModules.overMap (ringCatSheaf T) j, Φ, rfl, HEq.rfl, ?_⟩
    intro X
    have h := sliceMapRingedMorphism_modulePullbackIso_mate T j X
    dsimp only at h
    dsimp only [φ, Φ]
    exact h

end HodgeAtoms.Stack
