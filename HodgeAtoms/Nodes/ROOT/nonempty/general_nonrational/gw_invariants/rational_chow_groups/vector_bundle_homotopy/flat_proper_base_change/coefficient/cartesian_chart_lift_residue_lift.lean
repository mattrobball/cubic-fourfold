module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.field_case
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
public import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
public import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
public import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_residue_lift_reassoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_residue_lift_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The residue-field point of `UT` at `fT c`, followed by the chart `aT`, the
inclusion of `T` and `g`, lands in the reduced image `V` of `W` under `p`:
its point maps to `ηV`. Step of `cartesian_chart_lift_residue`. -/
@[blueprint "cartesian_chart_lift_residue_lift"]
theorem cartesianChartLift_residue_lift {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (W : IntegralClosedSubstack X)
    (T : IntegralClosedSubstack Y')
    (UW : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (UT : Scheme.{u})
    (aT : StackInGroupoids.Hom (schemeStack UT) T.W.toStack)
    (C : Scheme.{u})
    (fW : C ⟶ UW) (fT : C ⟶ UT)
    (c : C)
    (rWT : StackInGroupoids.Hom (schemeStack C)
      (twoFibreProductStack
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
    (hcompatWTW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
      ((HodgeAtoms.schemeStackMap fW).vcomp aW)))
    (hcompatWTT : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)))
      ((HodgeAtoms.schemeStackMap fT).vcomp aT)))
    (ηW : dmFiniteTypeProperStacks.points W.W.toStack)
    (ηV : dmFiniteTypeProperStacks.points
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack)
    (eWV : stackPointsMap p.left (W.W.pointsMap ηW) =
      (Classical.choose (reducedImageFactorization hX hY p hp W)).W.pointsMap ηV)
    (hwc : StackPoints.ofScheme aW (fW c) = ηW) :
    ∃ rV : StackInGroupoids.Hom
        (schemeStack (Spec (UT.residueField (fT c))))
        (Classical.choose (reducedImageFactorization hX hY p hp W)).W.toStack,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rV.vcomp
          ((Classical.choose (reducedImageFactorization hX hY p hp W)).W.inclusionOver Y).left)
        ((((HodgeAtoms.schemeStackMap (UT.fromSpecResidueField (fT c))).vcomp aT).vcomp
            (T.W.inclusionOver Y').left).vcomp g.left)) ∧
      StackPoints.ofScheme rV (IsLocalRing.closedPoint _) = ηV := by
  let Vint := Classical.choose (reducedImageFactorization hX hY p hp W)
  let V : ClosedSubstack Y.X := Vint.W
  let fromSpec := UT.fromSpecResidueField (fT c)
  let βT : StackInGroupoids.Hom T.W.toStack Y.X :=
    (T.W.inclusionOver Y').left.vcomp g.left
  let ψT : StackInGroupoids.Hom (schemeStack UT) Y.X := aT.vcomp βT
  let φ : StackInGroupoids.Hom (schemeStack (Spec (UT.residueField (fT c)))) Y.X :=
    (HodgeAtoms.schemeStackMap fromSpec).vcomp ψT
  let φ_stmt : StackInGroupoids.Hom (schemeStack (Spec (UT.residueField (fT c)))) Y.X :=
    (((HodgeAtoms.schemeStackMap fromSpec).vcomp aT).vcomp
      (T.W.inclusionOver Y').left).vcomp g.left
  have hptY : StackPoints.ofScheme φ (IsLocalRing.closedPoint _) = V.pointsMap ηV :=
    cartesianChartLift_residue_lift_point hX hY hY' p hp g hg W T UW aW UT aT C fW fT c
      rWT hcompatWTW hcompatWTT ηW ηV eWV hwc
  -- Reassoc returns a HomCategory 2-cell; `.as` is the underlying Modification.
  -- Endpoints match φ_stmt / φ because ≫ is StrongTrans.vcomp.
  have hφ_mod : Nonempty (Pseudofunctor.StrongTrans.Modification φ_stmt φ) := by
    change Nonempty (Pseudofunctor.StrongTrans.Modification
      ((((HodgeAtoms.schemeStackMap fromSpec) ≫ aT) ≫
          (T.W.inclusionOver Y').left) ≫ g.left)
      ((HodgeAtoms.schemeStackMap fromSpec) ≫
        (aT ≫ ((T.W.inclusionOver Y').left ≫ g.left))))
    obtain ⟨m⟩ := cartesianChartLift_residue_lift_reassoc
      (HodgeAtoms.schemeStackMap fromSpec) aT
      (T.W.inclusionOver Y').left g.left
    exact ⟨m.as⟩
  have hpeel : StackPoints.ofScheme φ (IsLocalRing.closedPoint _) =
      StackPoints.ofScheme ψT (fT c) := by
    have h2 : StackPoints.ofScheme φ (IsLocalRing.closedPoint _) =
        StackPoints.ofScheme ψT (fromSpec (IsLocalRing.closedPoint _)) := by
      change StackPoints.ofScheme
          ((HodgeAtoms.schemeStackMap fromSpec).vcomp ψT) _ = _
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp ψT fromSpec (IsLocalRing.closedPoint _)
    have hpt : fromSpec (IsLocalRing.closedPoint _) = fT c :=
      UT.fromSpecResidueField_apply (fT c) (IsLocalRing.closedPoint _)
    exact h2.trans (congrArg (StackPoints.ofScheme ψT) hpt)
  have : IsReduced (Spec (UT.residueField (fT c))) := inferInstance
  have hfield : ∀ (S : Scheme.{u}), IsSpecOfField S →
      ∀ gS : (schemeStack (Spec (UT.residueField (fT c)))).toSchPseudofunctor.obj ⟨op S⟩,
        V.objects.prop ⟨op S⟩ ((φ.app ⟨op S⟩).toFunctor.obj gS) := by
    intro S hSfield gS
    obtain ⟨K0, hK0, ⟨eS⟩⟩ := hSfield
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K0 _ hK0.nontrivial
    let hS' : IsSpecOfField S := ⟨K0, hK0, ⟨eS⟩⟩
    let s : S := eS.inv.base ⟨I, hI.isPrime⟩
    refine ClosedSubstack.mem_of_isSpecOfField_of_points V hS' _ s ?_
    have hobj :
        (φ.app ⟨op S⟩).toFunctor.obj gS =
          (ψT.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ UT)) from
              ⟨⟨gS.down.as ≫ fromSpec⟩⟩) := by
      change (((HodgeAtoms.schemeStackMap fromSpec).vcomp ψT).app ⟨op S⟩).toFunctor.obj gS = _
      simp only [HodgeAtoms.schemeStackMap_def]
      rfl
    have hpt : StackPoints.ofObj ((φ.app ⟨op S⟩).toFunctor.obj gS) s =
        StackPoints.ofScheme φ (IsLocalRing.closedPoint _) := by
      rw [hobj, StackPoints.ofObj_app_schemeMap ψT _ s]
      have hbase : (gS.down.as ≫ fromSpec) s = fT c :=
        UT.fromSpecResidueField_apply (fT c) _
      rw [hbase, hpeel]
    rw [hpt, hptY]
    exact ⟨ηV, rfl⟩
  have hmem : ∀ (Tloc : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack (Spec (UT.residueField (fT c)))).toSchPseudofunctor.obj Tloc),
      V.objects.prop Tloc ((φ.app Tloc).toFunctor.obj w) :=
    fun Tloc w => ClosedSubstack.map_mem_of_isReduced_of_fieldPoints φ V hfield Tloc w
  let rV := V.lift φ hmem
  refine ⟨rV, ?_, ?_⟩
  · have heq : (rV.vcomp (V.inclusionOver Y).left) = φ :=
      ClosedSubstack.lift_comp_inclusion V φ hmem
    refine nonempty_modification_trans (nonempty_modification_of_eq heq)
      (nonempty_modification_symm_stack hφ_mod)
  · have heq : (rV.vcomp (V.inclusionOver Y).left) = φ :=
      ClosedSubstack.lift_comp_inclusion V φ hmem
    have hmap := ClosedSubstack.pointsMap_ofScheme Y V
      (Spec (UT.residueField (fT c))) rV (IsLocalRing.closedPoint _)
    have hpts :
        V.pointsMap (StackPoints.ofScheme rV (IsLocalRing.closedPoint _)) =
        V.pointsMap ηV := by
      rw [heq] at hmap
      exact hmap.trans hptY
    exact V.pointsMap_injective hpts

end HodgeAtoms.Stack
