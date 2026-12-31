module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.field_case
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The residue-field point of `a` lifts to `T`: since `a` maps to the
generic point of `T`, its residue field point factors through the inclusion
of `T` into `Y'`, generically. This is the lift used in
`stack_flat_proper_atlas_pullback_weighted_identity`; it needs only that the
point of `a` is a generic point image in `T`, no cartesian square. -/
@[blueprint "stack_flat_proper_atlas_weighted_generic_lift"]
theorem atlasWeightedGenericLift {K : Type u} [Field K]
    {Y' : StackOver (Spec (CommRingCat.of K))}
    (T : IntegralClosedSubstack Y')
    (A : Scheme.{u}) (a : A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (ha : IsSubstackGenericPointImage Y'.X T.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a)) :
    ∃ rT : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.W.toStack,
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
          (rT.vcomp (T.W.inclusionOver Y').left)
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)) ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme T.W.toStack
            (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
          Set.univ := by
  obtain ⟨S0, t0, x0, hgen0, heq0⟩ := ha
  set ψ := A.fromSpecResidueField a with hψ
  set φ := (HodgeAtoms.schemeStackMap ψ).vcomp rA with hφ
  -- Every field object of `φ` lies in `T`: its point is the point of `a`, which
  -- by `ha` is the image of the generic point of `T`.
  have hfield : ∀ (S : Scheme.{u}), IsSpecOfField S →
      ∀ g : (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor.obj
        ⟨op S⟩, T.W.objects.prop ⟨op S⟩ ((φ.app ⟨op S⟩).toFunctor.obj g) := by
    intro S hS g
    obtain ⟨K, hK, ⟨eS⟩⟩ := hS
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    let hS' : IsSpecOfField S := ⟨K, hK, ⟨eS⟩⟩
    let s : S := eS.inv.base ⟨I, hI.isPrime⟩
    refine ClosedSubstack.mem_of_isSpecOfField_of_points T.W hS' _ s ?_
    have hpt : StackPoints.ofObj ((φ.app ⟨op S⟩).toFunctor.obj g) s =
        StackPoints.ofScheme rA a := by
      have hobj : (φ.app ⟨op S⟩).toFunctor.obj g =
          (rA.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ A)) from ⟨⟨g.down.as ≫ ψ⟩⟩) := by
        rfl
      rw [hobj, StackPoints.ofObj_app_schemeMap rA (g.down.as ≫ ψ) s]
      congr 1
      exact A.fromSpecResidueField_apply a _
    rw [hpt]
    refine ⟨StackPoints.ofScheme t0 x0, ?_⟩
    rw [ClosedSubstack.pointsMap_ofScheme Y' T.W, ← dmFiniteTypeProperStacks_pointOfScheme,
      ← dmFiniteTypeProperStacks_pointOfScheme]
    exact heq0
  haveI : IsReduced (Spec (CommRingCat.of (A.residueField a))) := inferInstance
  have hmem : ∀ (Tloc : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor.obj
        Tloc), T.W.objects.prop Tloc ((φ.app Tloc).toFunctor.obj w) :=
    fun Tloc w => ClosedSubstack.map_mem_of_isReduced_of_fieldPoints φ T.W hfield Tloc w
  have hEq : (T.W.lift φ hmem).vcomp (T.W.inclusionOver Y').left = φ :=
    ClosedSubstack.lift_comp_inclusion T.W φ hmem
  refine ⟨T.W.lift φ hmem, ?_, ?_⟩
  · letI : Category (Pseudofunctor.StrongTrans
        (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor
        Y'.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    exact ⟨Eq.ndrec (motive := fun z => @Iso _ Pseudofunctor.StrongTrans.homCategory z φ)
      (Iso.refl φ) hEq.symm⟩
  · have hptT : T.W.pointsMap
        (dmFiniteTypeProperStacks.pointOfScheme T.W.toStack
          (Spec (CommRingCat.of (A.residueField a))) (T.W.lift φ hmem)
          (IsLocalRing.closedPoint _)) =
        T.W.pointsMap
          (dmFiniteTypeProperStacks.pointOfScheme T.W.toStack S0 t0 x0) := by
      have h1 : T.W.pointsMap
          (dmFiniteTypeProperStacks.pointOfScheme T.W.toStack
            (Spec (CommRingCat.of (A.residueField a))) (T.W.lift φ hmem)
            (IsLocalRing.closedPoint _)) =
          StackPoints.ofScheme φ (IsLocalRing.closedPoint _) := by
        show T.W.pointsMap (StackPoints.ofScheme (T.W.lift φ hmem)
          (IsLocalRing.closedPoint _)) = _
        exact (ClosedSubstack.pointsMap_ofScheme Y' T.W _ _ _).trans
          (congrArg (fun q => StackPoints.ofScheme q _) hEq)
      have h2 : T.W.pointsMap
          (dmFiniteTypeProperStacks.pointOfScheme T.W.toStack S0 t0 x0) =
          StackPoints.ofScheme (t0.vcomp (T.W.inclusionOver Y').left) x0 := by
        show T.W.pointsMap (StackPoints.ofScheme t0 x0) = _
        exact ClosedSubstack.pointsMap_ofScheme Y' T.W S0 t0 x0
      rw [h1, h2]
      have hcomp : StackPoints.ofScheme φ (IsLocalRing.closedPoint _) =
          StackPoints.ofScheme rA a := by
        rw [hφ, hψ, HodgeAtoms.schemeStackMap_def]
        refine (StackPoints.ofScheme_precomp rA (A.fromSpecResidueField a) _).trans ?_
        congr 1
        exact A.fromSpecResidueField_apply a _
      rw [hcomp]
      show dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a =
        dmFiniteTypeProperStacks.pointOfScheme Y'.X S0
          (t0.vcomp (T.W.inclusionOver Y').left) x0
      exact heq0.symm
    have heqPt := ClosedSubstack.pointsMap_injective T.W hptT
    rw [heqPt]
    exact hgen0


end HodgeAtoms.Stack
