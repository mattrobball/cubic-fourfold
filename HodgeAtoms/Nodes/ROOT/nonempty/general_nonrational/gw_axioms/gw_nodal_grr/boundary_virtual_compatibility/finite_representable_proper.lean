module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.«def».stack_layer.points.map

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A morphism over a scheme between separated finite-type Deligne–Mumford stacks that is
representable and finite on some étale presentation of every base change is proper. -/
theorem isProperMorphismDMStacks_of_holdsViaSome_isFinite
    {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (hfin : IsRepresentableWith (HoldsViaSome @IsFinite) p.left) :
    IsProperMorphismDMStacks hX hY p := by
  apply IsProperMorphismDMStacks.of_isClosedMap hX hY p
  intro T t
  obtain ⟨R, hR⟩ := hfin.2.2 T t
  classical
  let A : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace A)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  -- A homeomorphism between a scheme and the points of its presheaf of points.
  let sPH : ∀ (U : Scheme.{u}), U ≃ₜ Points (yoneda.obj U) := fun U =>
    let e1 : Points (yoneda.obj U) ≃ₜ StackPoints (schemeStack U) :=
      (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj U)).choose
    let e2 : U ≃ₜ StackPoints (schemeStack U) :=
      (isHomeomorph_stackPointsOfScheme_id U).homeomorph
    e2.trans e1.symm
  have sPH_apply : ∀ (U : Scheme.{u}) (u : U), sPH U u = schemePoint U u := by
    intro U u
    let e1 : Points (yoneda.obj U) ≃ₜ StackPoints (schemeStack U) :=
      (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj U)).choose
    let e2 : U ≃ₜ StackPoints (schemeStack U) :=
      (isHomeomorph_stackPointsOfScheme_id U).homeomorph
    have hspec1 := (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj U)).choose_spec
    change e1.symm (e2 u) = schemePoint U u
    have h2 : e2 u = e1 (schemePoint U u) := by
      change StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) u =
        (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj U)).choose
          (schemePoint U u)
      rw [show schemePoint U u = Points.mk ⟨Spec (U.residueField u),
        ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        U.fromSpecResidueField u⟩ from rfl]
      rw [hspec1]
      rfl
    rw [h2, Homeomorph.symm_apply_apply]
  have points_map_yoneda_map_isClosedMap :
      ∀ {X' T' : Scheme.{u}} (g : X' ⟶ T') [IsFinite g],
        IsClosedMap (Points.map (yoneda.map g)) := by
    intro X' T' g hg
    let eX := sPH X'
    let eT := sPH T'
    have hfun : Points.map (yoneda.map g) = fun x => eT (g (eX.symm x)) := by
      funext x
      obtain ⟨u, rfl⟩ := eX.surjective x
      rw [Homeomorph.symm_apply_apply]
      rw [sPH_apply, sPH_apply, schemePoint_map]
    rw [hfun]
    exact eT.isClosedMap.comp ((Scheme.Hom.isClosedMap g).comp eX.symm.isClosedMap)
  -- Closedness descends from an étale atlas of the representing algebraic space.
  obtain ⟨π, hfinite⟩ := hR
  let a : yoneda.obj π.U ⟶ R.space := π.a
  let g : π.U ⟶ T := yoneda.preimage (a ≫ R.toBase)
  have hgmap : yoneda.map g = a ≫ R.toBase := yoneda.map_preimage _
  haveI : IsFinite g := hfinite
  have hgclosed : IsClosedMap (Points.map (yoneda.map g)) :=
    points_map_yoneda_map_isClosedMap g
  have ha_surj : Function.Surjective (Points.map a) := by
    intro x
    obtain ⟨u, hu⟩ := etale_atlas_points_surjective A a π.isEtaleAtlas x
    exact ⟨schemePoint π.U u, hu⟩
  have ha_cont : Continuous (Points.map a) := pointsMap_continuous a
  have hbase_closed : IsClosedMap (Points.map R.toBase) := by
    intro C hC
    have hpre : (Points.map R.toBase) '' C =
        (Points.map (yoneda.map g)) '' ((Points.map a) ⁻¹' C) := by
      ext y
      constructor
      · rintro ⟨x, hxC, rfl⟩
        obtain ⟨z, rfl⟩ := ha_surj x
        refine ⟨z, hxC, ?_⟩
        have hcomp : Points.map (yoneda.map g) z =
            Points.map R.toBase (Points.map a z) := by
          rw [← pointsMap_comp, hgmap]
        exact hcomp
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Points.map a z, hz, ?_⟩
        have hcomp : Points.map (yoneda.map g) z =
            Points.map R.toBase (Points.map a z) := by
          rw [← pointsMap_comp, hgmap]
        exact hcomp.symm
    rw [hpre]
    exact hgclosed _ (hC.preimage ha_cont)
  let eA : Points A.obj ≃ₜ StackPoints (ofAlgSpace A) :=
    (points_space_agreement_homeomorph A).choose
  have heA : ∀ a0 : FieldPoint A.obj,
      eA (Points.mk a0) =
        (Quot.mk _
          (⟨a0.S, a0.isSpecOfField,
            (show ULift.{u + 1} (Discrete (A.obj.obj (op a0.S))) from ⟨⟨a0.x⟩⟩)⟩ :
            StackFieldPoint (ofAlgSpace A).toSchPseudofunctor) : StackPoints (ofAlgSpace A)) :=
    (points_space_agreement_homeomorph A).choose_spec
  let φ : StackInGroupoids.Hom (ofAlgSpace A) (twoFibreProductStack p.left t) :=
    R.bicategoricalEquivalence.hom
  let ψ : StackInGroupoids.Hom (twoFibreProductStack p.left t) (ofAlgSpace A) :=
    R.bicategoricalEquivalence.inv
  obtain ⟨eEq, heEq⟩ := closedStackPointsEquivalenceHomeomorph φ ψ
    ⟨R.bicategoricalEquivalence.unit.symm⟩ ⟨R.bicategoricalEquivalence.counit⟩
  let eAll : Points A.obj ≃ₜ StackPoints (twoFibreProductStack p.left t) := eA.trans eEq
  let Rproj : StackInGroupoids.Hom (ofAlgSpace A) (schemeStack T) :=
    ofPresheafHom R.toBase
  have hcomp : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) ∘
        stackPointsMap φ = stackPointsMap Rproj := by
    exact stackPointsMap_comp_of_iso φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) Rproj
      (show φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t ≅ Rproj from
        R.bicategoricalEquivalenceToBase)
  let eT : Points (yoneda.obj T) ≃ₜ StackPoints (schemeStack T) :=
    (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)).choose
  have heT : ∀ a0 : FieldPoint (yoneda.obj T),
      eT (Points.mk a0) =
        (Quot.mk _
          (⟨a0.S, a0.isSpecOfField,
            (show ULift.{u + 1} (Discrete (yoneda.obj T |>.obj (op a0.S))) from ⟨⟨a0.x⟩⟩)⟩ :
            StackFieldPoint (schemeStack T).toSchPseudofunctor) : StackPoints (schemeStack T)) :=
    (points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)).choose_spec
  have hmatch : ∀ x : Points A.obj,
      stackPointsMap Rproj (eA x) = eT (Points.map R.toBase x) := by
    intro x
    induction x using Points.ind with
    | mk a0 =>
      rw [heA, Points.map_mk, heT]
      rw [show stackPointsMap Rproj
          (Quot.mk _ (⟨a0.S, a0.isSpecOfField,
            (show ULift.{u + 1} (Discrete (A.obj.obj (op a0.S))) from ⟨⟨a0.x⟩⟩)⟩ :
            StackFieldPoint (ofAlgSpace A).toSchPseudofunctor)) =
          Quot.mk _ ⟨a0.S, a0.isSpecOfField,
            (Rproj.app ⟨op a0.S⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.obj.obj (op a0.S))) from ⟨⟨a0.x⟩⟩)⟩
          from stackPointsMap_mk Rproj a0.S a0.isSpecOfField _]
      rfl
  have hfun : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) =
      fun x => eT (Points.map R.toBase (eAll.symm x)) := by
    funext x
    obtain ⟨y, rfl⟩ := eAll.surjective x
    rw [Homeomorph.symm_apply_apply]
    change stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)
      (eEq (eA y)) = eT (Points.map R.toBase y)
    rw [heEq]
    change (stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) ∘
      stackPointsMap φ) (eA y) = eT (Points.map R.toBase y)
    rw [hcomp]
    exact hmatch y
  rw [hfun]
  exact eT.isClosedMap.comp (hbase_closed.comp eAll.symm.isClosedMap)

end HodgeAtoms.Stack
