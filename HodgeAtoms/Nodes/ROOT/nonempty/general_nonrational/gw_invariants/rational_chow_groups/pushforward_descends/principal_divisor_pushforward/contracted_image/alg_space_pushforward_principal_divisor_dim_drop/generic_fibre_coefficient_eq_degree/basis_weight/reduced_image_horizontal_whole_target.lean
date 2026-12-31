module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_fiber_main_component.main_component_dimension_dense_open

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The scheme point of the generic point of an integral scheme `B` is a generic point
of the point space of `h_B`: `schemePoint B` is continuous and surjective, and the
generic point of `B` specializes to every point of `B`. Step of
`reduced_image_horizontal_whole_target`. -/
private theorem reducedImageHorizontal_schemePoint_generic (B : Scheme.{u})
    [IsIntegral B] :
    IsGenericPoint (schemePoint B (genericPoint B)) Set.univ := by
  have hsurj : Function.Surjective (schemePoint B) := by
    intro x
    induction x using Points.ind with
    | mk a =>
      obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
      let _ := hK.toField
      let e : a.S ≅ Spec (CommRingCat.of K) := eK
      let morOf : a.S ⟶ B := a.x
      let f : Spec (CommRingCat.of K) ⟶ B := e.inv ≫ morOf
      obtain ⟨hsuba, hnea⟩ := isSpecOfField_subsingleton a.isSpecOfField
      letI := hnea
      letI := hsuba
      refine ⟨morOf (Classical.arbitrary a.S), ?_⟩
      have hu2 : morOf (Classical.arbitrary a.S) = f (IsLocalRing.closedPoint K) := by
        have h1 : (Classical.arbitrary a.S) = e.inv (IsLocalRing.closedPoint K) :=
          Subsingleton.elim _ _
        show morOf _ = (e.inv ≫ morOf) _
        rw [h1]
        rfl
      rw [hu2, schemePoint_eq]
      apply Points.sound
      refine ⟨a.S, a.isSpecOfField,
        e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField
          (AlgebraicGeometry.Scheme.stalkClosedPointTo f)), 𝟙 a.S, ?_⟩
      have hmor : (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField
            (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
            B.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = morOf := by
        calc (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField
                (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
                B.fromSpecResidueField (f (IsLocalRing.closedPoint K))
            = e.hom ≫ (Spec.map (AlgebraicGeometry.Scheme.descResidueField
                (AlgebraicGeometry.Scheme.stalkClosedPointTo f)) ≫
                B.fromSpecResidueField (f (IsLocalRing.closedPoint K))) :=
              Category.assoc _ _ _
          _ = e.hom ≫ f := by
              rw [AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
          _ = morOf := by
              show e.hom ≫ e.inv ≫ morOf = _
              rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      show (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField
            (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
            B.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = 𝟙 a.S ≫ morOf
      rw [Category.id_comp]
      exact hmor
  have hcont : Continuous (schemePoint B) := by
    have hfun : schemePoint B =
        fun y : B => Points.map (𝟙 (yoneda.obj B)) (schemePoint B y) :=
      funext fun y => (pointsMap_id _ _).symm
    rw [hfun]
    exact continuous_iSup_rng (i := B)
      (continuous_iSup_rng (i := 𝟙 (yoneda.obj B)) continuous_coinduced_rng)
  have hgen : ∀ s : B, schemePoint B (genericPoint B) ⤳ schemePoint B s :=
    fun s => ((genericPoint_spec B).specializes (Set.mem_univ s)).map hcont
  rw [isGenericPoint_iff_specializes]
  intro y
  obtain ⟨s, rfl⟩ := hsurj y
  exact ⟨fun _ => Set.mem_univ _, fun _ => hgen s⟩

/-- For the integral target algebraic space `M₂` with dense chart `B`: the specified
residue-field point of the generic point of `B` is a generic point of the whole stack
point space, that point space is irreducible, and its generic point is unique. Step of
`reduced_image_horizontal_whole_target`. -/
private theorem reducedImageHorizontal_generic_irreducible_unique {K : Type u} [Field K]
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_dense : DenseRange (Points.map jB)) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
        (@StackPoints.ofScheme (Spec (B.residueField (genericPoint B)))
          (StackOver.ofAlgSpace M₂).X
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) (genericPoint _)) Set.univ ∧
      @IrreducibleSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X)
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X) ∧
      ∀ {a b : dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X},
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
          a Set.univ →
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
          b Set.univ →
        a = b := by
  obtain ⟨e, he⟩ := points_space_agreement_homeomorph M₂.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M₂.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M₂.left)
  -- The field point of `M₂` given by the generic point of `B` through `jB`.
  let aB : FieldPoint M₂.left.obj :=
    ⟨Spec (B.residueField (genericPoint B)),
      IsSpecOfField.ofSpec _ (Field.toIsField _),
      jB.app _ (B.fromSpecResidueField (genericPoint B))⟩
  have hmap : Points.map jB (schemePoint B (genericPoint B)) = Points.mk aB := by
    rw [schemePoint_eq, Points.map_mk]
  have hgenM : IsGenericPoint (Points.mk aB) Set.univ := by
    have h1 := (reducedImageHorizontal_schemePoint_generic B).image
      (pointsMap_continuous jB)
    rw [hmap, Set.image_univ] at h1
    rwa [hjB_dense.closure_range] at h1
  have hgenStack : IsGenericPoint (e (Points.mk aB)) Set.univ := by
    have h2 := hgenM.image e.continuous
    rwa [Set.image_univ, e.surjective.range_eq, closure_univ] at h2
  have hpspec : e (Points.mk aB) =
      (@StackPoints.ofScheme (Spec (B.residueField (genericPoint B)))
        (StackOver.ofAlgSpace M₂).X
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))
        (genericPoint _)) := by
    have step1 :
        (@StackPoints.ofScheme (Spec (B.residueField (genericPoint B)))
          (StackOver.ofAlgSpace M₂).X
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))
          (genericPoint _)) =
        StackPoints.ofObj
          (((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
            ⟨op (Spec (B.residueField (genericPoint B)))⟩).toFunctor.obj
            (show ULift.{u + 1}
              (Discrete (Spec (B.residueField (genericPoint B)) ⟶
                Spec (B.residueField (genericPoint B)))) from ⟨⟨𝟙 _⟩⟩))
          (genericPoint _) :=
      StackPoints.ofScheme_eq_ofObj _ _
    have step2 :
        StackPoints.ofObj
          (((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
            ⟨op (Spec (B.residueField (genericPoint B)))⟩).toFunctor.obj
            (show ULift.{u + 1}
              (Discrete (Spec (B.residueField (genericPoint B)) ⟶
                Spec (B.residueField (genericPoint B)))) from ⟨⟨𝟙 _⟩⟩))
          (genericPoint _) =
        (Quot.mk _ ⟨aB.S, aB.isSpecOfField,
          (show ULift.{u + 1} (Discrete (M₂.left.obj.obj (op aB.S))) from
            ⟨⟨aB.x⟩⟩)⟩ : StackPoints (ofAlgSpace M₂.left)) := by
      refine (StackPoints.ofObj_eq_quot_mk _ _).trans ?_
      apply Quot.sound
      refine ⟨Spec ((Spec (B.residueField (genericPoint B))).residueField (genericPoint _)),
        ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        (Spec (B.residueField (genericPoint B))).fromSpecResidueField (genericPoint _), ?_⟩
      refine ⟨eqToIso ?_⟩
      change ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M₂.left.obj).map
            (𝟙 _).op.toLoc).toFunctor.obj
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M₂.left.obj).map
            ((Spec (B.residueField (genericPoint B))).fromSpecResidueField
              (genericPoint _)).op.toLoc).toFunctor.obj
            (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
              ⟨op (Spec (B.residueField (genericPoint B)))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)) =
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M₂.left.obj).map
          ((Spec (B.residueField (genericPoint B))).fromSpecResidueField
            (genericPoint _)).op.toLoc).toFunctor.obj ⟨⟨aB.x⟩⟩
      apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (op (Spec ((Spec (B.residueField (genericPoint B))).residueField
          (genericPoint _))))).injective
      rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj,
        CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj]
      have hq : (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (op (Spec (B.residueField (genericPoint B)))))
          (((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
            ⟨op (Spec (B.residueField (genericPoint B)))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩) =
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app _
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
              (op (Spec (B.residueField (genericPoint B))))
              (⟨⟨𝟙 (Spec (B.residueField (genericPoint B)))⟩⟩ :
                ULift.{u + 1} (Discrete (Spec (B.residueField (genericPoint B)) ⟶
                  Spec (B.residueField (genericPoint B)))))) :=
        CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
      have hR : (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (op (Spec ((Spec (B.residueField (genericPoint B))).residueField
              (genericPoint _)))))
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M₂.left.obj).map
            ((Spec (B.residueField (genericPoint B))).fromSpecResidueField
              (genericPoint _)).op.toLoc).toFunctor.obj ⟨⟨aB.x⟩⟩) =
          M₂.left.obj.map ((Spec (B.residueField (genericPoint B))).fromSpecResidueField
            (genericPoint _)).op.toLoc.as aB.x :=
        CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj _ _
      rw [hq, hR]
      simp
      change M₂.left.obj.map
            ((Spec (B.residueField (genericPoint B))).fromSpecResidueField
              (genericPoint _)).op
          (jB.app _ (𝟙 _ ≫ B.fromSpecResidueField (genericPoint B))) =
        M₂.left.obj.map
          ((Spec (B.residueField (genericPoint B))).fromSpecResidueField
            (genericPoint _)).op aB.x
      simp
      rfl
    exact (he aB).trans (step1.trans step2).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← hpspec]
    exact hgenStack
  · exact e.irreducibleSpace_iff.mp hM₂_int.2.2
  · intro a b ha hb
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X
    exact (rationalCycleBasisT0 (StackOver.ofAlgSpace M₂) hM₂ a b
      (hb.def.trans ha.def.symm)).symm

/-- The target algebraic space `M₂` has a whole integral closed substack of dimension
`k`, the point corresponding to the generic point of `B` is generic in the point space
of the target stack, and that point space is irreducible. Step of
`reduced_image_horizontal`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_whole_target"]
theorem genericFibre_basisWeight_reducedImage_horizontal_wholeTarget {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞)) :
    ∃ W₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂),
      W₂.W.objects.prop = ⊤ ∧
      W₂.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
        (@StackPoints.ofScheme (Spec (B.residueField (genericPoint B)))
          (StackOver.ofAlgSpace M₂).X
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) (genericPoint _)) Set.univ ∧
      @IrreducibleSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X)
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X) ∧
      ∀ {a b : dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X},
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
          a Set.univ →
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
          b Set.univ →
        a = b := by
  obtain ⟨hgen, hirrPts, hunique⟩ :=
    reducedImageHorizontal_generic_irreducible_unique M₂ hM₂ hM₂_int B jB hB_ne
      hjB_dense
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
    dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X
  have hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology
      (StackOver.ofAlgSpace M₂).X) Set.univ :=
    hirrPts.isIrreducible_univ
  obtain ⟨W₂, hW₂mem⟩ :=
    exists_integralClosedSubstack_of_isClosed_of_isIrreducible
      (StackOver.ofAlgSpace M₂) hM₂ Set.univ isClosed_univ hTirr
  have hTop : W₂.W.objects.prop = ⊤ := by
    obtain ⟨U, a, ha⟩ := M₂.left.property.exists_etaleAtlas
    let πpres : EtalePresentation M₂.left.obj := ⟨U, a, ha⟩
    have hred : IsReduced U := hM₂_int.2.1 πpres
    let p : StackInGroupoids.Hom (schemeStack U) (StackOver.ofAlgSpace M₂).X :=
      HodgeAtoms.Stack.ofPresheafHom a
    have hpRep := etalePresentation_representable πpres
    have hpE : IsRepresentableWith (HoldsViaSome @Etale) p := hpRep.1
    have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p := hpRep.2
    have hmemU : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (t : (schemeStack U).toSchPseudofunctor.obj T),
        W₂.W.objects.prop T ((p.app T).toFunctor.obj t) := by
      intro T t
      haveI : IsReduced U := hred
      refine ClosedSubstack.map_mem_of_isReduced_of_fieldPoints p W₂.W ?_ T t
      intro S hS g
      let afp : StackFieldPoint (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        ⟨S, hS, (p.app ⟨op S⟩).toFunctor.obj g⟩
      have hmem := (hW₂mem afp).mpr (Set.mem_univ _)
      exact hmem
    apply eq_top_iff.mpr
    intro T w _
    have hmem := ClosedSubstack.map_mem_of_etaleAtlas p hpE hpS
      (Pseudofunctor.StrongTrans.id _) W₂.W hmemU T w
    exact hmem
  have hdim : topologicalKrullDim B = W₂.dimension :=
    chowFiberMainComponent_mainComponentDimensionDenseOpen M₂ W₂
      (W₂.W.pointsMap_surjective_of_objects_top hTop) B jB hjB_open hjB_dense
  refine ⟨W₂, hTop, ?_, hgen, hirrPts, hunique⟩
  exact hdim.symm.trans hB_dim

end HodgeAtoms.Stack
