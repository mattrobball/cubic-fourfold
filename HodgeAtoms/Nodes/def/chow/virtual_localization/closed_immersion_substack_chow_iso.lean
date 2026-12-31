module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.strong_trans_iso_app_obj

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion `f : X ⟶ Y` of stacks over a base scheme factors as a fibrewise
equivalence onto a closed substack followed by its inclusion. -/
theorem exists_closedSubstack_of_isClosedImmersion {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) (hf : IsClosedImmersion f.left) :
    ∃ (Z : ClosedSubstack Y.X) (e : StackOver.Hom X (Z.toStackOver Y)),
      (∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso (_ ⟶ _) Pseudofunctor.StrongTrans.homCategory
        (Pseudofunctor.StrongTrans.vcomp e.left (Z.inclusionOver Y).left) f.left) := by
  obtain ⟨Z, e, he, hcomp, -⟩ := closedSubstack_of_stackClosedImmersion f hf
  refine ⟨Z, e, fun U => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he U.unop, ?_⟩
  have hleft :
      @CategoryStruct.comp (Over (schemeStack B)) _ X.toOver (Z.toStackOver Y).toOver
        Y.toOver e (Z.inclusionOver Y) = f := hcomp
  exact ⟨eqToIso (congrArg CategoryTheory.Over.Hom.left hleft)⟩

/-- Proper pushforward of rational Chow groups along a fibrewise equivalence of separated
finite-type Deligne–Mumford stacks over a field is bijective. -/
theorem chowProperPushforward_bijective_of_fiberwiseEquiv {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv) (k : ℤ) :
    Function.Bijective (chowProperPushforward K k hX hY e
      (equiv_isProper_flat_pureDimensionZero hX hY e he).1) := by
  obtain ⟨hp, hf, hd⟩ := equiv_isProper_flat_pureDimensionZero hX hY e he
  have hpush : chowProperPushforward K k hX hY e hp =
      chowProperPushforward K k hX hY e
        (equiv_isProper_flat_pureDimensionZero hX hY e he).1 := rfl
  rw [← hpush]
  have hflat := chowProperPushforward_flatPullback_of_equiv (K := K) hX hY e he hp hf hd k
  have hpull := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hX hY e
    (fun S => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he S) hp hf hd k
  constructor
  · intro a b hab
    have h1 := congrArg
      (fun z => rationalChowReindex (X := X.X) (Int.add_zero k)
        (rationalChowFlatPullback hX hY e hf 0 hd k z)) hab
    rw [hpull a, hpull b] at h1
    exact h1
  · intro b
    exact ⟨rationalChowReindex (Int.add_zero k)
      (rationalChowFlatPullback hX hY e hf 0 hd k b), hflat b⟩

/-- The point map of a closed substack is surjective when every geometric point of the ambient
stack lifts to the closed substack over its own field. -/
theorem closedSubstack_pointsMap_range_eq_univ_of_geometricPoint_surjective
    {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (Z : ClosedSubstack Y.X)
    (hsurj : ∀ y : GeometricPoint Y.X,
      ∃ x : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of y.K))) (Z.toStackOver Y).X,
        Nonempty (@Iso (_ ⟶ _) Pseudofunctor.StrongTrans.homCategory
          (Pseudofunctor.StrongTrans.vcomp x (Z.inclusionOver Y).left) y.point)) :
    Set.range (ClosedSubstack.pointsMap Z) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun p => ?_
  induction p using StackPoints.ind with
  | h a =>
    obtain ⟨K0, hK0, ⟨eS⟩⟩ := a.isSpecOfField
    let _ : Field K0 := hK0.toField
    let Kbar := AlgebraicClosure K0
    let Sbar := Spec (CommRingCat.of Kbar)
    let fRing : CommRingCat.of K0 ⟶ CommRingCat.of Kbar :=
      CommRingCat.ofHom (algebraMap K0 Kbar)
    let fSch : Sbar ⟶ a.S := Spec.map fRing ≫ eS.inv
    let xbar : Y.X.toSchPseudofunctor.obj ⟨op Sbar⟩ :=
      (Y.X.toSchPseudofunctor.map fSch.op.toLoc).toFunctor.obj a.x
    let pYHom : StackInGroupoids.Hom (schemeStack Sbar) Y.X :=
      (StackInGroupoids.yonedaEquiv Sbar Y.X).inverse.obj xbar
    have hy : Nonempty ((pYHom.app ⟨op Sbar⟩).toFunctor.obj ⟨⟨𝟙 Sbar⟩⟩ ≅ xbar) := by
      refine ⟨eqToIso (yonedaEquiv_inverse_obj Sbar Sbar Y.X xbar (𝟙 Sbar)) ≪≫ ?_⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId (.mk (op Sbar)))).app xbar
    let y : GeometricPoint Y.X := { K := Kbar, point := pYHom }
    obtain ⟨xZ, ⟨η⟩⟩ := hsurj y
    let idObj : (schemeStack Sbar).toSchPseudofunctor.obj ⟨op Sbar⟩ := ⟨⟨𝟙 Sbar⟩⟩
    let z : (Z.toStackOver Y).X.toSchPseudofunctor.obj ⟨op Sbar⟩ :=
      (xZ.app ⟨op Sbar⟩).toFunctor.obj idObj
    let hSbar : IsSpecOfField Sbar :=
      ⟨CommRingCat.of Kbar, Field.toIsField Kbar, ⟨Iso.refl _⟩⟩
    have hcomp : (((xZ.vcomp (Z.inclusionOver Y).left).app ⟨op Sbar⟩).toFunctor.obj
        idObj) ≅ (y.point.app ⟨op Sbar⟩).toFunctor.obj idObj :=
      (strongTrans_iso_app_obj η idObj).some
    have hz : z.obj ≅ xbar := by
      let h1 : (((xZ.vcomp (Z.inclusionOver Y).left).app ⟨op Sbar⟩).toFunctor.obj
          idObj) ≅ xbar := hcomp ≪≫ hy.some
      exact h1
    refine ⟨Quot.mk _ ⟨Sbar, hSbar, z⟩, ?_⟩
    have hpm : Z.pointsMap (Quot.mk _ ⟨Sbar, hSbar, z⟩) =
        Quot.mk _ ⟨Sbar, hSbar, z.obj⟩ :=
      ClosedSubstack.pointsMap_mk Z Sbar hSbar z
    refine hpm.trans ?_
    refine StackPoints.mk_eq_of_pullback_iso (X := Y.X) (x := z.obj) (y := a.x)
      hSbar a.isSpecOfField hSbar (𝟙 Sbar) fSch ?_
    exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId (.mk (op Sbar)))).app z.obj ≪≫ hz

/-- Every integral closed substack of the ambient stack is contained in a closed substack whose
point map is surjective. -/
theorem integralClosedSubstack_le_of_closedSubstack_pointsMap_range_eq_univ
    {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (Z : ClosedSubstack Y.X)
    (hZ : Set.range (ClosedSubstack.pointsMap Z) = Set.univ)
    (W : IntegralSubstack.IntegralClosedSubstack Y) : W.W ≤ Z :=
  integralClosedSubstack_le_of_range_points_subset W Z (by rw [hZ]; exact Set.subset_univ _)

/-- If a closed immersion factors through a closed substack via a fibrewise equivalence, geometric
point surjectivity of the closed immersion implies geometric point surjectivity of the inclusion
of the closed substack. -/
theorem closedSubstack_geometricPoint_surjective_of_factor
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (Z : ClosedSubstack Y.X) (e : StackOver.Hom X (Z.toStackOver Y))
    (f : StackOver.Hom X Y)
    (hcomp : @CategoryStruct.comp
      (Over (schemeStack (Spec (CommRingCat.of K)))) _
      X.toOver (Z.toStackOver Y).toOver Y.toOver e (Z.inclusionOver Y) = f)
    (hsurj : ∀ y : GeometricPoint Y.X,
      ∃ x : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of y.K))) X.X,
        Nonempty (@Iso (_ ⟶ _) Pseudofunctor.StrongTrans.homCategory
          (Pseudofunctor.StrongTrans.vcomp x f.left) y.point)) :
    ∀ y : GeometricPoint Y.X,
      ∃ x : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of y.K)))
          (Z.toStackOver Y).X,
        Nonempty (@Iso (_ ⟶ _) Pseudofunctor.StrongTrans.homCategory
          (Pseudofunctor.StrongTrans.vcomp x (Z.inclusionOver Y).left) y.point) := by
  intro y
  obtain ⟨x, ⟨η⟩⟩ := hsurj y
  refine ⟨Pseudofunctor.StrongTrans.vcomp x e.left, ?_⟩
  letI : Category (Pseudofunctor.StrongTrans
      (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor
      Y.toOver.left.toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.homCategory
  have hleft : Pseudofunctor.StrongTrans.vcomp e.left (Z.inclusionOver Y).left = f.left :=
    congrArg CategoryTheory.Over.Hom.left hcomp
  exact ⟨(eqToIso (strongTrans_vcomp_assoc x e.left (Z.inclusionOver Y).left)).trans
    (eqToIso (congrArg (fun g => Pseudofunctor.StrongTrans.vcomp x g) hleft)) ≪≫ η⟩

/-- Proper pushforward along a closed substack whose point map is surjective is surjective on
rational Chow groups. -/
theorem chowProperPushforward_surjective_of_closedSubstack_pointsMap_range_eq_univ
    {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y) (Z : ClosedSubstack Y.X)
    (hZrange : Set.range (ClosedSubstack.pointsMap Z) = Set.univ) (k : ℤ)
    (hZ : IsSeparatedDMFiniteType (Z.toStackOver Y))
    (hi : IsProperMorphismDMStacks hZ hY (Z.inclusionOver Y)) :
    Function.Surjective (chowProperPushforward K k hZ hY (Z.inclusionOver Y) hi) := by
  obtain ⟨hZ', hU', hi', hjflat, hjdim, hjopen, hloc⟩ := chowLocalizationSequence Y Z hY
  have hUempty : IsEmpty (StackPoints (Z.openComplement Y).1.X) := by
    refine ⟨fun p => ?_⟩
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep p
    let b : StackFieldPoint Y.X.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField, a.x.obj⟩
    have hb_prop : Z.objects.prop ⟨op a.S⟩ a.x.obj := by
      have hmem : (Quot.mk _ b : StackPoints Y.X) ∈ Set.range Z.pointsMap := by
        rw [hZrange]; exact Set.mem_univ _
      obtain ⟨qZ, hqZ⟩ := hmem
      induction qZ using StackPoints.ind with
      | h z =>
        let zY : StackFieldPoint Y.X.toSchPseudofunctor :=
          ⟨z.S, z.isSpecOfField, z.x.obj⟩
        have hzprop : Z.objects.prop ⟨op zY.S⟩ zY.x := z.x.property
        have hclass : (Quot.mk _ b : StackPoints Y.X) = Quot.mk _ zY := by
          rw [← hqZ]
          exact (ClosedSubstack.pointsMap_mk Z z.S z.isSpecOfField z.x).symm
        exact ClosedSubstack.mem_of_points_eq Z b zY hclass hzprop
    obtain ⟨K0, hK0, ⟨eS⟩⟩ := a.isSpecOfField
    let _ : Field K0 := hK0.toField
    have hf : Spec (CommRingCat.of K0) ⟶ a.S := eS.inv
    exact (a.x.property K0 hf)
      (Z.isClosedUnderMapObj.map_obj hb_prop hf.op.toLoc)
  haveI : IsEmpty (StackPoints (Z.openComplement Y).1.X) := hUempty
  haveI : Subsingleton (rationalChowGroup (Z.openComplement Y).1.X k) :=
    rationalChowGroup_subsingleton_of_isEmpty _ k
  obtain ⟨hdesc, hexactCycle, hsurjRestrict, hexactChow, hsurjChow⟩ := hloc k
  have hpush_eq : chowProperPushforward K k hZ hY (Z.inclusionOver Y) hi =
      chowProperPushforward K k hZ' hY (Z.inclusionOver Y) hi' := rfl
  intro y
  have hy0 : (cast (congrArg (fun d => rationalChowGroup Y.X k →ₗ[ℚ]
      rationalChowGroup (Z.openComplement Y).1.X d) (Int.add_zero k))
      (rationalChowFlatPullback hU' hY (Z.openComplement Y).2 hjflat 0 hjdim k)) y = 0 :=
    Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := (hexactChow y).mp hy0
  refine ⟨x, ?_⟩
  rw [hpush_eq]
  exact hx

end HodgeAtoms.Stack
