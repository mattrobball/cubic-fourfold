module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.quotient_chart_lift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- In a Behrend–Fantechi cone witness, the pulled-back closed subcone surjects onto the base
stack on point spaces (since the subcone contains the zero section and the bundle surjects onto
the ambient cone stack). -/
@[blueprint "bf_cone_points_surjective_over_base"]
theorem behrendFantechiConeWitness_cone_points_surjective_over_base
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (witness : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    let G := witness.presentation
    let C₁ := G.cone.subcone.inverseImage G.quotient.left
    Function.Surjective
      ((Classical.choose (points_map_continuous G.projection.left)) ∘ C₁.pointsMap) := by
  classical
  dsimp only
  intro pt
  obtain ⟨aRep, haRep⟩ := StackPoints.exists_rep pt
  obtain ⟨K0, hK0, ⟨eS⟩⟩ := (IsSpecOfField.iff aRep.S).mp aRep.isSpecOfField
  let : Field ↥K0 := hK0.toField
  let L := AlgebraicClosure ↥K0
  let π : Spec (CommRingCat.of L) ⟶ aRep.S :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥K0 L)) ≫ eS.inv
  let xL := (X.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj aRep.x
  let G := witness.presentation
  let vL := (G.cone.contractionAction.zeroSection.app
    ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj xL
  have hvL : G.cone.subcone.objects.prop ⟨op (Spec (CommRingCat.of L))⟩ vL :=
    G.cone.contains_zero _ xL
  obtain ⟨wV1, hqV1⟩ := witness.exists_bundle_point vL
  have hTransport : ∀ (P : ∀ Y : StackOver (Spec (CommRingCat.of K)),
        StackOver.Hom Y G.ambient → StackOver.Hom Y X → Prop)
      {Y₁ Y₂ : StackOver (Spec (CommRingCat.of K))} (e : Y₁ = Y₂)
      (f₁ : StackOver.Hom Y₁ G.ambient) (f₂ : StackOver.Hom Y₂ G.ambient)
      (g₁ : StackOver.Hom Y₁ X) (g₂ : StackOver.Hom Y₂ X),
      e ▸ f₁ = f₂ → e ▸ g₁ = g₂ → P Y₂ f₂ g₂ → P Y₁ f₁ g₁ := by
    rintro P Y₁ _ rfl f₁ _ g₁ _ rfl rfl hP
    exact hP
  obtain ⟨wB, ⟨hqB⟩⟩ := hTransport
    (fun Y f _g => ∃ w : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩,
      Nonempty ((f.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj w ≅ vL))
    witness.bundleEq G.quotient _ G.projection _ rfl witness.projectionEq
    ⟨wV1, hqV1⟩
  have hprojB : Nonempty ((G.projection.left.app
        ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj wB ≅ xL) := by
    obtain ⟨agr⟩ := G.coneProjectionAgreement
    let α := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp agr
      ⟨op (Spec (CommRingCat.of L))⟩)
    have hagr : ((G.quotient.left ≫ G.cone.p).app
          ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj wB ≅
        (G.projection.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj wB :=
      ⟨α.hom.app wB, α.inv.app wB,
       congrFun (congrArg NatTrans.app α.hom_inv_id) wB,
       congrFun (congrArg NatTrans.app α.inv_hom_id) wB⟩
    let β := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      G.cone.contractionAction.zeroSection_over
      ⟨op (Spec (CommRingCat.of L))⟩)
    have hzero : (G.cone.p.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj vL ≅
        xL := ⟨β.hom.app xL, β.inv.app xL,
       congrFun (congrArg NatTrans.app β.hom_inv_id) xL,
       congrFun (congrArg NatTrans.app β.inv_hom_id) xL⟩
    exact ⟨hagr.symm ≪≫
      (G.cone.p.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.mapIso
        hqB ≪≫ hzero⟩
  have hC1prop : (G.cone.subcone.inverseImage G.quotient.left).objects.prop
      ⟨op (Spec (CommRingCat.of L))⟩ wB := by
    have := G.cone.subcone.isClosedUnderIsomorphisms
    exact (G.cone.subcone.mem_inverseImage_iff G.quotient.left
      ⟨op (Spec (CommRingCat.of L))⟩ wB).mpr
      (CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        hqB.symm hvL)
  let a1 : StackFieldPoint
      (G.cone.subcone.inverseImage G.quotient.left).toStack.toSchPseudofunctor :=
    ⟨Spec (CommRingCat.of L), IsSpecOfField.ofSpec _ (Field.toIsField _),
      ⟨wB, hC1prop⟩⟩
  refine ⟨StackPoints.mk a1, ?_⟩
  have hC1map : (G.cone.subcone.inverseImage G.quotient.left).pointsMap
        (StackPoints.mk a1) =
      StackPoints.mk ⟨Spec (CommRingCat.of L),
        IsSpecOfField.ofSpec _ (Field.toIsField _), wB⟩ := rfl
  have hProjMap : (Classical.choose (points_map_continuous G.projection.left))
        (StackPoints.mk ⟨Spec (CommRingCat.of L),
          IsSpecOfField.ofSpec _ (Field.toIsField _), wB⟩) =
      StackPoints.mk ⟨Spec (CommRingCat.of L),
        IsSpecOfField.ofSpec _ (Field.toIsField _),
        (G.projection.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj wB⟩ := by
    rw [pointsMaps_choose_eq]
    exact (Classical.choose_spec (stackPoints_map_continuous G.projection.left)).2
      ⟨Spec (CommRingCat.of L), IsSpecOfField.ofSpec _ (Field.toIsField _), wB⟩
  have hEq : StackPoints.mk ⟨Spec (CommRingCat.of L),
        IsSpecOfField.ofSpec _ (Field.toIsField _),
        (G.projection.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj wB⟩ =
      pt := by
    rw [← haRep]
    apply StackPoints.sound
    rw [StackPoints.rel_iff]
    exact ⟨Spec (CommRingCat.of L), IsSpecOfField.ofSpec _ (Field.toIsField _),
      𝟙 _, π, ⟨⟨(Cat.Hom.toNatIso
          (X.X.toSchPseudofunctor.mapId
            ⟨op (Spec (CommRingCat.of L))⟩)).hom.app
          ((G.projection.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            wB),
        (Cat.Hom.toNatIso
          (X.X.toSchPseudofunctor.mapId
            ⟨op (Spec (CommRingCat.of L))⟩)).inv.app
          ((G.projection.left.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
            wB),
        congrFun (congrArg NatTrans.app
          (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
            ⟨op (Spec (CommRingCat.of L))⟩)).hom_inv_id) _,
        congrFun (congrArg NatTrans.app
          (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
            ⟨op (Spec (CommRingCat.of L))⟩)).inv_hom_id) _⟩ ≪≫ hprojB.some⟩⟩
  show (Classical.choose (points_map_continuous G.projection.left))
    ((G.cone.subcone.inverseImage G.quotient.left).pointsMap
      (StackPoints.mk a1)) = pt
  rw [hC1map]
  exact hProjMap.trans hEq

end HodgeAtoms.Stack
