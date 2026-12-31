module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import StacksFrontier.AlgebraicGeometry.Size.Cutoff

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- An isomorphism over `L` between the points `z ≫ b₁` and `z ≫ b₂` is a point of the
representing space `R.space` over `L` projecting to those two maps. -/
private theorem exists_space_point {X : StackInGroupoids.{u}}
    (A : SmoothAtlas X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
    {Z L : Scheme.{u}} (b₁ b₂ : Z ⟶ A.U) (z : L ⟶ Z)
    (e : Nonempty ((A.map.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨z ≫ b₁⟩⟩) ≅
      (A.map.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨z ≫ b₂⟩⟩))) :
    ∃ r : R.space.obj (op L), R.toSource.app (op L) r = z ≫ b₁ ∧
      R.toBase.app (op L) r = z ≫ b₂ := by
  obtain ⟨eiso⟩ := e
  let c : CategoryTheory.Limits.CategoricalPullback (A.map.app ⟨op L⟩).toFunctor
      (A.map.app ⟨op L⟩).toFunctor :=
    ⟨show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨z ≫ b₁⟩⟩,
     show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨z ≫ b₂⟩⟩, eiso⟩
  have hφ : Nonempty (R.objOf (R.pointOf c) ≅ c) :=
    (R.pointOf_eq_iff).1 (R.pointOf_objOf _)
  obtain ⟨φ⟩ := hφ
  refine ⟨R.pointOf c, ?_, ?_⟩
  · rw [R.toSource_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom φ.hom.fst
  · rw [R.toBase_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom φ.hom.snd

/-- A point of the representing space `R.space` over `S` projecting to `s₁` and `s₂` gives an
isomorphism over `S` between the corresponding points of the fibre. -/
private theorem nonempty_iso_of_space_point {X : StackInGroupoids.{u}}
    (A : SmoothAtlas X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
    {S : Scheme.{u}} (r : R.space.obj (op S)) (s₁ s₂ : S ⟶ A.U)
    (h₁ : R.toSource.app (op S) r = s₁) (h₂ : R.toBase.app (op S) r = s₂) :
    Nonempty ((A.map.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ A.U)) from ⟨⟨s₁⟩⟩) ≅
      (A.map.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ A.U)) from ⟨⟨s₂⟩⟩)) := by
  have hf : (R.objOf r).fst =
      (show ULift.{u + 1} (Discrete (S ⟶ A.U)) from ⟨⟨s₁⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op S)).injective
    show Pseudofunctor.ofPresheaf.objEquiv (op S)
        ((R.equiv (op S)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op S))) from
          ⟨⟨r⟩⟩)).fst = _
    rw [← R.toSource_app, h₁]
    rfl
  have hs : (R.objOf r).snd =
      (show ULift.{u + 1} (Discrete (S ⟶ A.U)) from ⟨⟨s₂⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op S)).injective
    show Pseudofunctor.ofPresheaf.objEquiv (op S) (R.objOf r).snd = _
    rw [← R.toBase_app, h₂]
    rfl
  exact ⟨(eqToIso (congrArg (A.map.app (.mk (op S))).toFunctor.obj hf)).symm ≪≫
    (R.objOf r).iso ≪≫ eqToIso (congrArg (A.map.app (.mk (op S))).toFunctor.obj hs)⟩

/-- **Size reduction for isomorphisms over a field.** Let `A` be a smooth atlas of a stack `X`
with an étale presentation `π` (by a scheme of the big fppf site `B`) of the algebraic space `R`
representing `A.U ×_X A.U`. Let `Z` be a scheme of `B` with two maps `b₁ b₂ : Z ⟶ A.U`. If for
some spectrum of a field `L` and `z : L ⟶ Z` the objects `A(z ≫ b₁)` and `A(z ≫ b₂)` are
isomorphic over `L`, then the same holds for some field `K` with `Spec K` in `B` and some
`z' : Spec K ⟶ Z` hitting the same point of `Z` as `z`. -/
@[blueprint "def.stack_layer.stacks_bridge.small_field_iso"]
theorem exists_small_field_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {X : StackInGroupoids.{u}}
    (A : SmoothAtlas X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
    (π : EtalePresentation R.space) (hπ : B.Contains π.U)
    {Z : Scheme.{u}} (hZ : B.Contains Z) (b₁ b₂ : Z ⟶ A.U)
    {L : Scheme.{u}} (hL : IsSpecOfField L) (z : L ⟶ Z) (l : L)
    (e : Nonempty ((A.map.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨z ≫ b₁⟩⟩) ≅
      (A.map.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ A.U)) from ⟨⟨z ≫ b₂⟩⟩))) :
    ∃ (K : Type u) (_ : Field K) (_ : B.Contains (Spec (.of K)))
      (z' : Spec (.of K) ⟶ Z), z' (IsLocalRing.closedPoint K) = z l ∧
        Nonempty ((A.map.app (.mk (op (Spec (.of K))))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ A.U)) from ⟨⟨z' ≫ b₁⟩⟩) ≅
          (A.map.app (.mk (op (Spec (.of K))))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ A.U)) from ⟨⟨z' ≫ b₂⟩⟩)) := by
  obtain ⟨rL, hr1, hr2⟩ := exists_space_point A R b₁ b₂ z e
  -- the `L`-point of `R.space` as a morphism `h_L ⟶ R.space`
  let g : yoneda.obj L ⟶ R.space := yonedaEquiv.symm rL
  have hgid : g.app (op L) (𝟙 L) = rL := by simp [g]
  have hg1 : g ≫ R.toSource = yoneda.map (z ≫ b₁) := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_apply, yonedaEquiv_apply, NatTrans.comp_app]
    show R.toSource.app (op L) (g.app (op L) (𝟙 L)) =
      (yoneda.map (z ≫ b₁)).app (op L) (𝟙 L)
    rw [hgid, hr1]
    simp
  have hg2 : g ≫ R.toBase = yoneda.map (z ≫ b₂) := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_apply, yonedaEquiv_apply, NatTrans.comp_app]
    show R.toBase.app (op L) (g.app (op L) (𝟙 L)) =
      (yoneda.map (z ≫ b₂)).app (op L) (𝟙 L)
    rw [hgid, hr2]
    simp
  -- base change of the étale presentation along this `L`-point: surjective onto `L`
  let hr := π.isEtaleAtlas.relativelyRepresentable
  have hsurj : Surjective (hr.snd g) := π.isEtaleAtlas.surjective_snd g
  obtain ⟨w, hw⟩ := hsurj.surj l
  -- the two maps `π.U ⟶ A.U` from the presentation
  let f₁ : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
  let f₂ : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toBase)
  have hf₁ : yoneda.map f₁ = π.a ≫ R.toSource := yoneda.map_preimage _
  have hf₂ : yoneda.map f₂ = π.a ≫ R.toBase := yoneda.map_preimage _
  -- the scheme `Y = Z ×_{A.U × A.U} π.U`, which lies in `B`
  let Y : Scheme.{u} := Limits.pullback (Limits.prod.lift b₁ b₂) (Limits.prod.lift f₁ f₂)
  have hY : B.Contains Y := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hZ hπ
  -- compatibility of the two maps `Spec κ(w) ⟶ Z` and `Spec κ(w) ⟶ π.U` over `A.U × A.U`
  let cw : Spec ((hr.pullback g).residueField w) ⟶ hr.pullback g :=
    (hr.pullback g).fromSpecResidueField w
  have key₁ : (cw ≫ hr.snd g) ≫ z ≫ b₁ = (cw ≫ hr.fst' g) ≫ f₁ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp]
    rw [show yoneda.map (hr.fst' g) = hr.fst g from hr.map_fst' g, hf₁,
      ← Category.assoc (yoneda.map cw ≫ hr.fst g) π.a R.toSource,
      Category.assoc (yoneda.map cw) (hr.fst g) π.a, hr.w g,
      ← Category.assoc (yoneda.map cw) (yoneda.map (hr.snd g)) g,
      Category.assoc (yoneda.map cw ≫ yoneda.map (hr.snd g)) g R.toSource, hg1]
    simp only [← yoneda.map_comp, Category.assoc]
  have key₂ : (cw ≫ hr.snd g) ≫ z ≫ b₂ = (cw ≫ hr.fst' g) ≫ f₂ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp]
    rw [show yoneda.map (hr.fst' g) = hr.fst g from hr.map_fst' g, hf₂,
      ← Category.assoc (yoneda.map cw ≫ hr.fst g) π.a R.toBase,
      Category.assoc (yoneda.map cw) (hr.fst g) π.a, hr.w g,
      ← Category.assoc (yoneda.map cw) (yoneda.map (hr.snd g)) g,
      Category.assoc (yoneda.map cw ≫ yoneda.map (hr.snd g)) g R.toBase, hg2]
    simp only [← yoneda.map_comp, Category.assoc]
  have hcompat : ((cw ≫ hr.snd g) ≫ z) ≫ Limits.prod.lift b₁ b₂ =
      (cw ≫ hr.fst' g) ≫ Limits.prod.lift f₁ f₂ := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst]
      exact key₁
    · simp only [Category.assoc, Limits.prod.lift_snd]
      exact key₂
  -- the resulting point of `Y`, and its residue field `K`
  let q : Spec ((hr.pullback g).residueField w) ⟶ Y :=
    Limits.pullback.lift ((cw ≫ hr.snd g) ≫ z) (cw ≫ hr.fst' g) hcompat
  let y : Y := q (IsLocalRing.closedPoint _)
  let cwy : Spec (Y.residueField y) ⟶ Y := Y.fromSpecResidueField y
  let z' : Spec (.of ↥(Y.residueField y)) ⟶ Z := cwy ≫ Limits.pullback.fst _ _
  refine ⟨↥(Y.residueField y), inferInstance, B.residueField_spec_contains hY y, z', ?_, ?_⟩
  · -- `z'` hits the point `z l`
    have h2 : (q ≫ Limits.pullback.fst (Limits.prod.lift b₁ b₂)
        (Limits.prod.lift f₁ f₂)) (IsLocalRing.closedPoint _) = z l := by
      show (Limits.pullback.lift ((cw ≫ hr.snd g) ≫ z) (cw ≫ hr.fst' g) hcompat ≫
        Limits.pullback.fst (Limits.prod.lift b₁ b₂) (Limits.prod.lift f₁ f₂))
        (IsLocalRing.closedPoint _) = z l
      rw [Limits.pullback.lift_fst]
      show z ((cw ≫ hr.snd g) (IsLocalRing.closedPoint _)) = z l
      show z (hr.snd g (cw (IsLocalRing.closedPoint _))) = z l
      have hcp : cw (IsLocalRing.closedPoint _) = w :=
        Scheme.fromSpecResidueField_apply w _
      rw [hcp, hw]
    show z' (IsLocalRing.closedPoint _) = z l
    show Limits.pullback.fst (Limits.prod.lift b₁ b₂) (Limits.prod.lift f₁ f₂)
        (cwy (IsLocalRing.closedPoint _)) = z l
    have hcpY : cwy (IsLocalRing.closedPoint _) = y :=
      Scheme.fromSpecResidueField_apply y _
    rw [hcpY]
    exact h2
  · -- the isomorphism over `Spec K`, from the `Spec K`-point of `R.space`
    let cwπ : Spec (.of ↥(Y.residueField y)) ⟶ π.U := cwy ≫ Limits.pullback.snd _ _
    have hfst : Limits.pullback.snd (Limits.prod.lift b₁ b₂) (Limits.prod.lift f₁ f₂) ≫ f₁ =
        Limits.pullback.fst (Limits.prod.lift b₁ b₂) (Limits.prod.lift f₁ f₂) ≫ b₁ := by
      have hc := congrArg (· ≫ Limits.prod.fst)
        (Limits.pullback.condition (f := Limits.prod.lift b₁ b₂)
          (g := Limits.prod.lift f₁ f₂))
      simp only [Category.assoc, Limits.prod.lift_fst] at hc
      exact hc.symm
    have hsnd : Limits.pullback.snd (Limits.prod.lift b₁ b₂) (Limits.prod.lift f₁ f₂) ≫ f₂ =
        Limits.pullback.fst (Limits.prod.lift b₁ b₂) (Limits.prod.lift f₁ f₂) ≫ b₂ := by
      have hc := congrArg (· ≫ Limits.prod.snd)
        (Limits.pullback.condition (f := Limits.prod.lift b₁ b₂)
          (g := Limits.prod.lift f₁ f₂))
      simp only [Category.assoc, Limits.prod.lift_snd] at hc
      exact hc.symm
    have hsrc : R.toSource.app _ ((π.a.app _) cwπ) = z' ≫ b₁ := by
      have e1 : R.toSource.app _ ((π.a.app _) cwπ) = cwπ ≫ f₁ := by
        show ((π.a ≫ R.toSource).app _) cwπ = cwπ ≫ f₁
        rw [← hf₁]
        rfl
      rw [e1]
      show (cwy ≫ Limits.pullback.snd _ _) ≫ f₁ = (cwy ≫ Limits.pullback.fst _ _) ≫ b₁
      rw [Category.assoc, Category.assoc, hfst]
    have hbase : R.toBase.app _ ((π.a.app _) cwπ) = z' ≫ b₂ := by
      have e1 : R.toBase.app _ ((π.a.app _) cwπ) = cwπ ≫ f₂ := by
        show ((π.a ≫ R.toBase).app _) cwπ = cwπ ≫ f₂
        rw [← hf₂]
        rfl
      rw [e1]
      show (cwy ≫ Limits.pullback.snd _ _) ≫ f₂ = (cwy ≫ Limits.pullback.fst _ _) ≫ b₂
      rw [Category.assoc, Category.assoc, hsnd]
    exact nonempty_iso_of_space_point A R _ (z' ≫ b₁) (z' ≫ b₂) hsrc hbase

end HodgeAtoms.Stack.StacksBridge
