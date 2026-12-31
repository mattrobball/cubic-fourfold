module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_forgetting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_period
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_period
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.functorToPseudofunctor_comp_mapId_hom
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj

import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- A coherent fixing of a stable map yields a finite-order pointed
symmetry for every torsion section over an arbitrary base. -/
theorem bigJFixed_family_period (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S}
      (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ T.X), IsOfFinOrder g →
    let q := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let F := ((α.app ⟨q⟩).toFunctor.obj x).obj.of.obj
    ∃ e : F.curve ≅ F.curve, IsOfFinOrder (End.of e.hom.hom) ∧
      e.hom.hom ≫ F.map = F.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act U g).hom := by
  intro B X α U x g hg q F
  let y := (α.app ⟨q⟩).toFunctor.obj x
  let b : q ⟶ q := ⟨𝟙 _,(g⁻¹ : U ⟶ T.X)⟩
  let a : y ⟶ (B.map b.toLoc).toFunctor.obj y :=
    (α.app ⟨q⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
      (α.naturality b.toLoc).hom.toNatTrans.app x
  let A := TargetPresheafAction.ofModObj T Y.over
  let G := yonedaGrp.obj T
  obtain ⟨φ,hφ,hc⟩ := bigJFixed_label_symmetry A U (G.singleObjFiber b) y.obj a.hom
  refine ⟨φ,?_,?_⟩
  · let c := stableMapLabelledCurveForgettingWitness Y T hT n β
    let z : MarkedCurveSections.Family n U.left := (c.app ⟨q⟩).toFunctor.obj y
    obtain ⟨e,he⟩ := bigJFixed_label_forgetting Y T hT n β U y
    let u := (c.app ⟨q⟩).toFunctor.map a ≫ (c.naturality b.toLoc).hom.toNatTrans.app y
    let i : yoneda.obj F.curve.total ≅ (MarkedCurveSections.familyOf z).space.left.obj :=
      ⟨e.hom.1.left.hom,e.inv.1.left.hom,by
        exact congrArg (fun f => f.1.left.hom) e.hom_inv_id,by
        exact congrArg (fun f => f.1.left.hom) e.inv_hom_id⟩
    refine bigJFixed_curve_period z φ.hom.hom i u ?_ ?_
    · have d := bigJFixed_label_period (X := X) (H := T) (W := prestableCurveStack n S)
        U x g⁻¹ (α ≫ c) hg.inv
      dsimp only [prestableCurveStack] at d
      rw [functorToPseudofunctor_comp_mapId_hom,eqToHom_refl,Category.id_comp] at d
      dsimp only [u,a]
      rw [CategoryTheory.Functor.map_comp,Category.assoc]
      simp [b,z,y,q] at d ⊢
      exact d
    · rw [hc]
      exact he g⁻¹ a
  · have hb : (G.singleObjFiber b)⁻¹ = (show G.obj (op U) from g) := by
      rw [show G.singleObjFiber b = (show G.obj (op U) from g)⁻¹ from G.singleObjFiber_mk (a := q) (b := q) _ _, inv_inv]
    rw [hb] at hφ
    exact hφ
/-- Changing the codomain pseudofunctor by equality preserves the
object obtained by evaluating the transformation. -/
theorem bigJFixed_transport_action {C : Type*} [Bicategory C] {A R B : C ⥤ᵖ Cat}
    (h : R = B) (p : A ⟶ R) (q : C) (x : A.obj q) :
    ∃ α : A ⟶ B, (α.app q).toFunctor.obj x ≍ (p.app q).toFunctor.obj x := by
  subst B
  exact ⟨p, HEq.rfl⟩

set_option quotPrecheck false in
local notation "T(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

set_option backward.isDefEq.respectTransparency false in
/-- On a fixed component with identity reparametrization, every torsion
label admits a finite-order pointed lift over the test scheme. -/
theorem bigJFixed_component_period (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T(r)) [ModObj T(r).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T(r) hT n β (𝟙 T(r))
    ∀ {L : StackOver S} {ev : StackOver.Hom L X.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X ev c)
      (U : Over S) (x : I.stack.val.obj ⟨op U⟩) (g : U ⟶ T(r).X), IsOfFinOrder g →
    let q := (yonedaGrp.obj T(r)).singleObjSection.toFunctor.obj (op U)
    let f := ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj
    let F := f.of.obj
    ∃ e : F.curve ≅ F.curve,
      IsOfFinOrder (End.of e.hom.hom) ∧
      e.hom.hom ≫ F.map = F.map ≫ ((TargetPresheafAction.ofModObj T(r) Y.over).act U g).hom := by
  intro X L ev c I U x g hg q f F

  let := degreeStableMapProperty_isClosed Y n β
  let B := degreeStableMapCoherentAction Y T(r) hT n β
  let R := B.restrictGroup (yonedaGrp.map (𝟙 T(r)))
  let A := (trivialCoherentAction (yonedaGrp.obj T(r)) I.stack.val).action
  have h : R.action = B.action := congrArg CoherentGroupPresheafAction.action
    (CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T(r) B)
  obtain ⟨α,he⟩ := bigJFixed_transport_action (A := A) h I.equivariant ⟨q⟩ x
  let P := fun y : B.action.obj ⟨q⟩ =>
    ∃ e : y.obj.of.obj.curve ≅ y.obj.of.obj.curve, IsOfFinOrder (End.of e.hom.hom) ∧
      e.hom.hom ≫ y.obj.of.obj.map =
        y.obj.of.obj.map ≫ ((TargetPresheafAction.ofModObj T(r) Y.over).act U g).hom
  exact (congrArg P (eq_of_heq he)).mp (bigJFixed_family_period Y T(r) hT n β (X := I.stack) α U x g hg)

end HodgeAtoms
