module
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_period
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_pull
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

set_option quotPrecheck false in
local notation "T(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

/-- Every fixed component family has power symmetry after every base
change. The identity isogeny allows the first power on each test. -/
theorem bigJFixed_family_symmetry (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T(r)) [ModObj T(r).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T(r) hT n β (𝟙 T(r))
    ∀ {L : StackOver S} {ev : StackOver.Hom L X.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X ev c)
      (U : Over S) (x : I.stack.val.obj ⟨op U⟩),
    let q := (yonedaGrp.obj T(r)).singleObjSection.toFunctor.obj (op U)
    let f := ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj
    BigJFixedPowerSymmetry (U := U) (TargetPresheafAction.ofModObj T(r) Y.over) f := by
  intro X L ev c I U x q f
  constructor
  intro V _ t g Z
  let w := (I.stack.val.map t.op.toLoc).toFunctor.obj x
  let q' := (yonedaGrp.obj T(r)).singleObjSection.toFunctor.obj (op V)
  let M := ((I.equivariant.app ⟨q'⟩).toFunctor.obj w).obj
  have sym : ∃ σ : M.of.obj.curve ≅ M.of.obj.curve,
      σ.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
        ((TargetPresheafAction.ofModObj T(r) Y.over).act V g).hom := by
    let := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T(r) hT n β
    let R := B.restrictGroup (yonedaGrp.map (𝟙 T(r)))
    let A := (trivialCoherentAction (yonedaGrp.obj T(r)) I.stack.val).action
    have h : R.action = B.action := congrArg CoherentGroupPresheafAction.action
      (CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T(r) B)
    obtain ⟨α,he⟩ := bigJFixed_transport_action (A := A) h I.equivariant ⟨q'⟩ w

    let P := fun y : B.action.obj ⟨q'⟩ =>
      ∃ σ : y.obj.of.obj.curve ≅ y.obj.of.obj.curve,
        σ.hom.hom ≫ y.obj.of.obj.map = y.obj.of.obj.map ≫
          ((TargetPresheafAction.ofModObj T(r) Y.over).act V g).hom
    refine (congrArg P (eq_of_heq he)).mp ?_
    let y := (α.app ⟨q'⟩).toFunctor.obj w
    let b : q' ⟶ q' := ⟨𝟙 _,(g⁻¹ : V ⟶ T(r).X)⟩
    let a : y ⟶ (B.action.map b.toLoc).toFunctor.obj y :=
      (α.app ⟨q'⟩).toFunctor.map ((I.stack.val.mapId ⟨op V⟩).inv.toNatTrans.app w) ≫
        (α.naturality b.toLoc).hom.toNatTrans.app w
    let act := TargetPresheafAction.ofModObj T(r) Y.over
    let G := yonedaGrp.obj T(r)
    obtain ⟨φ,hφ,_⟩ := bigJFixed_label_symmetry act V (G.singleObjFiber b) y.obj a.hom
    have hb : (G.singleObjFiber b)⁻¹ = (show G.obj (op V) from g) := by
      rw [show G.singleObjFiber b = (show G.obj (op V) from g)⁻¹ from
        G.singleObjFiber_mk (a := q') (b := q') _ _, inv_inv]
    rw [hb] at hφ
    exact ⟨φ,hφ⟩
  obtain ⟨σ,hs⟩ := sym
  obtain ⟨l⟩ := bigJFixed_family_pull r Y hT n β I x t
  let j := (ObjectProperty.ι _ ⋙ PrestableMap.toCurve).mapIso l.hom.iso
  refine ⟨1,one_ne_zero,j.symm ≪≫ σ ≪≫ j,?_⟩
  have h₁ : j.hom.hom ≫ Z.of.obj.map = M.of.obj.map := l.hom.iso.hom.hom.hom_comp_map
  have h₂ : j.inv.hom ≫ M.of.obj.map = Z.of.obj.map := l.hom.iso.inv.hom.hom_comp_map
  change (j.inv.hom ≫ σ.hom.hom ≫ j.hom.hom) ≫ Z.of.obj.map = _
  erw [Category.assoc,Category.assoc,h₁,hs,pow_one]
  erw [← Category.assoc,h₂]
  rfl
end HodgeAtoms
