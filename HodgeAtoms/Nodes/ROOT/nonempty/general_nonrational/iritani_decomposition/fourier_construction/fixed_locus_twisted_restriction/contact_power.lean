module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.contact_loop.api

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- A common period on the actual quotient line at an infinite-contact marking. -/
theorem bigJFixed_contact_power (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    let R := stackActionQuotientSlicePresentation T F A
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let D := (Over.forget S).op.toPseudofunctor
    ∀ (r : A.action ⟶ π.comp R.1),
    IsTorsorQuotientCoconeEvaluationId T F
      ⟨R.1,stackActionQuotient_isStack T F A _ _ R.2.property⟩ A r (𝟙 _) →
    ∀ {j : R.1 ⟶ D.comp P.X.toSchPseudofunctor},
    IsSliceInclusion.{1,0,0,1} R.1 j →
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    let K := stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L
    let U := Over.mk (𝟙 S)
    ∀ (x : F.val.obj ⟨op U⟩),
    let v := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let ξ : MarkedMapObject Y.over.hom (𝟙 S) n := ((α.app ⟨v⟩).toFunctor.obj x).obj
    ∀ (I : Y.over.left.IdealSheafData),
    Over.homMk I.subschemeι rfl ∈
      (fixedPointFunctor (T).X Y.over).obj (op (Over.mk (I.subschemeι ≫ Y.over.hom))) →
    ((I.comap (ξ.of.obj.map ≫ Limits.pullback.fst Y.over.hom (𝟙 S))).stalkIdeal
      (ξ.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ)) = ⊥) →
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (g : U ⟶ (T).X) s, (fun t => K.carrier.val.map
      (bigJFixed_label_loop U x g (Y := P.X.toSchPseudofunctor) (r ≫ π.whiskerLeft j)).op t)^[m] s = s := by
  intro X F A α P Q q R π D r hr j hj L hL K U x v ξ I hI hi
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨a,hG,hS,N,ha,hN,transfer⟩ := bigJFixed_marked_power Y hT n β i F α r hr hj L hL
  let B := degreeStableMapCoherentAction Y T hT n β
  have he : X.action = B := CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T B
  have aux : ∀ (C : CoherentGroupPresheafAction (yonedaGrp.obj T) X.stack.val),
      C = B → ∀ (f : A.action ⟶ C.action), HEq a f →
        HEq ((a.app ⟨v⟩).toFunctor.obj x) ((f.app ⟨v⟩).toFunctor.obj x) := by
    intro C e
    subst C
    intro f hf
    cases eq_of_heq hf
    rfl
  have hx := eq_of_heq (aux X.action he α ha)
  have h := bigJFixed_contact_loop Y hT n β i I hI F a hG hS N hN x
  dsimp only at h
  rw [hx] at h
  obtain ⟨m,hm,hg⟩ := h hi
  refine ⟨m,hm,?_⟩
  intro g
  apply transfer U x g m
  obtain ⟨z,hz,hz'⟩ := hg g
  let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
  let b := bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c)
  let u := (Scheme.ΓSpecIso (.of ℂ)).inv.hom z
  have hp : u ^ m = 1 := by unfold u; rw [← map_pow,hz,map_one]
  intro s
  rw [bigJFixed_scalar_power N b u (fun t => (hz' t).trans (gammaSmul'_def N u t).symm),
    hp,gammaSmul'_one]
end HodgeAtoms
