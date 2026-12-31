module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_label
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.Tactic.Choose
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The inverse expansion supplies uniform component labels, with a lift
of each connected arm and compatibility on every geometric fibre. -/
theorem bigJFixed_inverse_labels :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    ∀ (hT : IsSplitTorusOver T'),
    let D := ↥(effectiveNumericalCurveClasses Y.over.hom)
    let Param := {p : ℕ × D // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let k := fun l : Param => l.val.1
    let J := fun l : Param => ↥(representedStableMapNumericalFiber Y l.val.2)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : ∀ l, J l → {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun l (j : J l) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T' hT (k l+1) j.val.2 (𝟙 T')
    ∀ R : ∀ l j, ReparametrizedHomotopyFixedData (Z l j).stack (Z l j).action,
    let K := fun l j => ConnectedComponents (StackPoints (R l j).stackOver.X)
    ∀ [∀ l j, Fintype (K l j)] (inc : ∀ l j c, FixedComponentLocalizationInclusion (Z l j)
        (R l j).toOriginalOver c) (nil : ∀ l j, K l j → Prop),
    (∀ l j, letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
          let X := Z l j
          ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X,
            IsStableMapQuotientMarkedLine Y T' hT (k l+1) j.val.2 (𝟙 T') (Fin.last (k l)) L ∧
            ∀ c, let Q := trivialEquivariantDMStack (inc l j c).stack (inc l j c).isDM 1
                 nil l j c ↔ IsNilpotent (localizedEquivariantChernCap Q
                   (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
                     Q.action X.action (inc l j c).equivariant).left L) 1)) →
    let ok := fun l j c =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      let f := (inc l j c).component.left.vcomp ((R l j).toOriginalOver.left.vcomp
        (stableMapMarkedEvaluationOver Y T' hT (k l+1) j.val.2 (𝟙 T') (Fin.last (k l))).left)
      ¬ nil l j c ∧ ∃ (x : (OnBase (inc l j c).stack).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F₀.scheme),
        p ≫ i₀.left = ((f.app ⟨op S⟩).toFunctor.obj x).down.as
    let e := fun l j => (Fintype.equivFin (K l j)).symm
    let U := fun l => Σ j, {a : Fin (Fintype.card (K l j)) // ok l j (e l j a)}
    let I := fun l (x : U l) => inc l x.1 (e l x.1 x.2.val)
    let pt := Over.mk (𝟙 S)
    let M := fun r : ℕ => MarkedMapObject Y.over.hom (𝟙 S) (r+1)
    let arm := fun l (x : U l) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (I l x).stack)) =>
      ((sliceMapOfStackOverHom (F := B) (H := (Z l x.1).stack)
        (cmp (cmp p (I l x).component) (R l x.1).toOriginalOver)).app ⟨op pt⟩).toFunctor
    ∃ tag : ∀ l, U l → M (k l) → Prop,
      (∀ l x B p z, tag l x (((arm l x B p).obj z).obj)) ∧
      (∀ l a x, tag l a x → ∃ j : J l,
        (degreeStableMapProperty Y (k l+1) j.val.2).prop ⟨op pt⟩ x) ∧
      (∀ l a b x y, tag l a x → tag l b y → (x ≅ y) → a = b) ∧
      let A := fun r d => ∀ h : d ≠ 0 ∨ 3 ≤ r+1, U ⟨(r,d),h⟩
      let mark := fun r d (a : A r d) (x : M r) => ∀ h, tag ⟨(r,d),h⟩ (a h) x
      let lift := fun (V : Over S) r d (a : A r d) (B : MarkedMapObject Y.over.hom V.hom (r+1)) =>
        ∀ h, let l : Param := ⟨(r,d),h⟩
             let x := a h
             ∃ y : (I l x).stack.val.obj ⟨op V⟩,
               Nonempty ((((sliceMapOfStackOverHom (F := (I l x).stack) (H := (Z l x.1).stack)
                 (cmp (I l x).component (R l x.1).toOriginalOver)).app ⟨op V⟩).toFunctor.obj y).obj ≅ B)
      ∀ (V : Over S) [ConnectedSpace V.left] [IsAffine V.left] [LocallyOfFiniteType V.hom]
        (r : ℕ) (d : D) (B : MarkedMapObject Y.over.hom V.hom (r+1)),
      B.of.obj.IsStableMap →
      (letI := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
       BigJFixedPowerSymmetry (TargetPresheafAction.ofModObj T' Y.over) B) →
      (∀ p : pt ⟶ V, let Q := (markedMapPull Y.over.hom (r+1) p).obj B
                     let z := Q.of.obj.curve.marking (Fin.last r) (IsLocalRing.closedPoint ℂ)
                     connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z}) →
      (∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap (r+1) V B β = ⊤) →
      ∃ a : A r d, lift V r d a B ∧ ∀ p : pt ⟶ V, ∃ x, mark r d a x ∧
        Nonempty ((markedMapPull Y.over.hom (r+1) p).obj B ≅ x) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b hT D Param k J
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K ft inc nil good ok e U I pt M arm
  choose tag proj deg uniq using fun l : Param =>
    bigJFixed_branch_realization Y hT (k l) l.val.2 (ρ l) (R l) (inc l) (ok l)
  refine ⟨tag,proj,deg,uniq,?_⟩
  intro A mark lift V _ _ _ r d B st power thin degree
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : IsNoetherian V.left := ⟨⟩
  obtain ⟨p,hp,_⟩ := isOpen_univ.isLocallyClosed.exists_rationalPoint_mem V.hom Set.univ_nonempty
  let v : pt ⟶ V := Over.homMk p hp
  by_cases h : d ≠ 0 ∨ 3 ≤ r+1
  · let l : Param := ⟨(r,d),h⟩
    obtain ⟨a,ha,all⟩ := bigJFixed_arm_label Y F₀ i₀ hfix b hT r d (ρ l) (R l) (inc l) (nil l)
      (good l) (tag l) (proj l) V v B st power (thin v) degree
    refine ⟨fun _ => a,fun _ => ha,?_⟩
    intro w
    obtain ⟨x,hx,i⟩ := all w
    exact ⟨x,fun _ => hx,i⟩
  · exact ⟨fun g => (h g).elim,fun g => (h g).elim,
      fun w => ⟨_,fun g => (h g).elim,⟨Iso.refl _⟩⟩⟩
end HodgeAtoms
