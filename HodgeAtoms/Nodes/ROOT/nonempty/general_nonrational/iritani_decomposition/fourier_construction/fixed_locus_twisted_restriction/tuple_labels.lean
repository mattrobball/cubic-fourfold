module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_labels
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

open scoped TensorProduct Classical
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open IsLocalRing
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- The labels in the inverse tuple indexing identify the arm components
on complex points and lift the corresponding moving families. -/
theorem bigJFixed_tuple_labels :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
    IsTorusFixedComponent Y F i →
    ∀ δ₀ : {δ : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny δ},
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let m₁ := fun l : Param => l.val.1
    let J := fun l : Param => ↥(representedStableMapNumericalFiber Y l.val.2)
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : ∀ l, J l → {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun l (j : J l) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T' hT (m₁ l+1) j.val.2 (𝟙 T')
    ∀ R : ∀ l j, ReparametrizedHomotopyFixedData (Z l j).stack (Z l j).action,
    let K := fun l j => ConnectedComponents (StackPoints (R l j).stackOver.X)
    ∀ (_fK : ∀ l j, Fintype (K l j))
      (inc : ∀ l j c, FixedComponentLocalizationInclusion (Z l j) (R l j).toOriginalOver c)
      (nil : ∀ l j, K l j → Prop),
    let X := fun l j c => StackOver.ofSlice (inc l j c).stack.val
      (inc l j c).stack.property.1 (inc l j c).stack.property.2
    let f := fun l (j : J l) (c : K l j) (a : Fin (m₁ l+1)) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      cmp (inc l j c).component (cmp (R l j).toOriginalOver
        (stableMapMarkedEvaluationOver Y T' hT (m₁ l+1) j.val.2 (𝟙 T') a))
    let hit := fun l j c => ∃ (x : (X l j c).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
      p ≫ i.left = (((f l j c (Fin.last (m₁ l))).left.app ⟨op S⟩).toFunctor.obj x).down.as
    ∀ eligible : ∀ l j, K l j → Prop,
    (∀ l j c, eligible l j c ↔ ¬ nil l j c ∧ hit l j c) →
    let num := fun l j => (Fintype.equivFin (K l j)).symm
    let U := fun l => Σ j, {a : Fin (Fintype.card (K l j)) //
      eligible l j (num l j a)}
    let idx := fun l (x : U l) => num l x.1 x.2.val
    let I := fun l (x : U l) => inc l x.1 (idx l x)
    (∀ l j, letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
          let X := Z l j
          ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X,
            IsStableMapQuotientMarkedLine Y T' hT (m₁ l+1) j.val.2 (𝟙 T') (Fin.last (m₁ l)) L ∧
            ∀ c, let Q := trivialEquivariantDMStack (inc l j c).stack (inc l j c).isDM 1
                 nil l j c ↔ IsNilpotent (localizedEquivariantChernCap Q
                   (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
                     Q.action X.action (inc l j c).equivariant).left L) 1)) →
    let pt := Over.mk (𝟙 S)
    let M := fun r : ℕ => MarkedMapObject Y.over.hom (𝟙 S) (r+1)
    let arm := fun l (x : U l) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (I l x).stack)) =>
      ((sliceMapOfStackOverHom (F := B) (H := (Z l x.1).stack)
        (cmp (cmp p (I l x).component) (R l x.1).toOriginalOver)).app ⟨op pt⟩).toFunctor
    ∃ tag : ∀ l, U l → M (m₁ l) → Prop,
      (∀ l x B p z, tag l x (((arm l x B p).obj z).obj)) ∧
      (∀ l a x, tag l a x → ∃ j : J l,
        (degreeStableMapProperty Y (m₁ l+1) j.val.2).prop ⟨op pt⟩ x) ∧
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
        (r : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom) (B : MarkedMapObject Y.over.hom V.hom (r+1)),
      B.of.obj.IsStableMap →
      (letI := CategoryTheory.Mod.scalarRestriction δ₀.val.hom.hom Y.over
       BigJFixedPowerSymmetry (TargetPresheafAction.ofModObj T' Y.over) B) →
      (∀ p : pt ⟶ V, let Q := (markedMapPull Y.over.hom (r+1) p).obj B
                     let z := Q.of.obj.curve.marking (Fin.last r) (IsLocalRing.closedPoint ℂ)
                     connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}) →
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
  intro F i hi hfix δ₀ Param m₁ J hT
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K ft inc nil X f hit eligible eligible_iff
  let native : ∀ l j, K l j → Prop := fun l j c =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      let f := (inc l j c).component.left.vcomp ((R l j).toOriginalOver.left.vcomp
        (stableMapMarkedEvaluationOver Y T' hT (m₁ l+1) j.val.2 (𝟙 T') (Fin.last (m₁ l))).left)
      ¬ nil l j c ∧ ∃ (x : (OnBase (inc l j c).stack).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
        p ≫ i.left = ((f.app ⟨op S⟩).toFunctor.obj x).down.as
  have eq : eligible = native := by
    funext l j c
    exact propext (eligible_iff l j c)
  subst eligible
  intro num U idx I criterion
  with_reducible_and_instances
    have h := bigJFixed_inverse_labels Y F i hfix δ₀ hT
    extract_lets -descend at h
    specialize h ρ
    extract_lets -descend at h
    have data := h R inc nil criterion
    extract_lets -descend at data
    exact data

end HodgeAtoms
