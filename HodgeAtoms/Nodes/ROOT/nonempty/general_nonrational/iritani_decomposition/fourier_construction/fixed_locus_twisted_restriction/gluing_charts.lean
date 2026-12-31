module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordering_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_orbit
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Classical
open Opposite AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
open IsLocalRing
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
attribute [local instance] degreeStableMapProperty_isClosed

/-- The geometric component admits one reference tuple of the ambient degree.
Every ordered gluing with the prescribed lifts and labels has the ordering
charts for that reference, even when there is no admissible ordering. -/
theorem bigJFixed_gluing_charts :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
      ∀ (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
      let n := m₀ + 1
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let ambient := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData ambient.stack ambient.action)
      (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion ambient R.toOriginalOver c),
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
    ∀ (line : StackFiniteLocallyFreeModule (stackActionQuotient T' ambient.stack ambient.action).X),
    IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') (Fin.last m₀) line →
    ∀ {l s : ℕ} (u : Fin l ↪ Fin s) (σ : Fin m₀ → Fin s)
      (e : effectiveNumericalCurveClasses F₀.over.hom)
      (d : Fin s → effectiveNumericalCurveClasses Y.over.hom),
    (∀ w, w ∉ Set.range u ↔ (Finset.univ.filter fun a => σ a = w).card = 1 ∧ d w = 0) →
    (∃ a, IsBigJFixedShape Y F₀ i₀ (fam a) ⟨s,e,σ,d⟩) →
    let act := TargetPresheafAction.ofModObj T' Y.over
    let thin := fun (U : Over S) {k : ℕ} (B : MarkedMapObject Y.over.hom U.hom (k+1)) (p : Over.mk (𝟙 S) ⟶ U) =>
      let Q := (markedMapPull Y.over.hom (k+1) p).obj B
      let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
      connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z}
    let D := ↥(effectiveNumericalCurveClasses Y.over.hom)
    let M := fun k : ℕ => MarkedMapObject Y.over.hom (𝟙 S) (k+1)
    let Param := {p : ℕ × D // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    ∀ (A : Param → Type) (tag : ∀ l, A l → M l.val.1 → Prop),
    (∀ l a x, tag l a x → ∃ j : ↥(representedStableMapNumericalFiber Y l.val.2),
      (degreeStableMapProperty Y (l.val.1+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x) →
    (∀ l a b x y, tag l a x → tag l b y → (x ≅ y) → a = b) →
    let Arms := fun r d => ∀ h : d ≠ 0 ∨ 3 ≤ r+1, A ⟨(r,d),h⟩
    let mark := fun r d (a : Arms r d) (x : M r) => ∀ h, tag ⟨(r,d),h⟩ (a h) x
    ∀ lift : ∀ (U : Over S) l, A l → MarkedMapObject Y.over.hom U.hom (l.val.1+1) → Prop,
    ∀ classOf : ∀ l, A l → ↥(representedStableMapNumericalFiber Y l.val.2),
    (∀ U l a B, lift U l a B →
      markedMapDescendedDegreeOpen Y.structureMap (l.val.1+1) U B (classOf l a).val.2 = ⊤) →
    let Lift := fun (U : Over S) r d (a : Arms r d) (B : MarkedMapObject Y.over.hom U.hom (r+1)) =>
      ∀ h, lift U _ (a h) B
    (∀ (U : Over S) [ConnectedSpace U.left] [IsAffine U.left] [LocallyOfFiniteType U.hom],
      ∀ k d (B : MarkedMapObject Y.over.hom U.hom (k+1)),
      B.of.obj.IsStableMap → BigJFixedPowerSymmetry act B →
      (∀ p, thin U B p) →
      (∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap (k+1) U B β = ⊤) →
      ∃ a : Arms k d, Lift U k d a B ∧ ∀ p : Over.mk (𝟙 S) ⟶ U, ∃ x, mark k d a x ∧
        Nonempty ((markedMapPull Y.over.hom (k+1) p).obj B ≅ x)) →
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let C := ↥(representedStableMapNumericalFiber F₀ e)
    ∀ stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ k j + 1,
    let pack := fun j => (⟨(k j,d (u j)),stable j⟩ : Param)
    let Tuple := C × (∀ j, A (pack j))
    let ok := fun (z t : Tuple) (π : Equiv.Perm (Fin l)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    ∃ z : Tuple, ((show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i₀) z.1.val.2) +
        ∑ j : Fin l, (classOf _ (z.2 j)).val.2 = β) ∧
    letI := degreeStableMapProperty_isClosed Y n β
    let Q := degreeStableMapProperty Y n β
    ∀ (t : Tuple) (X : FppfSliceStack S) (α : X.val ⟶ Q.fullsubcategory)
      (ψ : StackOver.Hom (OnBase X) R.stackOver),
    (∀ V, Nonempty (R.toOriginalOver.left.app V).toFunctor.FullyFaithful) →
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp R.toOriginalOver.left)
      (StackOver.ofSliceMap X.property.1 ambient.stack.property.1 X.property.2 ambient.stack.property.2 α).left) →
    let dC := t.1.val.2
    let dB := fun j => (classOf _ (t.2 j)).val.2
    ∀ (p : X.val ⟶ (degreeStableMapProperty F₀ (s+1) dC).fullsubcategory)
      (q : ∀ j, X.val ⟶ (degreeStableMapProperty Y (k j+1) (dB j)).fullsubcategory),
    bigJFixed_isOrderedGluing i₀ u σ dC dB β X p q α (fun j => tag _ (t.2 j))
      (fun U j => lift U _ (t.2 j)) →
    let ρ := Function.Embedding.subtype (ok z t)
    let L₀ := OnBase X
    let ι₀ := I.component
    ∀ D₀ : ClosedSubstack L₀.X,
    (∀ (U : Scheme.{0}) (x : L₀.X.toSchPseudofunctor.obj ⟨op U⟩),
      D₀.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.stackOver.X from stackPointsMap ψ.left (StackPoints.ofObj x u)) = c) →
    IsSeparatedDMFiniteType R.stackOver →
    representableOpenImmersion L₀.X.toSchPseudofunctor
      (D₀.toStackOver L₀).X.toSchPseudofunctor (D₀.inclusionOver L₀).left →
    bigJFixed_hasOrderingCharts ρ ψ ι₀ D₀ := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix m₀ β n hT b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro ambient
  let := (torusReparametrizations_isFiltered hT).1
  intro R c I pt q fam line hline l s u σ e d free sh act₀ thin D M Param A tag deg uniq
    Arms mark lift classOf hd Lift label Ls k C stable pack Tuple ok
  have reference := bigJFixed_ordered_orbit Y F₀ i₀ hfix m₀ β b R c I line hline
    u σ e d free sh A tag deg uniq lift classOf hd label stable
  refine reference.imp fun z hz => ⟨hz.1,?_⟩
  intro Q t X α ψ hg cell dC dB p q hglue ρ L₀ ι₀ D₀ hD hR ho
  have data := (bigJFixed_isOrderedGluing_iff i₀ u σ dC dB β X p q α
    (fun j => tag _ (t.2 j)) (fun U j => lift U _ (t.2 j))).mp hglue
  extract_lets -descend at data
  refine data.elim fun B parts => parts.elim fun g G => ?_
  refine (bigJFixed_hasOrderingCharts_iff ρ ψ ι₀ D₀).mpr ?_
  have chart := hz.2 t X α ψ hg cell
  extract_lets -descend at chart
  with_reducible_and_instances
    exact chart B g (fun x => (G.1 x).2.2) G.2.2.2.1 G.2.2.2.2.1 G.2.2.2.2.2.1
      G.2.1 G.2.2.1 D₀ hD hR ho

end HodgeAtoms
