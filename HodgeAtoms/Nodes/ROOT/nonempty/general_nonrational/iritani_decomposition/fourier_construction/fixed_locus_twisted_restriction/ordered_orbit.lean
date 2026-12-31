module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_reference_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_stationary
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
/-- Choose a single reference tuple of the given total homology class on a
geometric component. The same tuple controls the ordering charts of every
matching with the given arm labels, including empty ordering types. -/
theorem bigJFixed_ordered_orbit :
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
    let W := Fin.cons (α := fun _ : Fin (l+1) => Over S) F₀.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i₀ (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (l+1) => ℕ) (s+1) (fun j => k j + 1)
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
    let X₀ := X.val
    let tp := fun (U : Over S) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
        (v : Over.mk (𝟙 S) ⟶ U) =>
      ∀ j : Fin l, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z}
    let tags := fun (U : Over S) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (t : Tuple) (v : Over.mk (𝟙 S) ⟶ U) => ∀ j, ∃ a, tag _ (t.2 j) a ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ a)
    let G := map α
    ∀ (B₀ : ∀ x : X₀.CoGrothendieck, ∀ j, MarkedMapObject (W j).hom x.base.hom (N j))
      (r : ∀ x j, (B₀ x j).of.obj.curve.total ⟶ (G.obj x).fiber.obj.of.obj.curve.total),
    (∀ x : X₀.CoGrothendieck,
      let H := (G.obj x).fiber.obj
      let P := B₀ x
      let b := r x
      ∃ (part : Fin (m₀+1) → Fin (l+1)) (lab : ∀ a, Fin (N (part a))),
      let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      c (Fin.last m₀) = ⟨0,Fin.last s⟩ ∧
      (∀ a : Fin m₀, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
      (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
      (∀ j, (P j).of.obj.IsStableMap) ∧
      (∀ j, IsClosedImmersion (b j)) ∧
      (∀ j, b j ≫ H.of.obj.curve.toBase = (P j).of.obj.curve.toBase) ∧
      (∀ j, b j ≫ H.of.obj.map ≫ pullback.fst _ _ =
        (P j).of.obj.map ≫ pullback.fst _ _ ≫ (inc j).left) ∧
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) ∧
      (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = H.of.obj.curve.marking a) ∧
      (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
        (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
          (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
        ∃! l : H.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) ∧
      ∀ v, tp x.base P v) →
    (∀ x : X₀.CoGrothendieck, markedMapDescendedDegreeOpen F₀.structureMap (s+1) x.base (B₀ x 0) t.1.val.2 = ⊤) →
    (∀ (x : X₀.CoGrothendieck) v, tags x.base (B₀ x) t v) →
    (∀ U : Over S,
    let J := (Pseudofunctor.CoGrothendieck.ι X₀ U).obj
    ∀ (C : MarkedMapObject F₀.over.hom U.hom (s+1))
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
      (degreeStableMapProperty F₀ (s+1) t.1.val.2).prop ⟨op U⟩ C →
      (∀ j, lift U _ (t.2 j) (M j)) →
      (∀ j, C.of.obj.curve.marking (u j).castSucc ≫ C.of.obj.map ≫ pullback.fst _ _ ≫ i₀.left =
        (M j).of.obj.curve.marking (Fin.last (k j)) ≫ (M j).of.obj.map ≫ pullback.fst _ _) →
      ∃ x, Nonempty (B₀ (J x) 0 ≅ C) ∧ ∀ j : Fin l, Nonempty (B₀ (J x) j.succ ≅ M j)) →
    let ρ := Function.Embedding.subtype (ok z t)
    let w := fun x j => (B₀ x 0).of.obj.curve.marking (u j).castSucc ≫ r x 0
    (∀ {x y} (g : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap Q (G.map g) =
      g.base.left ≫ w y b) →
    (∀ (V : Over S) (x y : X₀.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((Pseudofunctor.CoGrothendieck.«ι» X₀ V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((Pseudofunctor.CoGrothendieck.«ι» X₀ V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) →
    let L₀ := OnBase X
    let F := OnBase I.stack
    let ι₀ := I.component
    ∀ D₀ : ClosedSubstack L₀.X,
    (∀ (U : Scheme.{0}) (x : L₀.X.toSchPseudofunctor.obj ⟨op U⟩),
      D₀.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.stackOver.X from stackPointsMap ψ.left (StackPoints.ofObj x u)) = c) →
    IsSeparatedDMFiniteType R.stackOver →
    representableOpenImmersion L₀.X.toSchPseudofunctor
      (D₀.toStackOver L₀).X.toSchPseudofunctor (D₀.inclusionOver L₀).left →
    (∀ x : (D₀.toStackOver L₀).X.toSchPseudofunctor.obj ⟨op S⟩,
      (D₀.toStackOver L₀).str x = 𝟙 S → Nonempty (Subtype (ok z t))) ∧
    ∃ (Y : Scheme.{0}) (f : Y ⟶ S) (k : ℕ) (P : (markedMapSlicePseudofunctor f k).ObjectProperty)
      (_inst : P.IsClosedUnderMapObj),
    letI := _inst
    ∃ (hP : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
      P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let M : FppfSliceStack S := ⟨P.fullsubcategory, hP⟩
    ∃ (X₀ : FppfSliceStack S) (E : StackOver.Hom L₀ (OnBase X₀))
      (r : StackOver.Hom R.stackOver (OnBase M)) (α : X₀.val ⟶ P.fullsubcategory),
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) ∧
    (∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (ψ.left.vcomp r.left)) ∧
    let B := D₀.toStackOver L₀
    let X := X₀.val
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X := (D₀.inclusionOver L₀).left.vcomp E.left
    let i : F.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory := ι₀.left.vcomp r.left
    let G := Pseudofunctor.CoGrothendieck.map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∃ w : ∀ x, Fin l → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) ∧
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) ∧
    (∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((Pseudofunctor.CoGrothendieck.«ι» X V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((Pseudofunctor.CoGrothendieck.«ι» X V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) ∧
    (∀ z : F.X.toSchPseudofunctor.obj ⟨op S⟩, F.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) F.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T₀ := (Pseudofunctor.CoGrothendieck.map (p ≫ i)).obj o
    let A := T₀.fiber.1.fiber.obj.of.obj.curve
    ∃ s : Fin l → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T₀.fiber.2 = 𝟙 U) ∧
    (∀ b, AlgebraicGeometry.IsClosedImmersion (s b)) ∧
    (∀ z : U, Function.Injective fun b => s b z) ∧
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T₀.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T₀.fiber.2) (IsLocalRing.closedPoint ℂ))) ∧
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T₀.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T₀.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z)) := by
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
    Arms mark lift classOf hd Lift label Ls k W inc N C stable pack Tuple ok
  have stationary := bigJFixed_shape_stationary Y F₀ i₀ hfix b hT m₀ β (Z := R.stackOver) (p := R.toOriginalOver) (c := c) I line hline
    sh.choose ⟨s,e,σ,d⟩ sh.choose_spec
  have reference := bigJFixed_reference_glue Y F₀ i₀ hfix m₀ β b R c I stationary
    u σ e d free sh A tag deg uniq classOf (fun U _ _ _ k d B hs hp ht hc =>
      (label U k d B hs hp ht hc).imp fun a h => ⟨fun t => hd U _ (a t) B (h.1 t), h.2⟩) stable
  refine reference.elim fun z h => ⟨z,h.1,?_⟩
  with_reducible_and_instances
    exact bigJFixed_ordered_reference_total Y F₀ i₀ hfix m₀ β b R c I stationary
      u σ e d free sh A tag deg uniq lift label stable z h.2.2

end HodgeAtoms
