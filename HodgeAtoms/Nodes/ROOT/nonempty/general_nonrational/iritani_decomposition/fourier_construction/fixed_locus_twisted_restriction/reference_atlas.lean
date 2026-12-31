module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_mark
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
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
/-- For stationary output on every complex fibre, a realized ordered shape and uniform branch labeling give a smooth connected affine reference chart with whole-family lifts and a comparison with the ambient family. -/
theorem bigJFixed_reference_atlas_geometric :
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
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
    (∀ w : I.stack.val.obj ⟨op pt⟩,
    let ξ := fam w
    ∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
      (k : Q'.left ⟶ ξ.of.obj.curve.total) (_ : k ≫ ξ.of.obj.curve.toBase = Q'.hom)
      (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range k)
      (f : Q' ⟶ Y.over), k ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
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
    ∀ (A : ℕ → ↥(effectiveNumericalCurveClasses Y.over.hom) → Type)
      (tag : ∀ k d, A k d → MarkedMapObject Y.over.hom (𝟙 S) (k+1) → Prop)
      (Lift : ∀ (V : Over S) k d, A k d → MarkedMapObject Y.over.hom V.hom (k+1) → Prop),
    (∀ (U : Over S) [ConnectedSpace U.left] [IsAffine U.left] [LocallyOfFiniteType U.hom],
      ∀ k d (B : MarkedMapObject Y.over.hom U.hom (k+1)),
      B.of.obj.IsStableMap → BigJFixedPowerSymmetry act B →
      (∀ p, thin U B p) →
      (∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap (k+1) U B β = ⊤) →
      ∃ a : A k d, Lift U k d a B ∧ ∀ p : Over.mk (𝟙 S) ⟶ U, ∃ x, tag k d a x ∧
        Nonempty ((markedMapPull Y.over.hom (k+1) p).obj B ≅ x)) →
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (l+1) => Over S) F₀.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i₀ (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (l+1) => ℕ) (s+1) (fun j => k j + 1)
    let data := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m₀+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U) =>
      ∃ (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
        (part : Fin (m₀+1) → Fin (l+1)) (lab : ∀ a, Fin (N (part a))),
      let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      c (Fin.last m₀) = ⟨0,Fin.last s⟩ ∧
      (∀ a : Fin m₀, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
      (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
      (∀ j, (P j).of.obj.IsStableMap) ∧
      (∀ j, IsClosedImmersion (b j)) ∧
      (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) ∧
      (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
        (P j).of.obj.map ≫ pullback.fst _ _ ≫ (inc j).left) ∧
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) ∧
      (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = G.of.obj.curve.marking a) ∧
      (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
        (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
          (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) ∧
      ∀ j : Fin l, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z}
    let C := ↥(representedStableMapNumericalFiber F₀ e)
    let Tuple := C × (∀ j, A (k j) (d (u j)))
    ∀ (D : Type) [CommRing D] [IsNoetherianRing D] [ConnectedSpace (Spec (.of D))]
      (base : Spec (.of D) ⟶ S) [LocallyOfFiniteType base]
      (a : I.stack.val.obj ⟨op (Over.mk base)⟩) (r : pt ⟶ Over.mk base),
    ∃ (V : Over S) (_ : ConnectedSpace V.left) (_ : IsAffine V.left) (v : V ⟶ Over.mk base), Smooth v.left ∧
      ∃ w : pt ⟶ V, w ≫ v = r ∧
      ∃ (z : Tuple) (G : MarkedMapObject Y.over.hom V.hom (m₀+1))
        (P : ∀ j, MarkedMapObject (W j).hom V.hom (N j)),
        (∀ p, data V G P p) ∧
        markedMapDescendedDegreeOpen F₀.structureMap (s+1) V (P 0) z.1.val.2 = ⊤ ∧
        (∀ j, Lift V _ _ (z.2 j) (P j.succ)) ∧
        (∀ p : pt ⟶ V, ∀ j, ∃ x, tag _ _ (z.2 j) x ∧ Nonempty
          ((markedMapPull Y.over.hom (k j+1) p).obj (P j.succ) ≅ x)) ∧
        (let qV := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op V)
         let aV := (I.stack.val.map v.op.toLoc).toFunctor.obj a
         Nonempty (G ≅ (show MarkedMapObject Y.over.hom V.hom n from
           ((I.equivariant.app ⟨qV⟩).toFunctor.obj aV).obj))) ∧
        ∀ p : pt ⟶ V, Nonempty (fam ((I.stack.val.map (p ≫ v).op.toLoc).toFunctor.obj a) ≅
          (markedMapPull Y.over.hom n p).obj G) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix m₀ β n hT b
  have const := bigJFixed_shape_constant_geometric Y F₀ i₀ hfix m₀ β b
  have chart := bigJFixed_reference_local_lift Y F₀ i₀ hfix b
  have hit := fun (U : Over S) [PreconnectedSpace U.left] {m : ℕ} =>
    bigJFixed_mark_factor Y F₀ i₀ hfix b U (m := m)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X
  let := (torusReparametrizations_isFiltered hT).1
  intro R c I pt q fam stationary l s u σ e d free sh A₀ thin A tag Lift label
    Ls k W inc N data C Tuple D _ _ _ base _ w r
  let := degreeStableMapProperty_isClosed Y n β
  let U := Over.mk base
  let z := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op U)
  let G : MarkedMapObject Y.over.hom base n := ((I.equivariant.app ⟨z⟩).toFunctor.obj w).obj
  have stable : G.of.obj.IsStableMap := by
    as_aux_lemma =>
      exact stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable (Y := Y)
        (n := n) (β := β) («T» := ⟨op U⟩) (ξ := G)
        ((I.equivariant.app ⟨z⟩).toFunctor.obj w).property)
  have cmp (s : pt ⟶ U) : Nonempty (fam ((I.stack.val.map s.op.toLoc).toFunctor.obj w) ≅
      (markedMapPull Y.over.hom n s).obj G) :=
    bigJFixed_family_pull 1 Y hT n β I w s
  obtain ⟨a,ha⟩ := sh
  obtain ⟨er⟩ := cmp r
  let g : Σ t : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin t) ×
    (Fin t → effectiveNumericalCurveClasses Y.over.hom) := ⟨s,e,σ,d⟩
  have hs := bigJFixed_shape_iso Y F₀ i₀ er.hom g
    (const R c I stationary g a _ ha)
  have per : ∀ l : pt ⟶ (T').X, IsOfFinOrder l →
      ∃ z : G.of.obj.curve ≅ G.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
        z.hom.hom ≫ G.of.obj.map = G.of.obj.map ≫
          (A₀.act U (SemiCartesianMonoidalCategory.toUnit U ≫ l)).hom := by
    intro l hl
    apply bigJFixed_component_period 1 Y hT n β I U w
    let f := (yonedaGrp.obj T').map (SemiCartesianMonoidalCategory.toUnit U).op
    obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hl
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,?_⟩
    change (f l) ^ k = 1
    erw [← map_pow,he,map_one]
  have : ConnectedSpace U.left := inferInstanceAs (ConnectedSpace (Spec (.of D)))
  have germ := bigJFixed_germ_iso Y.over er.inv (Fin.last m₀)
    (stationary _)
  obtain ⟨V,conn,aff,v,sm,w₀,hw,z,P,hdata,degree,lifts,tags⟩ := chart D base m₀ G r stable per
    (hit U G r g per hs r) germ (bigJFixed_family_symmetry 1 Y hT n β I U w)
    u σ e d free hs A tag Lift label
  refine ⟨V,conn,aff,v,sm,w₀,hw,z,_,P,hdata,degree,lifts,tags,?_,fun p => ?_⟩
  · obtain ⟨ev⟩ := bigJFixed_family_pull 1 Y hT n β I w v
    exact ⟨ev.symm⟩
  obtain ⟨ep⟩ := cmp (p ≫ v)
  exact ⟨ep ≪≫ (markedMapPullComp Y.over.hom n v p).app G⟩

/-- A selected component realizing an ordered shape admits a uniform
reference tuple on a smooth neighbourhood of each complex test point. -/
theorem bigJFixed_reference_atlas :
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
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
    let F := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ (x : LocalizedEquivariantChow F), x ≠ 0 →
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
      IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') (Fin.last m₀) L →
      IsNilpotent (localizedEquivariantChernCap F
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' F.stack X.stack
          F.action X.action I.equivariant).left L) 1) →
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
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
    ∀ (A : ℕ → ↥(effectiveNumericalCurveClasses Y.over.hom) → Type)
      (tag : ∀ k d, A k d → MarkedMapObject Y.over.hom (𝟙 S) (k+1) → Prop)
      (Lift : ∀ (V : Over S) k d, A k d → MarkedMapObject Y.over.hom V.hom (k+1) → Prop),
    (∀ (U : Over S) [ConnectedSpace U.left] [IsAffine U.left] [LocallyOfFiniteType U.hom],
      ∀ k d (B : MarkedMapObject Y.over.hom U.hom (k+1)),
      B.of.obj.IsStableMap → BigJFixedPowerSymmetry act B →
      (∀ p, thin U B p) →
      (∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap (k+1) U B β = ⊤) →
      ∃ a : A k d, Lift U k d a B ∧ ∀ p : Over.mk (𝟙 S) ⟶ U, ∃ x, tag k d a x ∧
        Nonempty ((markedMapPull Y.over.hom (k+1) p).obj B ≅ x)) →
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (l+1) => Over S) F₀.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i₀ (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (l+1) => ℕ) (s+1) (fun j => k j + 1)
    let data := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m₀+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U) =>
      ∃ (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
        (part : Fin (m₀+1) → Fin (l+1)) (lab : ∀ a, Fin (N (part a))),
      let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      c (Fin.last m₀) = ⟨0,Fin.last s⟩ ∧
      (∀ a : Fin m₀, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
      (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
      (∀ j, (P j).of.obj.IsStableMap) ∧
      (∀ j, IsClosedImmersion (b j)) ∧
      (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) ∧
      (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
        (P j).of.obj.map ≫ pullback.fst _ _ ≫ (inc j).left) ∧
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) ∧
      (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = G.of.obj.curve.marking a) ∧
      (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
        (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
          (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) ∧
      ∀ j : Fin l, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z}
    let C := ↥(representedStableMapNumericalFiber F₀ e)
    let Tuple := C × (∀ j, A (k j) (d (u j)))
    ∀ (D : Type) [CommRing D] [IsNoetherianRing D] [ConnectedSpace (Spec (.of D))]
      (base : Spec (.of D) ⟶ S) [LocallyOfFiniteType base]
      (a : I.stack.val.obj ⟨op (Over.mk base)⟩) (r : pt ⟶ Over.mk base),
    ∃ (V : Over S) (_ : ConnectedSpace V.left) (_ : IsAffine V.left) (v : V ⟶ Over.mk base), Smooth v.left ∧
      ∃ w : pt ⟶ V, w ≫ v = r ∧
      ∃ (z : Tuple) (G : MarkedMapObject Y.over.hom V.hom (m₀+1))
        (P : ∀ j, MarkedMapObject (W j).hom V.hom (N j)),
        (∀ p, data V G P p) ∧
        markedMapDescendedDegreeOpen F₀.structureMap (s+1) V (P 0) z.1.val.2 = ⊤ ∧
        (∀ j, Lift V _ _ (z.2 j) (P j.succ)) ∧
        (∀ p : pt ⟶ V, ∀ j, ∃ x, tag _ _ (z.2 j) x ∧ Nonempty
          ((markedMapPull Y.over.hom (k j+1) p).obj (P j.succ) ≅ x)) ∧
        (let qV := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op V)
         let aV := (I.stack.val.map v.op.toLoc).toFunctor.obj a
         Nonempty (G ≅ (show MarkedMapObject Y.over.hom V.hom n from
           ((I.equivariant.app ⟨qV⟩).toFunctor.obj aV).obj))) ∧
        ∀ p : pt ⟶ V, Nonempty (fam ((I.stack.val.map (p ≫ v).op.toLoc).toFunctor.obj a) ≅
          (markedMapPull Y.over.hom n p).obj G) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix m₀ β n hT b
  have geom := bigJFixed_reference_atlas_geometric Y F₀ i₀ hfix m₀ β b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X
  let := (torusReparametrizations_isFiltered hT).1
  intro R c I F x hx L hL hnil
  exact geom R c I (bigJFixed_stationary_mark Y hT n β (Fin.last m₀) I x hx L hL hnil)
end HodgeAtoms
