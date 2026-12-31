module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_orbit
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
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
/-- Lift a reference family with all its component labels over a pointed refinement. -/
theorem bigJFixed_ordered_reference :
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
    ∀ stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ k j + 1,
    let pack := fun j => (⟨(k j,d (u j)),stable j⟩ : Param)
    let Tuple := C × (∀ j, A (pack j))
    let ok := fun (z t : Tuple) (π : Equiv.Perm (Fin l)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    let has := fun a (t : Tuple) =>
      ∃ (U : Over S) (H : MarkedMapObject Y.over.hom U.hom (m₀+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U),
      data U H P v ∧
      markedMapDescendedDegreeOpen F₀.structureMap (s+1) U (P 0) t.1.val.2 = ⊤ ∧
      (∀ j, ∃ x, tag _ (t.2 j) x ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ x)) ∧
      Nonempty (fam a ≅ (markedMapPull Y.over.hom (m₀+1) v).obj H)
    ∀ z : Tuple, (∀ b t, has b t → ∃ π, ok z t π) →
    letI := degreeStableMapProperty_isClosed Y n β
    let Q := degreeStableMapProperty Y n β
    ∀ δ : I.stack.val ⟶ Q.fullsubcategory,
    (∀ (V : Over S) (x : I.stack.val.obj ⟨op V⟩), (δ.app ⟨op V⟩).toFunctor.obj x =
      ((I.equivariant.app ⟨(yonedaGrp.obj T').singleObjSection.toFunctor.obj (op V)⟩).toFunctor.obj x)) →
    ∀ (D₀ : Type) [CommRing D₀] [IsNoetherianRing D₀] [ConnectedSpace (Spec (.of D₀))]
      (base : Spec (.of D₀) ⟶ S) [LocallyOfFiniteType base]
      (a : I.stack.val.obj ⟨op (Over.mk base)⟩) (r : pt ⟶ Over.mk base),
    ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧ (∃ w : pt ⟶ V, w ≫ v = r) ∧
      ∃ (t : Tuple) (τ : Equiv.Perm (Fin l)), ok z t τ ∧
      ∃ (H : Q.fullsubcategory.obj ⟨op V⟩) (P : ∀ j, MarkedMapObject (W j).hom V.hom (N j)),
        (∀ p, data V H.obj P p) ∧
        markedMapDescendedDegreeOpen F₀.structureMap (s+1) V (P 0) t.1.val.2 = ⊤ ∧
        (∀ j, lift V _ (t.2 j) (P j.succ)) ∧
        (∀ p : pt ⟶ V, ∀ j, ∃ x, tag _ (t.2 j) x ∧ Nonempty
          ((markedMapPull Y.over.hom (k j+1) p).obj (P j.succ) ≅ x)) ∧
        Nonempty ((δ.app ⟨op V⟩).toFunctor.obj ((I.stack.val.map v.op.toLoc).toFunctor.obj a) ⟶ H) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix m₀ β n hT b
  have localChart := bigJFixed_reference_atlas_geometric Y F₀ i₀ hfix m₀ β b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X
  let := (torusReparametrizations_isFiltered hT).1
  intro R c I pt q fam stationary l s u σ e d free sh act₀ thin D M Param A tag deg uniq
    Arms mark lift Lift label Ls k W inc N data C stable pack Tuple ok has
    z orbit
  let := degreeStableMapProperty_isClosed Y n β
  intro Q δ eval D₀ _ _ _ base _ a r
  obtain ⟨V,_,_,v,sm,w,hw,t,H,P,hdata,degree,lifts,tags,⟨ambient⟩,cmp⟩ :=
    localChart R c I stationary u σ e d free sh Arms mark Lift label D₀ base a r
  let y : Tuple := (t.1,fun j => t.2 j (stable j))
  have tagged (p : pt ⟶ V) (j : Fin l) : ∃ x, tag _ (y.2 j) x ∧ Nonempty
      ((markedMapPull Y.over.hom (k j+1) p).obj (P j.succ) ≅ x) := by
    obtain ⟨x,hx,eq⟩ := tags p j
    exact ⟨x,hx (stable j),eq⟩
  obtain ⟨τ,hτ⟩ := orbit ((I.stack.val.map (w ≫ v).op.toLoc).toFunctor.obj a) y
    ⟨V,H,P,w,hdata w,degree,tagged w,cmp w⟩
  have hH := (degreeStableMapProperty_closedUnderIso Y n β ⟨op V⟩).of_iso ambient.symm
    (((I.equivariant.app ⟨(yonedaGrp.obj T').singleObjSection.toFunctor.obj (op V)⟩).toFunctor.obj
      ((I.stack.val.map v.op.toLoc).toFunctor.obj a)).property)
  let aV := (I.stack.val.map v.op.toLoc).toFunctor.obj a
  have eq := eval V aV
  exact ⟨V,v,sm,⟨w,hw⟩,y,τ,hτ,⟨H,hH⟩,P,hdata,degree,fun j => lifts j (stable j),
    tagged,⟨eqToHom eq ≫ ⟨ambient.inv⟩⟩⟩
end HodgeAtoms
