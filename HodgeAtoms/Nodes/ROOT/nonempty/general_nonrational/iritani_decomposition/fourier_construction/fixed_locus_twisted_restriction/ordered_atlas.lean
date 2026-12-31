module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_reference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_inclusion
import HodgeAtoms.Nodes.def.stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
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
open Pseudofunctor.CoGrothendieck (map)
/-- The ordering tests on smooth charts of a slice map admitting reference families. -/
theorem bigJFixed_ordered_atlas :
    ∀ (Y : SmoothProjectiveComplexVariety) (F₀ : SmoothProjectiveComplexVariety)
      (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left] (m₀ : ℕ),
        let pt := Over.mk (𝟙 S)
    ∀ {l s : ℕ} (u : Fin l ↪ Fin s) (σ : Fin m₀ → Fin s)
      (e : effectiveNumericalCurveClasses F₀.over.hom)
      (d : Fin s → effectiveNumericalCurveClasses Y.over.hom),
    (∀ w, w ∉ Set.range u ↔ (Finset.univ.filter fun a => σ a = w).card = 1 ∧ d w = 0) →
    let D := ↥(effectiveNumericalCurveClasses Y.over.hom)
    let M := fun k : ℕ => MarkedMapObject Y.over.hom (𝟙 S) (k+1)
    let Param := {p : ℕ × D // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    ∀ (A : Param → Type) (tag : ∀ l, A l → M l.val.1 → Prop),
    (∀ l a x, tag l a x → ∃ j : ↥(representedStableMapNumericalFiber Y l.val.2),
      (degreeStableMapProperty Y (l.val.1+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x) →
    (∀ l a b x y, tag l a x → tag l b y → (x ≅ y) → a = b) →
    ∀ lift : ∀ (U : Over S) l, A l → MarkedMapObject Y.over.hom U.hom (l.val.1+1) → Prop,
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
    ∀ z : Tuple,
    ∀ (Q : (markedMapSlicePseudofunctor Y.over.hom (m₀+1)).ObjectProperty)
      [Q.IsClosedUnderMapObj] [∀ U, IsGroupoid (Q.fullsubcategory.obj U)]
      {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (δ : Z ⟶ Q.fullsubcategory),
    (∀ (D₀ : Type) [CommRing D₀] [IsNoetherianRing D₀] [ConnectedSpace (Spec (.of D₀))]
      (base : Spec (.of D₀) ⟶ S) [LocallyOfFiniteType base]
      (a : Z.obj ⟨op (Over.mk base)⟩) (r : pt ⟶ Over.mk base),
    ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧ (∃ w : pt ⟶ V, w ≫ v = r) ∧
      ∃ (t : Tuple) (τ : Equiv.Perm (Fin l)), ok z t τ ∧
      ∃ (H : Q.fullsubcategory.obj ⟨op V⟩) (P : ∀ j, MarkedMapObject (W j).hom V.hom (N j)),
        (∀ p, data V H.obj P p) ∧
        markedMapDescendedDegreeOpen F₀.structureMap (s+1) V (P 0) t.1.val.2 = ⊤ ∧
        (∀ j, lift V _ (t.2 j) (P j.succ)) ∧
        (∀ p : pt ⟶ V, ∀ j, ∃ x, tag _ (t.2 j) x ∧ Nonempty
          ((markedMapPull Y.over.hom (k j+1) p).obj (P j.succ) ≅ x)) ∧
        Nonempty ((δ.app ⟨op V⟩).toFunctor.obj ((Z.map v.op.toLoc).toFunctor.obj a) ⟶ H)) →
    let real := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m₀+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
        (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total) =>
      ∃ (part : Fin (m₀+1) → Fin (l+1)) (lab : ∀ a, Fin (N (part a))),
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
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j)
    let tp := fun (U : Over S) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
        (v : Over.mk (𝟙 S) ⟶ U) =>
      ∀ j : Fin l, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z}
    let tags := fun (U : Over S) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (t : Tuple) (v : Over.mk (𝟙 S) ⟶ U) => ∀ j, ∃ a, tag _ (t.2 j) a ∧ Nonempty
        ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ a)
    ∀ (t : Tuple) {X₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (α : X₀ ⟶ Q.fullsubcategory),
    let G := map α
    ∀ (B₀ : ∀ x : X₀.CoGrothendieck, ∀ j, MarkedMapObject (W j).hom x.base.hom (N j))
      (r : ∀ x j, (B₀ x j).of.obj.curve.total ⟶ (G.obj x).fiber.obj.of.obj.curve.total),
    (∀ x : X₀.CoGrothendieck, real x.base (G.obj x).fiber.obj (B₀ x) (r x)) →
    (∀ (x : X₀.CoGrothendieck) v, tp x.base (B₀ x) v) →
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
    (∀ x b, w x b ≫ (G.obj x).fiber.obj.of.obj.curve.toBase = 𝟙 _) →
    (∀ {x y} (g : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap Q (G.map g) =
      g.base.left ≫ w y b) →
    let good := fun V : Q.fullsubcategory.CoGrothendieck =>
      let A := V.fiber.obj.of.obj.curve
      ∃ s : Fin l → (V.base.left ⟶ A.total),
      (∀ b, s b ≫ A.toBase = 𝟙 _) ∧ (∀ b, IsClosedImmersion (s b)) ∧
      (∀ z : V.base.left, Function.Injective fun b => s b z) ∧
      (∀ (x : X₀.CoGrothendieck) (v : Over.mk (𝟙 S) ⟶ x.base) (l : G.obj x ⟶ V),
        ∃ a, ∀ b, (w x b ≫ markedMapTotalCurveMap Q l) (v.left (IsLocalRing.closedPoint ℂ)) =
          (l.base.left ≫ s (ρ a b)) (v.left (IsLocalRing.closedPoint ℂ))) ∧
      (∀ a, ∃ (x : X₀.obj ⟨op V.base⟩) (l : (α.app ⟨op V.base⟩).toFunctor.obj x ⟶ V.fiber),
        ∀ b, w ((Pseudofunctor.CoGrothendieck.ι X₀ V.base).obj x) b ≫ l.hom.iso.hom.hom.curve.hom = s (ρ a b))
    ∀ (D₀ : Type) [CommRing D₀] [IsNoetherianRing D₀] [ConnectedSpace (Spec (.of D₀))]
      (base : Spec (.of D₀) ⟶ S) [LocallyOfFiniteType base]
      (a : Z.obj ⟨op (Over.mk base)⟩) (r : pt ⟶ Over.mk base),
    ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧ (∃ w : pt ⟶ V, w ≫ v = r) ∧
      good ⟨V, (δ.app ⟨op V⟩).toFunctor.obj ((Z.map v.op.toLoc).toFunctor.obj a)⟩ := by
  intro Y F₀ i₀ hi m₀ pt l s u σ e d free D M Param A tag deg uniq lift Ls k W inc N data C stable pack Tuple ok z
    Q _ _ Z δ localChart real tp tags t X₀ α G B₀ r hr tr cr ar obj ρ w hw hn
    good D₀ _ _ _ base _ a r₀
  obtain ⟨V,v,sm,⟨p,hp⟩,y,τ,hτ,H,P,hdata,degree,lifts,tagged,⟨ambient⟩⟩ :=
    localChart D₀ base a r₀
  refine ⟨V,v,sm,⟨p,hp⟩,?_⟩
  exact bigJFixed_ordered_smooth Y F₀ i₀ u σ e d A tag deg uniq
      (fun i h => ((free i).mp h).1) stable z t y τ hτ Q α V p _ H ambient P hdata degree tagged
      B₀ r hr tr cr ar (lift V) lifts (obj V) hw hn
end HodgeAtoms
