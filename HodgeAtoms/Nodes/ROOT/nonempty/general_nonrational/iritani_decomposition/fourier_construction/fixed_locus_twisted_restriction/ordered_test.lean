module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_orbit
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits IsLocalRing Opposite
local notation "S" => Spec (CommRingCat.of ℂ)
open Pseudofunctor.CoGrothendieck
/-- A comparison of families sends the attaching points according to the
same permutation that identifies the integral tuples on the fibre. -/
theorem bigJFixed_ordered_test (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [Mono i.left]
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (e : effectiveNumericalCurveClasses F.over.hom)
    (d : Fin s → effectiveNumericalCurveClasses Y.over.hom) :
    let D := ↥(effectiveNumericalCurveClasses Y.over.hom)
    let M := fun k : ℕ => MarkedMapObject Y.over.hom (𝟙 S) (k+1)
    let Param := {p : ℕ × D // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    ∀ (A : Param → Type) (tag : ∀ l, A l → M l.val.1 → Prop),
    (∀ l a x, tag l a x → ∃ j : ↥(representedStableMapNumericalFiber Y l.val.2),
      (degreeStableMapProperty Y (l.val.1+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x) →
    (∀ l a b x y, tag l a x → tag l b y → (x ≅ y) → a = b) →
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    (∀ i, i ∉ Set.range u → (L i).card = 1) →
    let data := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U)
        (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total) =>
      ∃ (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
      let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      c (Fin.last m) = ⟨0,Fin.last s⟩ ∧
      (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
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
      ∀ j : Fin n, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    let C := ↥(representedStableMapNumericalFiber F e)
    ∀ stable : ∀ j, d (u j) ≠ 0 ∨ 3 ≤ k j + 1,
    let pack := fun j => (⟨(k j,d (u j)),stable j⟩ : Param)
    let T := C × (∀ j, A (pack j))
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    ∀ (z t : T) (Q : (markedMapSlicePseudofunctor Y.over.hom (m+1)).ObjectProperty)
      [Q.IsClosedUnderMapObj] {x y : Q.fullsubcategory.CoGrothendieck}
      (f : x ⟶ y) (v : Over.mk (𝟙 S) ⟶ x.base),
    let w := v ≫ f.base
    let G := x.fiber.obj
    let H := y.fiber.obj
    ∀ (P : ∀ j, MarkedMapObject (W j).hom x.base.hom (N j))
      (R : ∀ j, MarkedMapObject (W j).hom y.base.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
      (b' : ∀ j, (R j).of.obj.curve.total ⟶ H.of.obj.curve.total),
    data x.base G P v b → data y.base H R w b' →
    markedMapDescendedDegreeOpen F.structureMap (s+1) x.base (P 0) t.1.val.2 = ⊤ →
    markedMapDescendedDegreeOpen F.structureMap (s+1) y.base (R 0) z.1.val.2 = ⊤ →
    (∀ j, ∃ a, tag _ (t.2 j) a ∧ Nonempty
      ((markedMapPull Y.over.hom (k j+1) v).obj (P j.succ) ≅ a)) →
    (∀ j, ∃ a, tag _ (z.2 j) a ∧ Nonempty
      ((markedMapPull Y.over.hom (k j+1) w).obj (R j.succ) ≅ a)) →
    ∃ π, ok z t π ∧ ∀ j,
      ((P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 ≫ markedMapTotalCurveMap Q f)
        (v.left (closedPoint ℂ)) =
      ((R 0).of.obj.curve.marking (u (π j)).castSucc ≫ b' 0) (w.left (closedPoint ℂ)) := by
  intro D M Param A tag deg uniq L k W inc N free data C stable pack T ok z t Q _ x y f v w G H
    P R b b' hP hR hc hc' ha ha'
  let r := cartesianLift x.fiber v ≫ f
  let g : (markedMapPull Y.over.hom _ v).obj G ⟶ (markedMapPull Y.over.hom _ w).obj H :=
    r.fiber.hom
  have comm : g.iso.hom.hom.curve.hom ≫ pullback.fst H.of.obj.curve.toBase w.left =
      pullback.fst G.of.obj.curve.toBase v.left ≫ markedMapTotalCurveMap Q f := by
    have hr := congrArg (markedMapTotalCurveMap Q) (eq_ι_map_comp_cartesianLift r)
    erw [markedMapTotalCurveMap_comp,markedMapTotalCurveMap_comp,markedMapTotalCurveMap_ι,
      markedMapTotalCurveMap_cartesianLift,markedMapTotalCurveMap_cartesianLift] at hr
    exact hr.symm
  obtain ⟨⟨ρ,hρ⟩,π,fix,nodes,arms⟩ := bigJFixed_projected_nodes Y F i u σ free G H P R v w
    b b' hP hR g
  let B := fun (r : ℕ) (e : D) => ∀ h : e ≠ 0 ∨ 3 ≤ r + 1, A ⟨(r,e),h⟩
  let mark := fun r e (v : B r e) (x : M r) => ∃ h, tag ⟨(r,e),h⟩ (v h) x
  have hdeg : ∀ r e a x, mark r e a x → ∃ j : ↥(representedStableMapNumericalFiber Y e),
      (degreeStableMapProperty Y (r+1) j.val.2).prop ⟨op (Over.mk (𝟙 S))⟩ x := by
    rintro r e a x ⟨h,hx⟩
    exact deg _ _ _ hx
  have huniq : ∀ r e a b x y, mark r e a x → mark r e b y → (x ≅ y) → a = b := by
    rintro r e a b x y ⟨h,hx⟩ ⟨_,hy⟩ i
    funext h'
    exact uniq ⟨(r,e),h⟩ _ _ _ _ hx hy i
  obtain ⟨dd,arm⟩ := bigJFixed_tuple_identification Y B mark hdeg huniq k (fun j => d (u j))
    (fun j _ => t.2 j) (fun j _ => z.2 j)
    (fun j => (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ))
    (fun j => (markedMapPull Y.over.hom (k j+1) w).obj (R j.succ))
    (fun j => by obtain ⟨a,h,i⟩ := ha j; exact ⟨a,⟨stable j,h⟩,i⟩)
    (fun j => by obtain ⟨a,h,i⟩ := ha' j; exact ⟨a,⟨stable j,h⟩,i⟩) π arms
  refine ⟨π,⟨fix,dd,Subtype.ext (Prod.ext ?_ ?_),?_⟩,?_⟩
  · exact ((mem_representedStableMapNumericalFiber F e _).mp t.1.property).2.trans
      ((mem_representedStableMapNumericalFiber F e _).mp z.1.property).2.symm
  · exact bigJFixed_projected_degree F (P 0) (R 0) hc hc' v w ρ hρ
  · have eval {r s : ℕ} {d e : D} (hr : s = r) (hd : e = d) (x : B r d) (y : B s e)
        (h : HEq x y) (hx hy) : HEq (x hx) (y hy) := by
      subst s e
      rw [eq_of_heq h]
    intro j
    exact eval (bigJFixed_order_labels σ u π fix j).choose (dd j)
      (fun _ => t.2 j) (fun _ => z.2 (π j)) (arm j) (stable j) (stable (π j))
  · intro j
    obtain ⟨a,h,h'⟩ := nodes j
    rw [comm] at h'
    rw [← Category.assoc,Scheme.Hom.comp_apply,← h]
    exact h'
end HodgeAtoms
