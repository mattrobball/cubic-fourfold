module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projected_orbit
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_realization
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
/-- Extract the two tests on the pieces and the section equation from ordered support. -/
theorem bigJFixed_ordered_data (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over)
    {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    let data := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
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
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j)
    let thin := fun (U : Over S) (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
        (v : Over.mk (𝟙 S) ⟶ U) =>
      ∀ j : Fin n, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    ∀ (Q : (markedMapSlicePseudofunctor Y.over.hom (m+1)).ObjectProperty)
      [Q.IsClosedUnderMapObj] {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (α : X ⟶ Q.fullsubcategory),
    let G := map α
    ∀ (R : ∀ x : X.CoGrothendieck, ∀ j, MarkedMapObject (W j).hom x.base.hom (N j))
      (r : ∀ x j, (R x j).of.obj.curve.total ⟶ (G.obj x).fiber.obj.of.obj.curve.total),
    (∀ x : X.CoGrothendieck,
      let H := (G.obj x).fiber.obj
      let P := R x
      let b := r x
      ∃ (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
      let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      c (Fin.last m) = ⟨0,Fin.last s⟩ ∧
      (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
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
      ∀ v, thin x.base P v) →
    (∀ x : X.CoGrothendieck, data x.base (G.obj x).fiber.obj (R x) (r x)) ∧
    (∀ (x : X.CoGrothendieck) v, thin x.base (R x) v) ∧
    let w := fun x j => (R x 0).of.obj.curve.marking (u j).castSucc ≫ r x 0
    ∀ x j, w x j ≫ (G.obj x).fiber.obj.of.obj.curve.toBase = 𝟙 _ := by
  intro L k W inc N data thin Q _ X α G R r hr
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨part,lab,ho,hc,ha,st,cl,base,mp,att,mk,gl,_⟩ := hr x
    exact ⟨part,lab,ho,hc,ha,st,cl,base,mp,att,mk,gl⟩
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hr x
    exact h
  · intro w x j
    obtain ⟨_,_,_,_,_,_,_,base,_⟩ := hr x
    unfold w
    rw [Category.assoc,base]
    exact (R x 0).of.obj.curve.marking_comp_toBase _
end HodgeAtoms
