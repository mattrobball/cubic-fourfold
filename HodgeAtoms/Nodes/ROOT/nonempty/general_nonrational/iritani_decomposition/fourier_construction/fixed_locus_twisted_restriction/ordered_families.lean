module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inclusion_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_total
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
/-- Change only the indexing of targets of the pieces, retaining the original maps
and closed immersions of the centre and each arm. -/
theorem bigJFixed_ordered_families (F Y : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) {n s m : ℕ} (u : Fin n ↪ Fin s) (k : Fin n → ℕ)
    (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m+1)) :
    let V := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let a := Fin.cons (α := fun j => (V j).over ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    ∀ (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
    let data := fun (z : Fin (n+1) → Σ D : Over S, D ⟶ Y.over)
        (P : ∀ j, MarkedMapObject (z j).1.hom U.hom (N j))
        (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total) =>
    (∀ j, (P j).of.obj.IsStableMap) ∧
    (∀ j, IsClosedImmersion (b j)) ∧
    (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) ∧
    (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
      (P j).of.obj.map ≫ pullback.fst _ _ ≫ (z j).2.left) ∧
    (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
      (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) ∧
    (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = G.of.obj.curve.marking a) ∧
    (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
      ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j)
    ∀ (P : ∀ j, MarkedMapObject (V j).over.hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total),
    data (fun j => ⟨(V j).over,a j⟩) P b →
    ∃ (R : ∀ j, MarkedMapObject (W j).hom U.hom (N j))
      (r : ∀ j, (R j).of.obj.curve.total ⟶ G.of.obj.curve.total),
    (∀ j, HEq (R j) (P j)) ∧ (∀ j, HEq (r j) (b j)) ∧
    data (fun j => ⟨W j,inc j⟩) R r := by
  intro V a W inc N part lab data P b h
  let Z := Fin (n+1) → Σ D : Over S, D ⟶ Y.over
  let z : Z := fun j => ⟨(V j).over,a j⟩
  have aux (w : Z) (e : z = w) :
      ∃ (R : ∀ j, MarkedMapObject (w j).1.hom U.hom (N j))
        (r : ∀ j, (R j).of.obj.curve.total ⟶ G.of.obj.curve.total),
      (∀ j, HEq (R j) (P j)) ∧ (∀ j, HEq (r j) (b j)) ∧ data w R r := by
    subst w
    exact ⟨P,b,fun _ => HEq.rfl,fun _ => HEq.rfl,h⟩
  apply aux (fun j => ⟨W j,inc j⟩)
  funext j
  cases j using Fin.cases <;> rfl
end HodgeAtoms
