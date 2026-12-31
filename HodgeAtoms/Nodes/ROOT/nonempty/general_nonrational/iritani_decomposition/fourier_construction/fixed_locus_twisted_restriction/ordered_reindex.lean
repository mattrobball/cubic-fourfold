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

/-- Transport the pushout, its marked sections and the maps to the target
when the same ordered family is indexed by its projected targets. -/
theorem bigJFixed_ordered_reindex (Y : SmoothProjectiveComplexVariety)
    {n h : ℕ} (N : Fin (n+1) → ℕ) (u : Fin n ↪ Fin (N 0))
    (v : ∀ j : Fin n, Fin (N j.succ)) (U : Over S) (G : MarkedMapObject Y.over.hom U.hom h) :
    let Target := Fin (n+1) → Σ D : Over S, D ⟶ Y.over
    let data := fun (z : Target) (code : Fin h → Σ j, Fin (N j))
      (P : ∀ j, MarkedMapObject (z j).1.hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total) =>
    (∀ j, IsClosedImmersion (b j)) ∧
    (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) ∧
    (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
      (P j).of.obj.map ≫ pullback.fst _ _ ≫ (z j).2.left) ∧
    (∀ j, (P 0).of.obj.curve.marking (u j) ≫ b 0 =
      (P j.succ).of.obj.curve.marking (v j) ≫ b j.succ) ∧
    (∀ a, (P (code a).1).of.obj.curve.marking (code a).2 ≫ b (code a).1 = G.of.obj.curve.marking a) ∧
    (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
      (∀ j, (P 0).of.obj.curve.marking (u j) ≫ f 0 =
        (P j.succ).of.obj.curve.marking (v j) ≫ f j.succ) →
      ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j)
    ∀ (z z' : Target) (code code' : Fin h → Σ j, Fin (N j))
      (P : ∀ j, MarkedMapObject (z j).1.hom U.hom (N j))
      (P' : ∀ j, MarkedMapObject (z' j).1.hom U.hom (N j))
      (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
      (b' : ∀ j, (P' j).of.obj.curve.total ⟶ G.of.obj.curve.total),
      z = z' → code = code' → (∀ j, HEq (P j) (P' j)) → (∀ j, HEq (b j) (b' j)) →
      data z code P b → data z' code' P' b' := by
  intro Target data z z' code code' P P' b b' ez ec ep eb
  subst z' code'
  have eP : P = P' := funext fun j => eq_of_heq (ep j)
  subst P'
  have eB : b = b' := funext fun j => eq_of_heq (eb j)
  subst b'
  exact id

end HodgeAtoms
