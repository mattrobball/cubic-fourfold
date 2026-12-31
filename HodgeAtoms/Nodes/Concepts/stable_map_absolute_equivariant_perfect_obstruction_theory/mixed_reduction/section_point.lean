module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.curve_point
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- Every section of the classified curve occurs in the evaluation formula
for the universal target, with the given object of the base unchanged. -/
theorem chartSectionPoint {n : ℕ} {B C : SchPseudofunctor.{0}} {S : Scheme.{0}}
    (b : B ⟶ markedCurveStack.{0} n) (s : B ⟶ (schemeStack S).toSchPseudofunctor)
    (c : C ⟶ (universalPrestableCurve.{0} n).data.curve) (q : C ⟶ B)
    (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (T : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op T)
    (fib[b,V].prod' fib[s,V]).IsEquivalence →
    (fib[c,V].prod' (fib[q,V] ⋙ fib[s,V])).IsEquivalence →
    ∀ (x : B.obj V) (a : yoneda.obj T ⟶ (familyOf (T := T) (fib[b,V].obj x)).space.left.obj),
    a ≫ (familyOf (T := T) (fib[b,V].obj x)).space.hom.hom = 𝟙 _ →
    ∃ (y : C.obj V) (j : x ≅ fib[q,V].obj y),
      (fib[c,V].obj y).val.section_.hom ≫
        (familyHom (T := T) (cellAt e.inv V y ≫ fib[b,V].map j.inv)).left.hom = a := by
  intro V hb hc x a ha
  let R := fib[b,V].prod' fib[s,V]
  let L := fib[c,V].prod' (fib[q,V] ⋙ fib[s,V])
  let A := familyOf (T := T) (fib[b,V].obj x)
  let i : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ A.space.left :=
    InducedCategory.homMk a
  have hi : i ≫ A.space.hom = 𝟙 _ := by
    apply InducedCategory.hom_ext
    exact ha
  let z : (universalPrestableCurve.{0} n).data.curve.obj V :=
    CategoryTheory.Functor.elementsMk _ (fib[b,V].obj x) ⟨i, hi⟩
  let t := (z, fib[s,V].obj x)
  let y := L.objPreimage t
  let η := L.objObjPreimageIso t
  let h : fib[b,V].obj (fib[q,V].obj y) ≅ (fib[c,V].obj y).obj :=
    ⟨cellAt e.hom V y, cellAt e.inv V y,
      congrArg (fun m => cellAt m V y) e.hom_inv_id,
      congrArg (fun m => cellAt m V y) e.inv_hom_id⟩
  let k : R.obj (fib[q,V].obj y) ≅ R.obj x :=
    Iso.prod (h ≪≫ (fib[(universalPrestableCurve.{0} n).data.projection,V]).mapIso
      ((CategoryTheory.Prod.fst _ _).mapIso η)) ((CategoryTheory.Prod.snd _ _).mapIso η)
  let j := R.preimageIso k
  have hj : fib[b,V].map j.hom = h.hom ≫ η.hom.1.hom := by
    exact congrArg Prod.fst (R.map_preimage k.hom)
  refine ⟨y, j.symm, ?_⟩
  have he : cellAt e.inv V y ≫ fib[b,V].map j.symm.inv = η.hom.1.hom :=
    (congrArg (h.inv ≫ ·) hj).trans (h.inv_hom_id_assoc _)
  rw [he]
  exact congrArg (fun s => s.section_.hom) η.hom.1.map_val

end HodgeAtoms.Stack
