module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The iterated pullback of a pointed curve is cartesian over its self-pullback. -/
@[blueprint "HodgeAtoms.Stack.diagonalPointedPullback"]
theorem diagonalPointedPullback {S T U V : Scheme.{0}} {q : V ⟶ S} {n : ℕ}
    (A : PrestableMap q n) (t : T ⟶ S) (ν : U ⟶ (A.pullback t).curve.total) :
    let G := A.pullback A.curve.toBase
    let G₀ := A.pullback t
    let a := ν ≫ G₀.curve.toBase
    let H := G₀.pullback a
    let j := pullback.fst A.curve.toBase t
    let b := ν ≫ j
    ∃ c : H.curve.total ⟶ G.curve.total,
      IsPullback c H.curve.toBase G.curve.toBase b ∧
      c ≫ pullback.fst A.curve.toBase A.curve.toBase = pullback.fst G₀.curve.toBase a ≫ j ∧
      ∀ i, H.curve.marking i ≫ c = b ≫ G.curve.marking i := by
  intro G G₀ a H
  let j := pullback.fst A.curve.toBase t
  let b := ν ≫ j
  let k := pullback.fst G₀.curve.toBase a
  let l := pullback.fst A.curve.toBase A.curve.toBase
  have pj : IsPullback j G₀.curve.toBase A.curve.toBase t := IsPullback.of_hasPullback _ _
  have pk : IsPullback k H.curve.toBase G₀.curve.toBase a := IsPullback.of_hasPullback _ _
  have pl : IsPullback l G.curve.toBase A.curve.toBase A.curve.toBase :=
    IsPullback.of_hasPullback _ _
  have eq : b ≫ A.curve.toBase = a ≫ t := by
    unfold b a
    erw [Category.assoc, pj.w, Category.assoc]
    rfl
  have outer : IsPullback (k ≫ j) H.curve.toBase A.curve.toBase (b ≫ A.curve.toBase) :=
    eq.symm ▸ pk.paste_horiz pj
  let c := pl.lift (k ≫ j) (H.curve.toBase ≫ b) (by erw [outer.w, Category.assoc H.curve.toBase b A.curve.toBase])
  have cl : c ≫ l = k ≫ j := pl.lift_fst _ _ _
  have cb : c ≫ G.curve.toBase = H.curve.toBase ≫ b := pl.lift_snd _ _ _
  have hc : IsPullback c H.curve.toBase G.curve.toBase b := by
    apply IsPullback.of_right _ cb pl
    erw [cl]
    exact outer
  have hm (i : Fin n) : H.curve.marking i ≫ c = b ≫ G.curve.marking i := by
    have hk : H.curve.marking i ≫ k = a ≫ G₀.curve.marking i :=
      G₀.curve.pullback_marking_fst a i
    have hj : G₀.curve.marking i ≫ j = t ≫ A.curve.marking i :=
      A.curve.pullback_marking_fst t i
    have hl : G.curve.marking i ≫ l = A.curve.toBase ≫ A.curve.marking i :=
      A.curve.pullback_marking_fst _ i
    apply pl.hom_ext
    · erw [Category.assoc, cl, ← Category.assoc, hk, Category.assoc, hj,
        Category.assoc b, hl, ← Category.assoc b, eq, Category.assoc]
    · erw [Category.assoc, cb, ← Category.assoc, H.curve.marking_comp_toBase,
        Category.id_comp, Category.assoc, G.curve.marking_comp_toBase, Category.comp_id]
  exact ⟨c,hc,cl,hm⟩

end HodgeAtoms.Stack
