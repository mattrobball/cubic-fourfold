module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing_data
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory


/-- At the attaching point of an arm, evaluation on the central piece followed by
the inclusion agrees with evaluation at the last mark of the arm. -/
theorem bigJFixed_ordered_node {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (glued : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift)
  (x : X.val.CoGrothendieck) (j : Fin n) :
    let k := fun j => (Finset.univ.filter fun a => σ a = u j).card
    let H := ((Pseudofunctor.CoGrothendieck.map p).obj x).fiber.obj.of.obj
    let M := ((Pseudofunctor.CoGrothendieck.map (q j)).obj x).fiber.obj.of.obj
    H.curve.marking (u j).castSucc ≫ H.map ≫ pullback.fst _ _ ≫ f.left =
      M.curve.marking (Fin.last (k j)) ≫ M.map ≫ pullback.fst _ _ := by
  intro k H M
  have h := (bigJFixed_isOrderedGluing_iff f u σ d β total X p q α tag lift).mp glued
  obtain ⟨A,b,hx,_⟩ := h
  obtain ⟨hp,hq,part,lab,hl,hc,ha,_,_,_,ht,hn,hm,_⟩ := hx x
  let G := ((Pseudofunctor.CoGrothendieck.map α).obj x).fiber.obj.of.obj
  let V := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
  let t := Fin.cons (α := fun j => V j ⟶ Y.over) f (fun _ => 𝟙 Y.over)
  let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
  let ev := fun z : Σ j, Fin (N j) =>
    (A x z.1).of.obj.curve.marking z.2 ≫ (A x z.1).of.obj.map ≫ pullback.fst _ _ ≫ (t z.1).left
  have key : ev ⟨0,(u j).castSucc⟩ = ev ⟨j.succ,Fin.last (k j)⟩ := by
    have l1 := congrArg ((A x 0).of.obj.curve.marking (u j).castSucc ≫ ·) (ht 0)
    have l2 := congrArg ((A x j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ ·) (ht j.succ)
    exact l1.symm.trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ G.map ≫ pullback.fst _ _) (hn j))).trans ((Category.assoc _ _ _).trans l2))
  have cent : ev ⟨0,(u j).castSucc⟩ =
      H.curve.marking (u j).castSucc ≫ H.map ≫ pullback.fst _ _ ≫ f.left := by
    exact congrArg (fun P : MarkedMapObject F.over.hom x.base.hom (m+1) =>
      P.of.obj.curve.marking (u j).castSucc ≫ P.of.obj.map ≫ pullback.fst _ _ ≫ f.left) hp
  refine cent.symm.trans (key.trans ?_)
  have e := congrArg (fun P : MarkedMapObject Y.over.hom x.base.hom (k j+1) =>
    P.of.obj.curve.marking (Fin.last (k j)) ≫ P.of.obj.map ≫ pullback.fst _ _ ≫ 𝟙 Y.scheme) (hq j)
  exact e.trans (congrArg (fun t => M.curve.marking (Fin.last (k j)) ≫ M.map ≫ t)
    (Category.comp_id (pullback.fst Y.over.hom x.base.hom)))

end HodgeAtoms
