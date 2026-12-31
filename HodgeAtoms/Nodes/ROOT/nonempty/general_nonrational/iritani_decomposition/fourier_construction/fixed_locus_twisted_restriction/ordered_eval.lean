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

/-- Evaluation of the glued family agrees with evaluation on the piece
carrying the mark, followed on the central piece by the inclusion. -/
theorem bigJFixed_ordered_eval {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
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
  (x : X.val.CoGrothendieck) :
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    let G := ((Pseudofunctor.CoGrothendieck.map α).obj x).fiber.obj.of.obj
    let H := ((Pseudofunctor.CoGrothendieck.map p).obj x).fiber.obj.of.obj
    let M := fun j => ((Pseudofunctor.CoGrothendieck.map (q j)).obj x).fiber.obj.of.obj
    (G.curve.marking (Fin.last h₀) ≫ G.map ≫ pullback.fst _ _ =
      H.curve.marking (Fin.last m) ≫ H.map ≫ pullback.fst _ _ ≫ f.left) ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u →
      G.curve.marking a.castSucc ≫ G.map ≫ pullback.fst _ _ =
      H.curve.marking (σ a).castSucc ≫ H.map ≫ pullback.fst _ _ ≫ f.left) ∧
    ∀ j (a : Fin (k j)),
      G.curve.marking ((marks (u j)).orderEmbOfFin rfl a).castSucc ≫ G.map ≫ pullback.fst _ _ =
      (M j).curve.marking a.castSucc ≫ (M j).map ≫ pullback.fst _ _ := by
  intro marks k G H M
  have h := (bigJFixed_isOrderedGluing_iff f u σ d β total X p q α tag lift).mp glued
  obtain ⟨A,b,hx,_⟩ := h
  obtain ⟨hp,hq,part,lab,hl,hc,ha,_,_,_,ht,_,hm,_⟩ := hx x
  let V := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
  let t := Fin.cons (α := fun j => V j ⟶ Y.over) f (fun _ => 𝟙 Y.over)
  let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
  let ev := fun z : Σ j, Fin (N j) =>
    (A x z.1).of.obj.curve.marking z.2 ≫ (A x z.1).of.obj.map ≫ pullback.fst _ _ ≫ (t z.1).left
  have he (v : Fin (h₀+1)) :
      G.curve.marking v ≫ G.map ≫ pullback.fst _ _ = ev ⟨part v,lab v⟩ := by
    change _ = (A x (part v)).of.obj.curve.marking (lab v) ≫ _
    exact (congrArg (· ≫ G.map ≫ pullback.fst _ _) (hm v).symm).trans
      ((Category.assoc _ _ _).trans (congrArg ((A x (part v)).of.obj.curve.marking (lab v) ≫ ·) (ht _)))
  have cent (l : Fin (m+1)) : ev ⟨0,l⟩ =
      H.curve.marking l ≫ H.map ≫ pullback.fst _ _ ≫ f.left := by
    exact congrArg (fun P : MarkedMapObject F.over.hom x.base.hom (m+1) =>
      P.of.obj.curve.marking l ≫ P.of.obj.map ≫ pullback.fst _ _ ≫ f.left) hp
  refine ⟨(he _).trans ((congrArg ev hl).trans (cent _)),
    fun a h => (he _).trans ((congrArg ev (hc a h)).trans (cent _)), ?_⟩
  intro j a
  refine (he _).trans ((congrArg ev (ha j a)).trans ?_)
  have e := congrArg (fun P : MarkedMapObject Y.over.hom x.base.hom (k j+1) =>
    P.of.obj.curve.marking a.castSucc ≫ P.of.obj.map ≫ pullback.fst _ _ ≫ 𝟙 Y.scheme) (hq j)
  exact e.trans (congrArg (fun t => (M j).curve.marking a.castSucc ≫ (M j).map ≫ t)
    (Category.comp_id (pullback.fst Y.over.hom x.base.hom)))

end HodgeAtoms
