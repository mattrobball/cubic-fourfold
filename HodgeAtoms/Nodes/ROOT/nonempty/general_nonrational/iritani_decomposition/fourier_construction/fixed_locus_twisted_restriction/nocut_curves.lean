module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_induction
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
set_option cleanup.letToHave false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

/-- With no arms the marking assignment is a bijection. On the full
matching the central and glued families have naturally isomorphic
domains, and the target maps differ by postcomposition. -/
theorem bigJFixed_nocut_curves {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  [IsClosedImmersion f.left] {m h₀ : ℕ} (u : Fin 0 ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin 0 → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (glued : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift)
  (eq : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total) :
    let C := Pseudofunctor.CoGrothendieck.map p
    let A := Pseudofunctor.CoGrothendieck.map α
    let H := fun x => (C.obj x).fiber.obj.of.obj
    let G := fun x => (A.obj x).fiber.obj.of.obj
    (∀ i, (Finset.univ.filter fun a => σ a = i).card = 1) →
    ∃ (e : Fin (h₀+1) ≃ Fin (m+1)) (b : ∀ x, (H x).curve.total ≅ (G x).curve.total),
      e (Fin.last h₀) = Fin.last m ∧
      (∀ j : Fin h₀, e j.castSucc = (σ j).castSucc) ∧
      (∀ x, (b x).hom ≫ (G x).curve.toBase = (H x).curve.toBase) ∧
      (∀ x, (b x).hom ≫ (G x).map ≫ pullback.fst _ _ = (H x).map ≫ pullback.fst _ _ ≫ f.left) ∧
      (∀ x j, (H x).curve.marking (e j) ≫ (b x).hom = (G x).curve.marking j) ∧
      (∀ {x y} (g : x ⟶ y), (b x).inv ≫ markedMapTotalCurveMap (degreeStableMapProperty F (m+1) d) (C.map g) =
        markedMapTotalCurveMap (degreeStableMapProperty Y (h₀+1) total) (A.map g) ≫ (b y).inv) := by
  intro C A H G free
  let Motive :
    ∀ (n k : ℕ) (m : Fin (n+1) → ℕ),
    ∀ {W : Fin (n+1) → SmoothProjectiveComplexVariety} {f : ∀ i, (W i).over ⟶ Y.over},
    ∀
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (_u : Fin n ↪ Fin (m 0)) (_v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (_a : ∀ j, Fin (m (c j))),
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    letI : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X.val ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let pieces := fun x i => ((L i).obj x).fiber.obj.of.obj
    let d := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (f i)) (β i)
    let totalDeg := ∑ i, d i
    let R := degreeStableMapProperty Y k totalDeg
    let _hR := degreeStableMapProperty_isClosed Y k totalDeg
    ∀ αG : X.val ⟶ R.fullsubcategory,
    let J := Pseudofunctor.CoGrothendieck.map αG
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ _b : ∀ x i, (pieces x i).curve.total ⟶ (G x).curve.total,
      Prop := fun n k m {W f} β _ _ c a p α _ =>
      let C := Pseudofunctor.CoGrothendieck.map (p 0)
      let A := Pseudofunctor.CoGrothendieck.map α
      let H := fun x => (C.obj x).fiber.obj.of.obj
      let G := fun x => (A.obj x).fiber.obj.of.obj
      n = 0 → ∃ (e : Fin k ≃ Fin (m 0)) (b : ∀ x, (H x).curve.total ≅ (G x).curve.total),
        (∀ j, (⟨c j,a j⟩ : Σ w, Fin (m w)) = ⟨0,e j⟩) ∧
        (∀ x, (b x).hom ≫ (G x).curve.toBase = (H x).curve.toBase) ∧
        (∀ x, (b x).hom ≫ (G x).map ≫ pullback.fst _ _ =
          (H x).map ≫ pullback.fst _ _ ≫ (f 0).left) ∧
        (∀ x j, (H x).curve.marking (e j) ≫ (b x).hom = (G x).curve.marking j) ∧
        ∀ {x y} (g : x ⟶ y), (b x).inv ≫
          markedMapTotalCurveMap (degreeStableMapProperty (W 0) (m 0) (β 0)) (C.map g) =
          markedMapTotalCurveMap (degreeStableMapProperty Y k _) (A.map g) ≫ (b y).inv
  have h := bigJFixed_ordered_induction f u σ d β total X p q α tag lift glued eq Motive
  specialize h (by
      intro k m W f' β u v c a _ _ _ _ Q p L pieces r d _ totalDeg R hR αG J G b _ h hsingle
      obtain ⟨ρ,e,hρ,he,_,hm,_,hn⟩ := hsingle
      refine fun _ => ⟨ρ,e,hρ,fun x => ?_,fun x => ?_,hm,hn⟩
      · rw [he]
        exact (h x).2.1 0
      · rw [he]
        exact (h x).2.2.1 0)
    (by
      intro n k m W fs β u v c a _ _ _ _ Q p L pieces r d _ totalDeg R _ αG J G b
        _ _ M U V h C A l e _ _ _ _ _ _ _ B δ Rpre _ α J' G' b' _ _ cut _ _ _
      exact fun h => (Nat.succ_ne_zero n h).elim)
    (fun i _ => free i)
  obtain ⟨degs,αG,hα,part,lab,ho,hf,_,b,ht⟩ := h
  clear eq glued
  subst total
  obtain rfl := eq_of_heq hα
  obtain ⟨e,i,he,base,target,mark,nat⟩ := ht rfl
  refine ⟨e,i,?_,fun j => ?_,base,target,mark,nat⟩
  · exact eq_of_heq (Sigma.mk.inj ((he _).symm.trans ho)).2
  · have hne : σ j ∉ Set.range u := by rintro ⟨l,_⟩; exact Fin.elim0 l
    exact eq_of_heq (Sigma.mk.inj ((he _).symm.trans (hf j hne))).2

end HodgeAtoms
