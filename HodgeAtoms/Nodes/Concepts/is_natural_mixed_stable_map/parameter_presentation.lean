module

public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.parameter_lifts
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.product_spans

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u v w
set_option backward.isDefEq.respectTransparency false

/-- Transfer spans along a presentation of the first factor of a stack product. -/
theorem stack_product_spans {S : Scheme.{u}} {M : StackOver S} {P : StackInGroupoids.{u}}
    (U : Over S) (p : StackInGroupoids.Hom P M.X) (b : StackInGroupoids.Hom P (schemeStack U.left))
    (e : (p ≫ M.toBase : P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      b ≫ schemeStackMap U.hom)
    (sq : IsTwoCartesianWithCell M.toBase (schemeStackMap U.hom) p b e)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v,w}}
    (J : M.X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck) [J.IsEquivalence]
    (α : J ⋙ forget F ⋙ Over.forget S ≅ forget M.X.toSchPseudofunctor)
    (hα : ∀ x, α.hom.app x ≫ M.str x.fiber = (J.obj x).base.hom)
    (A : F.CoGrothendieck) (D : F.CoGrothendieck → F.CoGrothendieck)
    (p₀ : ∀ x, D x ⟶ x) (r : ∀ x, D x ⟶ A)
    (lift : ∀ {x y} (f : x ⟶ y), ∃ m : D x ⟶ D y, m ≫ p₀ y = p₀ x ≫ f ∧ m ≫ r y = r x) :
    let C := P.toSchPseudofunctor.CoGrothendieck
    let R := map p ⋙ J
    ∃ (a : C) (d : C → C) (q : ∀ x, d x ⟶ x) (t : ∀ x, d x ⟶ a),
      (∀ x, Nonempty (Arrow.mk (p₀ (R.obj x)).base.left ≅ Arrow.mk (q x).base)) ∧
      ∀ {x y} (f : x ⟶ y), ∃ m : d x ⟶ d y, m ≫ q y = q x ≫ f ∧ m ≫ t y = t x := by
  intro C R
  let L := map p
  let s (x : C) : x.base ⟶ U.left := ((map b).obj x).fiber.down.as
  obtain ⟨faith, hs, nat, full, ess⟩ := total_parameter_lifts U p b e sq
  have : L.Faithful := faith
  let v (x : C) : (R.obj x).base ⟶ U :=
    Over.homMk (α.hom.app (L.obj x) ≫ s x)
      ((Category.assoc _ _ _).trans ((congrArg (α.hom.app (L.obj x) ≫ ·) (hs x)).trans (hα _)))
  have hn {x y : M.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
      (J.map f).base.left ≫ α.hom.app y = α.hom.app x ≫ f.base := α.hom.naturality f
  have eq {x y : C} (f : L.obj x ⟶ L.obj y) :
      (J.map f).base ≫ v y = v x ↔ f.base ≫ s y = s x := by
    have h : ((J.map f).base ≫ v y).left = α.hom.app (L.obj x) ≫ f.base ≫ s y :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s y) (hn f)).trans (Category.assoc _ _ _))
    constructor
    · intro he
      apply (cancel_epi (α.hom.app (L.obj x))).mp
      exact h.symm.trans (congrArg (fun z => z.left) he)
    · intro he
      exact Over.OverMorphism.ext (h.trans (congrArg (α.hom.app (L.obj x) ≫ ·) he))
  have hv {x y : C} (f : x ⟶ y) : (R.map f).base ≫ v y = v x :=
    (eq (L.map f)).mpr (nat f)
  have hf {x y : C} (f : R.obj x ⟶ R.obj y) (h : f.base ≫ v y = v x) :
      ∃ g : x ⟶ y, R.map g = f := by
    let k : L.obj x ⟶ L.obj y := J.preimage f
    have hk : J.map k = f := J.map_preimage _
    obtain ⟨g, hg⟩ := full k ((eq k).mp (by rw [hk]; exact h))
    exact ⟨g, (congrArg J.map hg).trans hk⟩
  have he (a : F.CoGrothendieck) (u : a.base ⟶ U) :
      ∃ (x : C) (i : R.obj x ≅ a), i.hom.base ≫ u = v x := by
    let y := J.objPreimage a
    let i : J.obj y ≅ a := J.objObjPreimageIso a
    let w := i.hom.base ≫ u
    let t := α.inv.app y ≫ w.left
    have ht : t ≫ U.hom = M.str y.fiber := by
      dsimp only [t]
      rw [Category.assoc, Over.w w, ← hα y, ← Category.assoc, α.inv_hom_id_app,
        Category.id_comp]
    obtain ⟨x, j, hj⟩ := ess y t ht
    have hj' : j.hom.base ≫ t = s x := hj
    refine ⟨x, J.mapIso j ≪≫ i, Over.OverMorphism.ext ?_⟩
    change ((J.map j.hom).base.left ≫ i.hom.base.left) ≫ u.left = α.hom.app (L.obj x) ≫ s x
    rw [Category.assoc]
    change (J.map j.hom).base.left ≫ w.left = _
    rw [← hj', ← Category.assoc, ← hn j.hom, Category.assoc]
    dsimp only [t]
    rw [← Category.assoc (α.hom.app y), α.hom_inv_id_app, Category.id_comp]
  obtain ⟨a, d, q, t, hp, hl⟩ :=
    total_spans_with_parameter R U v hv hf he A D p₀ r lift
  refine ⟨a, d, q, t, ?_, hl⟩
  intro x
  obtain ⟨i, hi⟩ := hp x
  let B := forget F ⋙ Over.forget S
  refine ⟨Arrow.isoMk ((B.mapIso i).symm ≪≫ α.app (L.obj (d x))) (α.app (L.obj x)) ?_⟩
  change (B.map i.inv ≫ α.hom.app (L.obj (d x))) ≫ (L.map (q x)).base =
    B.map (p₀ (R.obj x)) ≫ α.hom.app (L.obj x)
  rw [Category.assoc, ← hn (L.map (q x))]
  change B.map i.inv ≫ B.map (R.map (q x)) ≫ _ = _
  rw [hi, ← Category.assoc, ← B.map_comp, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
