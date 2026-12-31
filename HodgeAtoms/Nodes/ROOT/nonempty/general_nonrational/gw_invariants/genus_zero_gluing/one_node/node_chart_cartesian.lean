module
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api

public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

theorem nodeChartCartesian {X U T : Scheme.{0}} {A D : StackInGroupoids.{0}}
    {π : A.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {d : (schemeStack U).toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {v : (schemeStack X).toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {p : X ⟶ U} {u : U ⟶ T} {F : Scheme.{0}ᵒᵖ ⥤ Type 0}
    {f : yoneda.obj X ⟶ F} {r : F ⟶ yoneda.obj T}
    (h : IsPullback f (yoneda.map p) r (yoneda.map u))
    (c : v ≫ π ≅ schemeStackMap p ≫ d)
    (E : ∀ (S : Scheme.{0}) (w : A.toSchPseudofunctor.obj ⟨op S⟩) (b : S ⟶ U),
      (fib[π,⟨op S⟩].obj w ⟶ fib[d,⟨op S⟩].obj ⟨⟨b⟩⟩) → (yoneda.obj S ⟶ F))
    (he : ∀ S w b θ, E S w b θ ≫ r = yoneda.map b ≫ yoneda.map u)
    (hv : ∀ (S : Scheme.{0}) (k : S ⟶ X),
      E S (fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩) (k ≫ p) (cellAt c.hom ⟨op S⟩ ⟨⟨k⟩⟩) = yoneda.map k ≫ f)
    (hl : ∀ (S : Scheme.{0}) (k : S ⟶ X) (w : A.toSchPseudofunctor.obj ⟨op S⟩)
        (θ : fib[π,⟨op S⟩].obj w ⟶ fib[d,⟨op S⟩].obj ⟨⟨k ≫ p⟩⟩),
      E S w (k ≫ p) θ = yoneda.map k ≫ f →
      ∃! l : fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩ ⟶ w,
        fib[π,⟨op S⟩].map l ≫ θ = cellAt c.hom ⟨op S⟩ ⟨⟨k⟩⟩)
    (hn : ∀ (S : Scheme.{0}) (k : S ⟶ X) (w : A.toSchPseudofunctor.obj ⟨op S⟩)
        (θ : fib[π,⟨op S⟩].obj w ⟶ fib[d,⟨op S⟩].obj ⟨⟨k ≫ p⟩⟩)
        (l : fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩ ⟶ w),
        fib[π,⟨op S⟩].map l ≫ θ = cellAt c.hom ⟨op S⟩ ⟨⟨k⟩⟩ →
        E S w (k ≫ p) θ = yoneda.map k ≫ f) :
    IsTwoCartesianWithCell (F := A) (X := D) (F' := schemeStack X)
      (X' := schemeStack U) π d v (schemeStackMap p) c := by
  have disc (Z : Scheme.{0}) (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      CategoryTheory.IsDiscrete ((schemeStack Z).toSchPseudofunctor.obj V) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  refine isTwoCartesianWithCell_iff_points.mpr ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
  · rintro ⟨⟨S⟩⟩ ⟨⟨k⟩⟩ ⟨⟨j⟩⟩ a b hab
    have hkj : k ≫ p = j ≫ p := b.eq
    let obj (b : S ⟶ U) : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨b⟩⟩
    have lift {t : S ⟶ U} (bt : k ≫ p = t)
        (w : A.toSchPseudofunctor.obj ⟨op S⟩) (θ : fib[π,⟨op S⟩].obj w ⟶ fib[d,⟨op S⟩].obj ⟨⟨t⟩⟩)
        (l : fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩ ⟶ w)
        (e : obj (k ≫ p) ⟶ obj t)
        (H : fib[π,⟨op S⟩].map l ≫ θ = cellAt c.hom ⟨op S⟩ ⟨⟨k⟩⟩ ≫ fib[d,⟨op S⟩].map e) :
        E S w t θ = yoneda.map k ≫ f := by
      subst t
      erw [Subsingleton.elim e (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id] at H
      exact hn S k w θ l H
    have eq : k = j := by
      apply yoneda.map_injective
      apply h.hom_ext
      · exact (lift hkj _ _ a b hab).symm.trans (hv S j)
      · rw [← yoneda.map_comp, ← yoneda.map_comp, hkj]
    subst j
    erw [Subsingleton.elim b (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id] at hab
    refine ⟨𝟙 _, ?_, Subsingleton.elim _ _⟩
    erw [CategoryTheory.Functor.map_id]
    exact (hl S k _ _ (hv S k)).unique (by erw [CategoryTheory.Functor.map_id, Category.id_comp]) hab
  · rintro ⟨⟨S⟩⟩ w ⟨⟨b⟩⟩ θ
    obtain ⟨k,hk⟩ := yoneda.map_surjective (h.lift _ _ (he S w b θ))
    have kp : k ≫ p = b := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hk, IsPullback.lift_snd]
    subst b
    obtain ⟨l,hl',_⟩ := hl S k w θ (by rw [hk, IsPullback.lift_fst])
    refine ⟨⟨⟨k⟩⟩, l, 𝟙 _, ?_⟩
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hl'

end HodgeAtoms.Stack
