module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public import Mathlib.CategoryTheory.Sites.Continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v₁ v₂ u₁ u₂

/-- Let a geometric morphism have points of its inverse image at a functorial family of
representables indexed by a generating subsite, at which evaluating direct-image
sections is bijective. If the subsite comparisons and the indexing functor induce
equivalences on sheaves, then the direct image functor is an equivalence. -/
theorem geometricMorphism_directImage_isEquivalence_of_points
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K)
    {C₀ : Type u₁} [Category.{v₁} C₀] {D₀ : Type u₂} [Category.{v₂} D₀]
    {J₀ : GrothendieckTopology C₀} {K₀ : GrothendieckTopology D₀}
    (F : C₀ ⥤ C) [F.IsContinuous J₀ J] (F' : D₀ ⥤ D) [F'.IsContinuous K₀ K]
    (b : C₀ ⥤ D₀) [b.IsContinuous J₀ K₀]
    [(F.sheafPushforwardContinuous (Type w) J₀ J).IsEquivalence]
    [(F'.sheafPushforwardContinuous (Type w) K₀ K).IsEquivalence]
    [(b.sheafPushforwardContinuous (Type w) J₀ K₀).IsEquivalence]
    (p : ∀ E : C₀, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (F.obj E)))).obj.obj
      (op (F'.obj (b.obj E))))
    (hp : ∀ {E₁ E₂ : C₀} (k : E₁ ⟶ E₂),
      (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (F.obj E₂)))).obj.map
          (F'.map (b.map k)).op (p E₂) =
        (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map (F.map k)))).hom.app
          (op (F'.obj (b.obj E₁))) (p E₁))
    (hbij : ∀ (E : C₀) (G : Sheaf K (Type w)),
      Function.Bijective (fun y : (g.R.obj G).obj.obj (op (F.obj E)) =>
        evaluateDirectImageSection g (p E) y)) :
    g.R.IsEquivalence := by
  -- evaluation is natural in the object of the site of the source topos
  have hV : ∀ (G : Sheaf K (Type w)) {V V' : C} (k : V' ⟶ V) {U : D}
      (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U))
      (y : (g.R.obj G).obj.obj (op V)),
      evaluateDirectImageSection g q ((g.R.obj G).obj.map k.op y) =
        evaluateDirectImageSection g
          ((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k))).hom.app (op U) q) y := by
    intro G V V' k U q y
    obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g G V
    let φ := (sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V)
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) (𝟙 _)
    let η := φ.app (op V) (𝟙 V)
    have hy : y = ((g.adj.homEquiv _ _) (e y)).hom.app (op V) η := by
      refine evaluateDirectImageSection_ext g fun U' r => ?_
      have hm : ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) _).symm
          (yonedaEquiv.symm η) = 𝟙 _ :=
        (Equiv.symm_apply_eq _).mpr (yonedaEquiv.symm_apply_apply φ)
      rw [evaluateDirectImageSection_transpose, hm, CategoryTheory.Functor.map_id,
        Category.id_comp, he]
    let η' := ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj.map k.op η
    have hm' : ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V') _).symm
        (yonedaEquiv.symm η') = (presheafToSheaf J (Type w)).map (yoneda.map k) := by
      refine (Equiv.symm_apply_eq _).mpr ((Equiv.symm_apply_eq _).mpr ?_)
      refine (yonedaEquiv_naturality φ k).trans (congrArg yonedaEquiv ?_)
      rw [← Adjunction.homEquiv_naturality_left, Category.comp_id]
    have hr : (g.R.obj G).obj.map k.op y =
        ((g.adj.homEquiv _ _) (e y)).hom.app (op V') η' :=
      (congrArg ((g.R.obj G).obj.map k.op) hy).trans
        (NatTrans.naturality_apply ((g.adj.homEquiv _ _) (e y)).hom k.op η).symm
    rw [hr, evaluateDirectImageSection_transpose, hm', ← he]
    rfl
  -- and in the object of the site of the target topos
  have hU : ∀ (G : Sheaf K (Type w)) {V : C} {U U' : D} (l : U' ⟶ U)
      (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (y : (g.R.obj G).obj.obj (op V)),
      evaluateDirectImageSection g
          ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map l.op q) y =
        G.obj.map l.op (evaluateDirectImageSection g q y) := by
    intro G V U U' l q y
    obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g G V
    rw [← he, ← he]
    exact NatTrans.naturality_apply (e y).hom l.op q
  let ev : ∀ (G : Sheaf K (Type w)) (E : C₀),
      (g.R.obj G).obj.obj (op (F.obj E)) ≃ G.obj.obj (op (F'.obj (b.obj E))) := fun G E =>
    Equiv.ofBijective _ (hbij E G)
  have hnat : ∀ (G : Sheaf K (Type w)) {E₁ E₂ : C₀} (k : E₁ ⟶ E₂)
      (y : (g.R.obj G).obj.obj (op (F.obj E₂))),
      evaluateDirectImageSection g (p E₁) ((g.R.obj G).obj.map (F.map k).op y) =
        G.obj.map (F'.map (b.map k)).op (evaluateDirectImageSection g (p E₂) y) := by
    intro G E₁ E₂ k y
    refine (hV G (F.map k) (p E₁) y).trans ?_
    rw [← hp k]
    exact hU G _ (p E₂) y
  have iso : g.R ⋙ F.sheafPushforwardContinuous (Type w) J₀ J ≅
      F'.sheafPushforwardContinuous (Type w) K₀ K ⋙
        b.sheafPushforwardContinuous (Type w) J₀ K₀ :=
    NatIso.ofComponents (fun G => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun E => (ev G E.unop).toIso) (fun k => by
        ext y
        exact hnat G k.unop y))) (fun {G G'} h => by
      ext E y
      exact evaluateDirectImageSection_map g h (p E.unop) y)
  have : (g.R ⋙ F.sheafPushforwardContinuous (Type w) J₀ J).IsEquivalence :=
    Functor.isEquivalence_of_iso iso.symm
  exact Functor.isEquivalence_of_comp_right g.R
    (F.sheafPushforwardContinuous (Type w) J₀ J)

end HodgeAtoms.Stack
