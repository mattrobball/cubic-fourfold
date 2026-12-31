module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map_reindex
import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level_map_reindex.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechFibre_reindex_isEquivalence
    {A B C : Type (max w z)} [Category.{w} A] [Category.{w} B] [Category.{w} C]
    (f : A ⥤ C) (t : B ⥤ C) {I J : Type} (r : J → I) :
    let L : RelativeCechFibre f t I ⥤
        CategoricalPullback (RelativeCechFibre.toTarget f t J)
          (RelativeCechFibre.reindex (f := 𝟭 C) (t := t) r) :=
      { obj := fun x =>
          { fst := (RelativeCechFibre.reindex r).obj x
            snd := (RelativeCechFibre.toTarget f t I).obj x
            iso := Iso.refl _ }
        map := fun k =>
          { fst := (RelativeCechFibre.reindex r).map k
            snd := (RelativeCechFibre.toTarget f t I).map k
            w := by
              apply CategoricalPullback.hom_ext
              · change f.map k.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.map k.fst
                rw [Category.comp_id, Category.id_comp]
              · funext j
                change k.snd (r j) ≫ 𝟙 _ = 𝟙 _ ≫ k.snd (r j)
                rw [Category.comp_id, Category.id_comp] } }
    L.IsEquivalence := by
  intro L
  let R : CategoricalPullback (RelativeCechFibre.toTarget f t J)
      (RelativeCechFibre.reindex (f := 𝟭 C) (t := t) r) ⥤ RelativeCechFibre f t I :=
    { obj := fun p =>
        { fst := p.fst.fst
          snd := p.snd.snd
          iso :=
            { hom := fun i => p.iso.hom.fst ≫ p.snd.iso.hom i
              inv := fun i => p.snd.iso.inv i ≫ p.iso.inv.fst
              hom_inv_id := by
                funext i
                change (p.iso.hom.fst ≫ p.snd.iso.hom i) ≫
                    (p.snd.iso.inv i ≫ p.iso.inv.fst) = 𝟙 _
                have h1 : p.snd.iso.hom i ≫ p.snd.iso.inv i = 𝟙 _ :=
                  congrFun p.snd.iso.hom_inv_id i
                have h2 : p.iso.hom.fst ≫ p.iso.inv.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst p.iso.hom_inv_id
                rw [Category.assoc, ← Category.assoc (p.snd.iso.hom i), h1,
                  Category.id_comp]
                exact h2
              inv_hom_id := by
                funext i
                change (p.snd.iso.inv i ≫ p.iso.inv.fst) ≫
                    (p.iso.hom.fst ≫ p.snd.iso.hom i) = 𝟙 _
                have h1 : p.iso.inv.fst ≫ p.iso.hom.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst p.iso.inv_hom_id
                have h2 : p.snd.iso.inv i ≫ p.snd.iso.hom i = 𝟙 _ :=
                  congrFun p.snd.iso.inv_hom_id i
                rw [Category.assoc, ← Category.assoc p.iso.inv.fst, h1,
                  Category.id_comp]
                exact h2 } }
      map := fun {p₁ p₂} m =>
        { fst := m.fst.fst
          snd := m.snd.snd
          w := by
            funext i
            have hfst : f.map m.fst.fst ≫ p₂.iso.hom.fst =
                p₁.iso.hom.fst ≫ m.snd.fst :=
              congrArg CategoricalPullback.Hom.fst m.w
            have hsnd : m.snd.fst ≫ p₂.snd.iso.hom i =
                p₁.snd.iso.hom i ≫ t.map (m.snd.snd i) :=
              congrFun m.snd.w i
            change f.map m.fst.fst ≫ (p₂.iso.hom.fst ≫ p₂.snd.iso.hom i) =
              (p₁.iso.hom.fst ≫ p₁.snd.iso.hom i) ≫ t.map (m.snd.snd i)
            rw [← Category.assoc, hfst, Category.assoc, hsnd, ← Category.assoc] }
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> rfl }
  let unitIso : 𝟭 (RelativeCechFibre f t I) ≅ L ⋙ R :=
    NatIso.ofComponents
      (fun x =>
        { hom :=
            { fst := 𝟙 x.fst
              snd := fun i => 𝟙 (x.snd i)
              w := by
                funext i
                change f.map (𝟙 x.fst) ≫ (𝟙 (f.obj x.fst) ≫ x.iso.hom i) =
                  x.iso.hom i ≫ t.map (𝟙 (x.snd i))
                rw [f.map_id, t.map_id]
                rw [Category.id_comp, Category.id_comp]
                exact (Category.comp_id _).symm }
          inv :=
            { fst := 𝟙 x.fst
              snd := fun i => 𝟙 (x.snd i)
              w := by
                funext i
                change f.map (𝟙 x.fst) ≫ x.iso.hom i =
                  (𝟙 (f.obj x.fst) ≫ x.iso.hom i) ≫ t.map (𝟙 (x.snd i))
                rw [f.map_id, t.map_id, Category.id_comp]
                exact (Category.comp_id _).symm }
          hom_inv_id := by
            apply CategoricalPullback.hom_ext
            · exact Category.id_comp _
            · funext i; exact Category.id_comp _
          inv_hom_id := by
            apply CategoricalPullback.hom_ext
            · exact Category.id_comp _
            · funext i; exact Category.id_comp _ })
      (fun {x y} k => by
        apply CategoricalPullback.hom_ext
        · change k.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ k.fst
          rw [Category.comp_id, Category.id_comp]
        · funext i
          change k.snd i ≫ 𝟙 (y.snd i) = 𝟙 (x.snd i) ≫ k.snd i
          rw [Category.comp_id, Category.id_comp])
  let counitIso : R ⋙ L ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun p =>
        { hom :=
            { fst :=
                { fst := 𝟙 p.fst.fst
                  snd := p.iso.inv.snd
                  w := by
                    funext j
                    have h : p.iso.inv.fst ≫ p.fst.iso.hom j =
                        p.snd.iso.hom (r j) ≫ t.map (p.iso.inv.snd j) :=
                      congrFun p.iso.inv.w j
                    have hinv : p.iso.hom.fst ≫ p.iso.inv.fst = 𝟙 (f.obj p.fst.fst) :=
                      congrArg CategoricalPullback.Hom.fst p.iso.hom_inv_id
                    change f.map (𝟙 p.fst.fst) ≫ p.fst.iso.hom j =
                      (p.iso.hom.fst ≫ p.snd.iso.hom (r j)) ≫ t.map (p.iso.inv.snd j)
                    rw [f.map_id, ← hinv, Category.assoc, h, ← Category.assoc] }
              snd :=
                { fst := p.iso.hom.fst
                  snd := fun i => 𝟙 (p.snd.snd i)
                  w := by
                    funext i
                    change p.iso.hom.fst ≫ p.snd.iso.hom i =
                      (p.iso.hom.fst ≫ p.snd.iso.hom i) ≫ t.map (𝟙 (p.snd.snd i))
                    rw [t.map_id]
                    exact (Category.comp_id _).symm }
              w := by
                apply CategoricalPullback.hom_ext
                · change f.map (𝟙 p.fst.fst) ≫ p.iso.hom.fst =
                    𝟙 (f.obj p.fst.fst) ≫ p.iso.hom.fst
                  rw [f.map_id]
                · funext j
                  change p.iso.inv.snd j ≫ p.iso.hom.snd j = 𝟙 _ ≫ 𝟙 _
                  rw [Category.id_comp]
                  exact congrFun (congrArg CategoricalPullback.Hom.snd p.iso.inv_hom_id) j }
          inv :=
            { fst :=
                { fst := 𝟙 p.fst.fst
                  snd := p.iso.hom.snd
                  w := by
                    funext j
                    have h : p.iso.hom.fst ≫ p.snd.iso.hom (r j) =
                        p.fst.iso.hom j ≫ t.map (p.iso.hom.snd j) :=
                      congrFun p.iso.hom.w j
                    change f.map (𝟙 p.fst.fst) ≫ (p.iso.hom.fst ≫ p.snd.iso.hom (r j)) =
                      p.fst.iso.hom j ≫ t.map (p.iso.hom.snd j)
                    rw [f.map_id, Category.id_comp]
                    exact h }
              snd :=
                { fst := p.iso.inv.fst
                  snd := fun i => 𝟙 (p.snd.snd i)
                  w := by
                    funext i
                    have hinv : p.iso.inv.fst ≫ p.iso.hom.fst = 𝟙 p.snd.fst :=
                      congrArg CategoricalPullback.Hom.fst p.iso.inv_hom_id
                    change p.iso.inv.fst ≫ (p.iso.hom.fst ≫ p.snd.iso.hom i) =
                      p.snd.iso.hom i ≫ t.map (𝟙 (p.snd.snd i))
                    rw [← Category.assoc, hinv, t.map_id]
                    erw [Category.id_comp]
                    exact (Category.comp_id _).symm }
              w := by
                apply CategoricalPullback.hom_ext
                · change f.map (𝟙 p.fst.fst) ≫ 𝟙 (f.obj p.fst.fst) =
                    p.iso.hom.fst ≫ p.iso.inv.fst
                  rw [f.map_id, Category.id_comp]
                  exact (congrArg CategoricalPullback.Hom.fst p.iso.hom_inv_id).symm
                · funext j
                  change p.iso.hom.snd j ≫ 𝟙 _ = p.iso.hom.snd j ≫ 𝟙 _
                  rfl }
          hom_inv_id := by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · exact Category.id_comp _
              · funext j
                exact congrFun (congrArg CategoricalPullback.Hom.snd p.iso.inv_hom_id) j
            · apply CategoricalPullback.hom_ext
              · change p.iso.hom.fst ≫ p.iso.inv.fst = 𝟙 _
                exact congrArg CategoricalPullback.Hom.fst p.iso.hom_inv_id
              · funext i; exact Category.id_comp _
          inv_hom_id := by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · exact Category.id_comp _
              · funext j
                exact congrFun (congrArg CategoricalPullback.Hom.snd p.iso.hom_inv_id) j
            · apply CategoricalPullback.hom_ext
              · change p.iso.inv.fst ≫ p.iso.hom.fst = 𝟙 _
                exact congrArg CategoricalPullback.Hom.fst p.iso.inv_hom_id
              · funext i; exact Category.id_comp _ })
      (fun {p₁ p₂} m => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · change m.fst.fst ≫ 𝟙 p₂.fst.fst = 𝟙 p₁.fst.fst ≫ m.fst.fst
            rw [Category.comp_id, Category.id_comp]
          · funext j
            have h : m.fst.snd j ≫ p₂.iso.hom.snd j =
                p₁.iso.hom.snd j ≫ m.snd.snd (r j) :=
              congrFun (congrArg CategoricalPullback.Hom.snd m.w) j
            have hinv2 : p₂.iso.hom.snd j ≫ p₂.iso.inv.snd j = 𝟙 _ :=
              congrFun (congrArg CategoricalPullback.Hom.snd p₂.iso.hom_inv_id) j
            have hinv1 : p₁.iso.inv.snd j ≫ p₁.iso.hom.snd j = 𝟙 _ :=
              congrFun (congrArg CategoricalPullback.Hom.snd p₁.iso.inv_hom_id) j
            change m.snd.snd (r j) ≫ p₂.iso.inv.snd j =
              p₁.iso.inv.snd j ≫ m.fst.snd j
            calc m.snd.snd (r j) ≫ p₂.iso.inv.snd j
                = 𝟙 _ ≫ m.snd.snd (r j) ≫ p₂.iso.inv.snd j := (Category.id_comp _).symm
              _ = (p₁.iso.inv.snd j ≫ p₁.iso.hom.snd j) ≫ m.snd.snd (r j) ≫
                    p₂.iso.inv.snd j := by rw [hinv1]; rfl
              _ = p₁.iso.inv.snd j ≫ (p₁.iso.hom.snd j ≫ m.snd.snd (r j)) ≫
                    p₂.iso.inv.snd j := by simp only [Category.assoc]
              _ = p₁.iso.inv.snd j ≫ (m.fst.snd j ≫ p₂.iso.hom.snd j) ≫
                    p₂.iso.inv.snd j := by rw [← h]
              _ = p₁.iso.inv.snd j ≫ m.fst.snd j ≫
                    (p₂.iso.hom.snd j ≫ p₂.iso.inv.snd j) := by simp only [Category.assoc]
              _ = p₁.iso.inv.snd j ≫ m.fst.snd j ≫ 𝟙 _ := by rw [hinv2]; rfl
              _ = p₁.iso.inv.snd j ≫ m.fst.snd j := by rw [Category.comp_id]
        · apply CategoricalPullback.hom_ext
          · change f.map m.fst.fst ≫ p₂.iso.hom.fst = p₁.iso.hom.fst ≫ m.snd.fst
            exact congrArg CategoricalPullback.Hom.fst m.w
          · funext i
            change m.snd.snd i ≫ 𝟙 _ = 𝟙 _ ≫ m.snd.snd i
            rw [Category.comp_id, Category.id_comp])
  exact (CategoryTheory.Equivalence.mk L R unitIso counitIso).isEquivalence_functor

set_option backward.isDefEq.respectTransparency false in
/-- The categorical pullback square comparing reindexing and target projection on
relative Čech levels is an equivalence at every fibre `T`. -/
@[blueprint "relative_cech_reindex_cartesian"]
theorem relativeCechLevel_reindex_isCartesian
    {C : Type u} [Category.{v} C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    {I J : Type} (r : J → I) (f : F ⟶ G) (t : H ⟶ G)
    (T : LocallyDiscrete Cᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{max w z, w}
        (relativeCechLevelMap J f t)
        (relativeCechReindex r (𝟙 G) t)
        (relativeCechReindex r f t)
        (relativeCechLevelMap I f t)
        (relativeCechLevelMapReindex r f t)).app T).toFunctor.IsEquivalence := by
  have heq : ((relativeCechLevelMapReindex r f t).hom.as.app T) = 𝟙 _ :=
    relativeCechLevelMapReindex_hom_app r f t T
  have h := relativeCechFibre_reindex_isEquivalence.{w, z}
    (f.app T).toFunctor (t.app T).toFunctor r
  refine @Functor.isEquivalence_of_iso _ _ _ _ _ _ ?_ h
  refine NatIso.ofComponents (fun x =>
    { hom := { fst := 𝟙 _, snd := 𝟙 _, w := by
                 rw [(RelativeCechFibre.toTarget (f.app T).toFunctor (t.app T).toFunctor J).map_id,
                   (RelativeCechFibre.reindex r).map_id, Category.id_comp, Category.comp_id]
                 change ((relativeCechLevelMapReindex r f t).hom.as.app T).toNatTrans.app x = 𝟙 _
                 rw [heq]; rfl }
      inv := { fst := 𝟙 _, snd := 𝟙 _, w := by
                 rw [(RelativeCechFibre.toTarget (f.app T).toFunctor (t.app T).toFunctor J).map_id,
                   (RelativeCechFibre.reindex r).map_id, Category.id_comp, Category.comp_id]
                 change 𝟙 _ = ((relativeCechLevelMapReindex r f t).hom.as.app T).toNatTrans.app x
                 rw [heq]; rfl }
      hom_inv_id := by apply CategoricalPullback.hom_ext <;> exact Category.id_comp _
      inv_hom_id := by apply CategoricalPullback.hom_ext <;> exact Category.id_comp _ })
    (fun k => by
      apply CategoricalPullback.hom_ext
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)

end HodgeAtoms.Stack
