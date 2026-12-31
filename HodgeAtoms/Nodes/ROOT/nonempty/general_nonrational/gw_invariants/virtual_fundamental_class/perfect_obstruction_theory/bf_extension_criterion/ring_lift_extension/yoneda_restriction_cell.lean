module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The 2-cell of a morphism between objects of a pseudofunctor

Let `F` be a pseudofunctor from `Cᵒᵖ` to categories. An object `x` of `F(X)` classifies a strong
transformation from the presheaf represented by `X` to `F`. An isomorphism from `x` to the
restriction of an object `v` of `F(V)` along `k : X ⟶ V` gives an isomorphism from the
transformation of `x` to the composite of `k` with the transformation of `v`. We give its value on
every morphism `f : Y ⟶ X` and its compatibility with composition.
-/

public section

universe w' v u

namespace HodgeAtoms

open CategoryTheory Opposite Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.StrongTrans CategoryTheory.Pseudofunctor.ofPresheaf
open scoped CategoryTheory.Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type u} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, max v w'})

/-- The restriction along `f : Y ⟶ X` of an isomorphism `x ≅ F(k)(v)`, written as an isomorphism
`F(f)(x) ≅ F(g)(v)` for the composite `g` of `f` and `k`. -/
@[blueprint "restricted_chart_iso"]
def restrictedChartIso {X V Y : C} {k : X ⟶ V} {x : F.obj (.mk (op X))} {v : F.obj (.mk (op V))}
    (κ : x ≅ (F.map k.op.toLoc).toFunctor.obj v) (f : Y ⟶ X) (g : Y ⟶ V) (h : f ≫ k = g) :
    (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj v :=
  (F.map f.op.toLoc).toFunctor.mapIso κ ≪≫
    ((Cat.Hom.toNatIso (F.mapComp' k.op.toLoc f.op.toLoc g.op.toLoc
      (by rw [← h]; rfl))).app v).symm

theorem restrictedChartIso_hom {X V Y : C} {k : X ⟶ V} {x : F.obj (.mk (op X))}
    {v : F.obj (.mk (op V))} (κ : x ≅ (F.map k.op.toLoc).toFunctor.obj v) (f : Y ⟶ X) (g : Y ⟶ V)
    (h : f ≫ k = g) :
    (restrictedChartIso F κ f g h).hom = (F.map f.op.toLoc).toFunctor.map κ.hom ≫
      (F.mapComp' k.op.toLoc f.op.toLoc g.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app v := by
  rfl

theorem restrictedChartIso_inv {X V Y : C} {k : X ⟶ V} {x : F.obj (.mk (op X))}
    {v : F.obj (.mk (op V))} (κ : x ≅ (F.map k.op.toLoc).toFunctor.obj v) (f : Y ⟶ X) (g : Y ⟶ V)
    (h : f ≫ k = g) :
    (restrictedChartIso F κ f g h).inv =
      (F.mapComp' k.op.toLoc f.op.toLoc g.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app v ≫
        (F.map f.op.toLoc).toFunctor.map κ.inv := by
  rfl

/-- Restricting the composite of two such isomorphisms. -/
theorem restrictedChartIso_comp {X V U Y : C} {k : X ⟶ V} {l : V ⟶ U} {m : X ⟶ U}
    (hm : k ≫ l = m) {x : F.obj (.mk (op X))}
    {v : F.obj (.mk (op V))} {w : F.obj (.mk (op U))}
    (κ : x ≅ (F.map k.op.toLoc).toFunctor.obj v) (μ : v ≅ (F.map l.op.toLoc).toFunctor.obj w)
    (f : Y ⟶ X) (g : Y ⟶ V) (g' : Y ⟶ U) (h : f ≫ k = g) (h' : g ≫ l = g') (h'' : f ≫ m = g') :
    restrictedChartIso F (κ ≪≫ restrictedChartIso F μ k m hm) f g' h'' =
      restrictedChartIso F κ f g h ≪≫ restrictedChartIso F μ g g' h' := by
  apply Iso.ext_inv
  have h1 := F.mapComp'_hom_app_comp_map_mapComp'_hom_app l.op.toLoc k.op.toLoc f.op.toLoc
    m.op.toLoc g.op.toLoc g'.op.toLoc (by rw [← hm]; rfl) (by rw [← h]; rfl) (by rw [← h'']; rfl)
    (by rw [← h']; rfl) w
  have h2 := mapComp'_hom_naturality F k.op.toLoc f.op.toLoc g.op.toLoc (by rw [← h]; rfl) μ.inv
  rw [Iso.trans_inv, restrictedChartIso_inv, restrictedChartIso_inv, restrictedChartIso_inv,
    Iso.trans_inv, restrictedChartIso_inv, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h1]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h2.symm).trans (Category.assoc _ _ _)))

/-- The compatibility of the restricted isomorphisms with a further restriction along `u`. -/
private theorem restrictedChartIso_naturality {X V Y Z : C} {k : X ⟶ V} {x : F.obj (.mk (op X))}
    {v : F.obj (.mk (op V))} (κ : x ≅ (F.map k.op.toLoc).toFunctor.obj v) (f : Y ⟶ X) (g : Y ⟶ V)
    (h : f ≫ k = g) (u : Z ⟶ Y) (f' : Z ⟶ X) (hf' : u ≫ f = f') (g' g'' : Z ⟶ V)
    (h' : f' ≫ k = g') (h'' : u ≫ g = g'')
    (e : (F.map g'.op.toLoc).toFunctor.obj v = (F.map g''.op.toLoc).toFunctor.obj v) :
    (restrictedChartIso F κ f' g' h').hom ≫ eqToHom e ≫
        (F.mapComp' g.op.toLoc u.op.toLoc g''.op.toLoc (by rw [← h'']; rfl)).hom.toNatTrans.app v =
      (F.mapComp' f.op.toLoc u.op.toLoc f'.op.toLoc (by rw [← hf']; rfl)).hom.toNatTrans.app x ≫
        (F.map u.op.toLoc).toFunctor.map (restrictedChartIso F κ f g h).hom := by
  obtain rfl : g' = g'' := by rw [← h', ← h'', ← hf', ← h, Category.assoc]
  have h1 := F.mapComp'_hom_app_comp_map_mapComp'_inv_app k.op.toLoc f.op.toLoc u.op.toLoc
    g.op.toLoc f'.op.toLoc g'.op.toLoc (by rw [← h]; rfl) (by rw [← hf']; rfl) (by rw [← h'']; rfl)
    (by rw [← h']; rfl) v
  have h2 := mapComp'_hom_naturality F f.op.toLoc u.op.toLoc f'.op.toLoc (by rw [← hf']; rfl) κ.hom
  rw [eqToHom_refl, Category.id_comp, restrictedChartIso_hom, restrictedChartIso_hom,
    Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) h1.symm).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans (Category.assoc _ _ _)

/-- The value of the naturality 2-cell of a composite of strong transformations. -/
private theorem vcomp_naturality_app {F₁ F₂ F₃ : Pseudofunctor (LocallyDiscrete Cᵒᵖ)
      Cat.{v, max v w'}} (η : F₁.StrongTrans F₂) (θ : F₂.StrongTrans F₃)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : F₁.obj a) :
    ((Pseudofunctor.StrongTrans.vcomp η θ).naturality f).hom.toNatTrans.app x =
      (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
        (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) := by
  simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax_naturality,
    Oplax.StrongTrans.vcomp_naturality_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.associator_inv_app, Cat.associator_hom_app, Cat.associator_inv_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, Category.id_comp, Category.comp_id,
    eqToHom_refl, Category.id_comp]
  rfl

/-- Public wrapper: the value of the naturality 2-cell of a composite of strong transformations. -/
theorem vcomp_naturality_app_public {F₁ F₂ F₃ : Pseudofunctor (LocallyDiscrete Cᵒᵖ)
      Cat.{v, max v w'}} (η : F₁.StrongTrans F₂) (θ : F₂.StrongTrans F₃)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : F₁.obj a) :
    ((Pseudofunctor.StrongTrans.vcomp η θ).naturality f).hom.toNatTrans.app x =
      (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
        (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) :=
  vcomp_naturality_app η θ f x

/-- An isomorphism `κ` from `x` to the restriction of `v` along `k : X ⟶ V` gives an isomorphism
from the strong transformation classified by `x` to the composite of `k` with the one classified by
`v`, whose value at `f : Y ⟶ X` is the restriction of `κ` along `f`. -/
@[blueprint "yoneda_restriction_cell_exists"]
theorem exists_yonedaPullbackObj_iso {X V : C} {k : X ⟶ V} {x : F.obj (.mk (op X))}
    {v : F.obj (.mk (op V))} (κ : x ≅ (F.map k.op.toLoc).toFunctor.obj v) :
    ∃ θ : yonedaPullbackObj F X x ≅
        (show ofPresheaf.{w'} (yoneda.obj X) ⟶ F from
          (ofPresheafMap.{w'} (yoneda.map k)).vcomp (yonedaPullbackObj F V v)),
      ∀ (Y : LocallyDiscrete Cᵒᵖ) (f : Y.as.unop ⟶ X),
        (θ.hom.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) =
            (restrictedChartIso F κ f (f ≫ k) rfl).hom ∧
          (θ.inv.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) =
            (restrictedChartIso F κ f (f ≫ k) rfl).inv := by
  let pt : ∀ {Y : LocallyDiscrete Cᵒᵖ}, (ofPresheaf.{w'} (yoneda.obj X)).obj Y →
      (Y.as.unop ⟶ X) := fun a => (show ULift.{w', v} (Discrete (_ ⟶ X)) from a).down.as
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun Y => Cat.Hom.isoMk
    (IsDiscrete.natIso fun a : (ofPresheaf.{w'} (yoneda.obj X)).obj Y =>
      (show ((yonedaPullbackObj F X x).app Y).toFunctor.obj a ≅
          (((ofPresheafMap.{w'} (yoneda.map k)).vcomp
            (yonedaPullbackObj F V v)).app Y).toFunctor.obj a from
        restrictedChartIso F κ (pt a) (pt a ≫ k) rfl))) ?_,
    fun Y f => ⟨rfl, rfl⟩⟩
  intro Y Z u
  ext a
  have h1 := vcomp_naturality_app (ofPresheafMap.{w'} (yoneda.map k)) (yonedaPullbackObj F V v) u a
  have h2 := restrictedChartIso_naturality F κ (pt a) (pt a ≫ k) rfl u.as.unop
    (pt (((ofPresheaf.{w'} (yoneda.obj X)).map u).toFunctor.obj a)) rfl
    (pt (((ofPresheaf.{w'} (yoneda.obj X)).map u).toFunctor.obj a) ≫ k)
    (u.as.unop ≫ pt a ≫ k) rfl rfl (by rw [← Category.assoc]; rfl)
  change (restrictedChartIso F κ
      (pt (((ofPresheaf.{w'} (yoneda.obj X)).map u).toFunctor.obj a)) _ rfl).hom ≫
      (((ofPresheafMap.{w'} (yoneda.map k)).vcomp
        (yonedaPullbackObj F V v)).naturality u).hom.toNatTrans.app a =
    ((yonedaPullbackObj F X x).naturality u).hom.toNatTrans.app a ≫
      (F.map u).toFunctor.map (restrictedChartIso F κ (pt a) _ rfl).hom
  rw [h1]
  refine Eq.trans ?_ h2
  refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) ?_ rfl)
  exact yonedaPullbackApp_toFunctor_map F V v Z _

/-- Every isomorphism from the strong transformation classified by `x` to the composite of `k` with the one
classified by `v` is given by an isomorphism from `x` to the restriction of `v` along `k`. -/
theorem exists_iso_of_yonedaPullbackObj_iso {X V : C} {k : X ⟶ V} {x : F.obj (.mk (op X))}
    {v : F.obj (.mk (op V))} (θ : yonedaPullbackObj F X x ≅
        (show ofPresheaf.{w'} (yoneda.obj X) ⟶ F from
          (ofPresheafMap.{w'} (yoneda.map k)).vcomp (yonedaPullbackObj F V v))) :
    ∃ κ : x ≅ (F.map k.op.toLoc).toFunctor.obj v,
      ∀ (Y : LocallyDiscrete Cᵒᵖ) (f : Y.as.unop ⟶ X),
        (θ.hom.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) =
            (restrictedChartIso F κ f (f ≫ k) rfl).hom ∧
          (θ.inv.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) =
            (restrictedChartIso F κ f (f ≫ k) rfl).inv := by
  obtain ⟨θ₀, h₀⟩ := exists_yonedaPullbackObj_iso F (k := k) (v := v)
    (Iso.refl ((F.map k.op.toLoc).toFunctor.obj v))
  let κ := (yonedaEquiv.{w'} F X).inverse.preimageIso (θ ≪≫ θ₀.symm)
  have hκ : yonedaPullbackMap.{w'} F X κ.hom = θ.hom ≫ θ₀.inv :=
    (yonedaEquiv.{w'} F X).inverse.map_preimage _
  have hθ : θ.hom = yonedaPullbackMap.{w'} F X κ.hom ≫ θ₀.hom := ((Iso.eq_comp_inv _).mp hκ).symm
  have hval : ∀ (Y : LocallyDiscrete Cᵒᵖ) (f : Y.as.unop ⟶ X),
      (θ.hom.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) =
        (restrictedChartIso F κ f (f ≫ k) rfl).hom := by
    intro Y f
    have h₁ : (θ.hom.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) =
        (F.map f.op.toLoc).toFunctor.map κ.hom ≫
          (θ₀.hom.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) :=
      congrArg (fun q => (q.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f))) hθ
    rw [h₁, (h₀ Y f).1, restrictedChartIso_hom, restrictedChartIso_hom, Iso.refl_hom,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  refine ⟨κ, fun Y f => ⟨hval Y f, ?_⟩⟩
  have h₂ : (θ.hom.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) ≫
      (θ.inv.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f)) = 𝟙 _ :=
    congrArg (fun q => (q.as.app Y).toNatTrans.app (ULift.up (Discrete.mk f))) θ.hom_inv_id
  rw [hval] at h₂
  exact (Iso.eq_inv_comp _).mpr h₂ |>.trans (Category.comp_id _)

end HodgeAtoms
