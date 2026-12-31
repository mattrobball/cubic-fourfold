module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Whiskering

/-!
# Equivalence to a categorical pullback from lifting hypotheses

Given a 2-commutative square of categories satisfying the faithfulness, fullness, and essential
surjectivity clauses of `coGrothendieck_twoFiberProduct`, together with an equivalence `e : C ≌ C'`
and a comparison isomorphism `β : e.functor ⋙ F' ≅ F`, the induced functor
`T ⥤ Limits.CategoricalPullback F' G` is an equivalence compatible with both projections.
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅

/-- The functor `T ⥤ Limits.CategoricalPullback F' G` induced by a 2-commutative square
`γ : M ⋙ F ≅ N ⋙ G` and a comparison isomorphism `β : e.functor ⋙ F' ≅ F` along an equivalence
`e : C ≌ C'`. -/
def categoricalPullbackComparisonFunctor
    {T : Type u₁} {C : Type u₂} {C' : Type u₃} {A : Type u₄} {D : Type u₅}
    [Category.{v₁} T] [Category.{v₂} C] [Category.{v₃} C'] [Category.{v₄} A] [Category.{v₅} D]
    (M : T ⥤ C) (N : T ⥤ A) (F : C ⥤ D) (G : A ⥤ D)
    (γ : M ⋙ F ≅ N ⋙ G) (e : C ≌ C') (F' : C' ⥤ D) (β : e.functor ⋙ F' ≅ F) :
    T ⥤ Limits.CategoricalPullback F' G :=
  (Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F' G T).obj
    { fst := M ⋙ e.functor
      snd := N
      iso := Functor.associator M e.functor F' ≪≫ Functor.isoWhiskerLeft M β ≪≫ γ }

/-- The comparison functor into `Limits.CategoricalPullback F' G` is faithful when `(M, N)` is
jointly faithful. -/
theorem categoricalPullbackComparisonFunctor_faithful
    {T : Type u₁} {C : Type u₂} {C' : Type u₃} {A : Type u₄} {D : Type u₅}
    [Category.{v₁} T] [Category.{v₂} C] [Category.{v₃} C'] [Category.{v₄} A] [Category.{v₅} D]
    (M : T ⥤ C) (N : T ⥤ A) (F : C ⥤ D) (G : A ⥤ D)
    (γ : M ⋙ F ≅ N ⋙ G)
    (hfaith : ∀ {X Y : T} (m m' : X ⟶ Y),
      M.map m = M.map m' → N.map m = N.map m' → m = m')
    (e : C ≌ C') (F' : C' ⥤ D) (β : e.functor ⋙ F' ≅ F) :
    (categoricalPullbackComparisonFunctor M N F G γ e F' β).Faithful := by
  refine ⟨fun {X Y} m m' hm => ?_⟩
  have hfst : e.functor.map (M.map m) = e.functor.map (M.map m') :=
    congrArg CategoricalPullback.Hom.fst hm
  have hsnd : N.map m = N.map m' :=
    congrArg CategoricalPullback.Hom.snd hm
  exact hfaith m m' (e.functor.map_injective hfst) hsnd

/-- The comparison functor into `Limits.CategoricalPullback F' G` is full when compatible pairs of
morphisms under `(M, N)` lift to `T`. -/
theorem categoricalPullbackComparisonFunctor_full
    {T : Type u₁} {C : Type u₂} {C' : Type u₃} {A : Type u₄} {D : Type u₅}
    [Category.{v₁} T] [Category.{v₂} C] [Category.{v₃} C'] [Category.{v₄} A] [Category.{v₅} D]
    (M : T ⥤ C) (N : T ⥤ A) (F : C ⥤ D) (G : A ⥤ D)
    (γ : M ⋙ F ≅ N ⋙ G)
    (hfull : ∀ (X Y : T) (g : M.obj X ⟶ M.obj Y) (k : N.obj X ⟶ N.obj Y),
      F.map g ≫ γ.hom.app Y = γ.hom.app X ≫ G.map k →
      ∃ h : X ⟶ Y, M.map h = g ∧ N.map h = k)
    (e : C ≌ C') (F' : C' ⥤ D) (β : e.functor ⋙ F' ≅ F) :
    (categoricalPullbackComparisonFunctor M N F G γ e F' β).Full := by
  refine ⟨fun {X Y} φ => ?_⟩
  let g : M.obj X ⟶ M.obj Y := e.functor.preimage φ.fst
  let k : N.obj X ⟶ N.obj Y := φ.snd
  have hg : e.functor.map g = φ.fst := e.functor.map_preimage φ.fst
  have hw : F'.map (e.functor.map g) ≫ (β.hom.app (M.obj Y) ≫ γ.hom.app Y) =
      (β.hom.app (M.obj X) ≫ γ.hom.app X) ≫ G.map k := by
    have h := φ.w
    simp only [categoricalPullbackComparisonFunctor,
      Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
      Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp] at h
    rw [← hg] at h
    exact h
  have hnat : F'.map (e.functor.map g) ≫ β.hom.app (M.obj Y) =
      β.hom.app (M.obj X) ≫ F.map g := β.hom.naturality g
  have h1 : β.hom.app (M.obj X) ≫ F.map g ≫ γ.hom.app Y =
      β.hom.app (M.obj X) ≫ γ.hom.app X ≫ G.map k := by
    rw [← Category.assoc, ← hnat, Category.assoc, hw, Category.assoc]
  have h2 : F.map g ≫ γ.hom.app Y = γ.hom.app X ≫ G.map k :=
    (cancel_epi (β.hom.app (M.obj X))).mp h1
  obtain ⟨h, hM, hN⟩ := hfull X Y g k h2
  refine ⟨h, CategoricalPullback.hom_ext ?_ ?_⟩
  · show e.functor.map (M.map h) = φ.fst
    rw [hM, hg]
  · exact hN

/-- The comparison functor into `Limits.CategoricalPullback F' G` is essentially surjective when
compatible pairs of objects lift to `T`. -/
theorem categoricalPullbackComparisonFunctor_essSurj
    {T : Type u₁} {C : Type u₂} {C' : Type u₃} {A : Type u₄} {D : Type u₅}
    [Category.{v₁} T] [Category.{v₂} C] [Category.{v₃} C'] [Category.{v₄} A] [Category.{v₅} D]
    (M : T ⥤ C) (N : T ⥤ A) (F : C ⥤ D) (G : A ⥤ D)
    (γ : M ⋙ F ≅ N ⋙ G)
    (hsurj : ∀ (c : C) (t : A) (e₀ : G.obj t ≅ F.obj c),
      ∃ (X : T) (a : M.obj X ≅ c) (b : N.obj X ≅ t),
        γ.hom.app X ≫ G.map b.hom ≫ e₀.hom = F.map a.hom)
    (e : C ≌ C') (F' : C' ⥤ D) (β : e.functor ⋙ F' ≅ F) :
    (categoricalPullbackComparisonFunctor M N F G γ e F' β).EssSurj := by
  refine ⟨fun y => ?_⟩
  let c' : C' := y.fst
  let a : A := y.snd
  let i : F'.obj c' ≅ G.obj a := y.iso
  let c : C := e.inverse.obj c'
  let e₀ : G.obj a ≅ F.obj c :=
    i.symm ≪≫ (F'.mapIso (e.counitIso.app c')).symm ≪≫ β.app c
  obtain ⟨X, aIso, bIso, hX⟩ := hsurj c a e₀
  let eL : e.functor.obj (M.obj X) ≅ c' := e.functor.mapIso aIso ≪≫ e.counitIso.app c'
  refine ⟨X, ⟨CategoricalPullback.mkIso eL bIso ?_⟩⟩
  have hobj_iso :
      ((categoricalPullbackComparisonFunctor M N F G γ e F' β).obj X).iso.hom =
        β.hom.app (M.obj X) ≫ γ.hom.app X := by
    simp only [categoricalPullbackComparisonFunctor,
      Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
      Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp]
    rfl
  rw [hobj_iso]
  have hnat : F'.map (e.functor.map aIso.hom) ≫ β.hom.app c =
      β.hom.app (M.obj X) ≫ F.map aIso.hom := β.hom.naturality aIso.hom
  have h1 : β.hom.app (M.obj X) ≫ γ.hom.app X ≫ G.map bIso.hom ≫ e₀.hom =
      F'.map (e.functor.map aIso.hom) ≫ β.hom.app c := by
    rw [hX, hnat]
  have he₀ : e₀.hom = i.inv ≫ F'.map (e.counitIso.inv.app c') ≫ β.hom.app c := by
    simp only [e₀, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.app_hom]
    rfl
  rw [he₀] at h1
  have h2 : (β.hom.app (M.obj X) ≫ γ.hom.app X ≫ G.map bIso.hom ≫ i.inv ≫
        F'.map (e.counitIso.inv.app c')) ≫ β.hom.app c =
      F'.map (e.functor.map aIso.hom) ≫ β.hom.app c := by
    simpa only [Category.assoc] using h1
  have h3 : β.hom.app (M.obj X) ≫ γ.hom.app X ≫ G.map bIso.hom ≫ i.inv ≫
        F'.map (e.counitIso.inv.app c') =
      F'.map (e.functor.map aIso.hom) :=
    (cancel_mono (β.hom.app c)).mp h2
  have h4 := congrArg (· ≫ F'.map (e.counitIso.hom.app c') ≫ i.hom) h3
  have hcounit : F'.map (e.counitIso.inv.app c') ≫ F'.map (e.counitIso.hom.app c') = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]
  have hL : F'.map eL.hom ≫ i.hom =
      F'.map (e.functor.map aIso.hom) ≫ F'.map (e.counitIso.hom.app c') ≫ i.hom := by
    simp only [eL, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rfl
  have hR : (β.hom.app (M.obj X) ≫ γ.hom.app X ≫ G.map bIso.hom ≫ i.inv ≫
        F'.map (e.counitIso.inv.app c')) ≫ F'.map (e.counitIso.hom.app c') ≫ i.hom =
      (β.hom.app (M.obj X) ≫ γ.hom.app X) ≫ G.map bIso.hom := by
    simp only [Category.assoc]
    rw [← Category.assoc (F'.map (e.counitIso.inv.app c')) (F'.map (e.counitIso.hom.app c')) i.hom,
      hcounit, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  exact hL.trans (h4.symm.trans hR)

/-- Given a 2-commutative square of categories satisfying joint faithfulness, morphism lifting,
and object lifting, together with an equivalence `e : C ≌ C'` and `β : e.functor ⋙ F' ≅ F`,
there is an equivalence `E : T ≌ Limits.CategoricalPullback F' G` compatible with both
projections. -/
theorem exists_categoricalPullback_equivalence
    {T : Type u₁} {C : Type u₂} {C' : Type u₃} {A : Type u₄} {D : Type u₅}
    [Category.{v₁} T] [Category.{v₂} C] [Category.{v₃} C'] [Category.{v₄} A] [Category.{v₅} D]
    (M : T ⥤ C) (N : T ⥤ A) (F : C ⥤ D) (G : A ⥤ D)
    (γ : M ⋙ F ≅ N ⋙ G)
    (hfaith : ∀ {X Y : T} (m m' : X ⟶ Y),
      M.map m = M.map m' → N.map m = N.map m' → m = m')
    (hfull : ∀ (X Y : T) (g : M.obj X ⟶ M.obj Y) (k : N.obj X ⟶ N.obj Y),
      F.map g ≫ γ.hom.app Y = γ.hom.app X ≫ G.map k →
      ∃ h : X ⟶ Y, M.map h = g ∧ N.map h = k)
    (hsurj : ∀ (c : C) (t : A) (e₀ : G.obj t ≅ F.obj c),
      ∃ (X : T) (a : M.obj X ≅ c) (b : N.obj X ≅ t),
        γ.hom.app X ≫ G.map b.hom ≫ e₀.hom = F.map a.hom)
    (e : C ≌ C') (F' : C' ⥤ D) (β : e.functor ⋙ F' ≅ F) :
    ∃ E : T ≌ Limits.CategoricalPullback F' G,
      Nonempty (E.functor ⋙ Limits.CategoricalPullback.π₁ F' G ≅ M ⋙ e.functor) ∧
      Nonempty (E.functor ⋙ Limits.CategoricalPullback.π₂ F' G ≅ N) := by
  let H := categoricalPullbackComparisonFunctor M N F G γ e F' β
  have hFaith : H.Faithful := categoricalPullbackComparisonFunctor_faithful M N F G γ hfaith e F' β
  have hFull : H.Full := categoricalPullbackComparisonFunctor_full M N F G γ hfull e F' β
  have hEss : H.EssSurj := categoricalPullbackComparisonFunctor_essSurj M N F G γ hsurj e F' β
  have : H.IsEquivalence := ⟨hFaith, hFull, hEss⟩
  refine ⟨H.asEquivalence,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)⟩,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)⟩⟩

end HodgeAtoms.Stack
