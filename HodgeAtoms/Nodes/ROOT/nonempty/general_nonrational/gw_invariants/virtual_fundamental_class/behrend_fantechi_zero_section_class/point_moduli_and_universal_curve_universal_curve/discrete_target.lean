module
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public section
open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type 1} [Category.{0} C]
  {M U : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 1}} {P T : Cᵒᵖ ⥤ Type}

/-- In the fibres of the lifted discrete pseudofunctor of a presheaf there is at most one
morphism between two objects. -/
theorem subsingleton_hom_liftedPresheaf (a : LocallyDiscrete Cᵒᵖ)
    (A B : ((Pseudofunctor.ofPresheaf.{1} P).comp catULift.{1}).obj a) : Subsingleton (A ⟶ B) := by
  have h : Subsingleton ((ULiftHom.objDown.{1, 1} A : (Pseudofunctor.ofPresheaf.{1} P).obj a) ⟶
    (ULiftHom.objDown.{1, 1} B : (Pseudofunctor.ofPresheaf.{1} P).obj a)) := inferInstance
  exact ⟨fun x y => ULift.ext (h.elim x.down y.down)⟩

/-- Two strong transformations into the lifted discrete pseudofunctor of a presheaf which agree
on objects are isomorphic. -/
theorem nonempty_iso_of_obj_eq
    (e₁ e₂ : M ⟶ (Pseudofunctor.ofPresheaf.{1} P).comp catULift.{1})
    (h : ∀ (a : LocallyDiscrete Cᵒᵖ) (x : M.obj a),
      (e₁.app a).toFunctor.obj x = (e₂.app a).toFunctor.obj x) : Nonempty (e₁ ≅ e₂) :=
  ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (h a x))
      (fun _ => (subsingleton_hom_liftedPresheaf _ _ _).elim _ _)))
    (fun f => by
      ext x
      exact (subsingleton_hom_liftedPresheaf _ _ _).elim _ _)⟩

/-- A function on the objects of the fibres, constant along morphisms and compatible with
pullback, gives a strong transformation into the lifted discrete pseudofunctor. -/
theorem exists_strongTrans_liftedPresheaf
    (g : ∀ a : LocallyDiscrete Cᵒᵖ, M.obj a → P.obj a.as)
    (hmap : ∀ (a : LocallyDiscrete Cᵒᵖ) (x x' : M.obj a), (x ⟶ x') → g a x = g a x')
    (hnat : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : M.obj a),
      g b ((M.map f).toFunctor.obj x) = P.map f.as (g a x)) :
    ∃ e : M ⟶ (Pseudofunctor.ofPresheaf.{1} P).comp catULift.{1},
      ∀ (a : LocallyDiscrete Cᵒᵖ) (x : M.obj a),
        (e.app a).toFunctor.obj x = (⟨⟨g a x⟩⟩ : ULift (Discrete (P.obj a.as))) := by
  have hsub := subsingleton_hom_liftedPresheaf (P := P)
  let e : M ⟶ (Pseudofunctor.ofPresheaf.{1} P).comp catULift.{1} :=
    { app a := Functor.toCatHom
        (D := ((Pseudofunctor.ofPresheaf.{1} P).comp catULift.{1}).obj a)
        { obj x := (⟨⟨g a x⟩⟩ : ULift (Discrete (P.obj a.as)))
          map {x x'} φ := eqToHom (congrArg
            (fun y => (⟨⟨y⟩⟩ : ULift (Discrete (P.obj a.as)))) (hmap a x x' φ))
          map_id _ := (hsub _ _ _).elim _ _
          map_comp _ _ := (hsub _ _ _).elim _ _ }
      naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (congrArg
          (fun y => (⟨⟨y⟩⟩ : ULift (Discrete (P.obj b.as)))) (hnat f x)))
        (fun _ => (hsub _ _ _).elim _ _))
      naturality_naturality _ := by ext; exact (hsub _ _ _).elim _ _
      naturality_id _ := by ext; exact (hsub _ _ _).elim _ _
      naturality_comp _ _ := by ext; exact (hsub _ _ _).elim _ _ }
  exact ⟨e, fun _ _ => rfl⟩

/-- Let `π : U ⟶ M` be a strong transformation whose fibres are the sets of points of a presheaf
`P`, by a function `g` on the objects of `U`. Then `U` is the 2-fibre product of `P` and `M` over
a presheaf `T` with one-point values. A section of `π` corresponds to the point of `P` given by
`g`. -/
theorem exists_equivalence_twoFiberProduct (π : U ⟶ M) (p : P ⟶ T)
    (t : ∀ c, T.obj c) (ht : ∀ (c) (z : T.obj c), z = t c)
    (g : ∀ a : LocallyDiscrete Cᵒᵖ, U.obj a → P.obj a.as)
    (hmap : ∀ (a : LocallyDiscrete Cᵒᵖ) (x x' : U.obj a), (x ⟶ x') → g a x = g a x')
    (hnat : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : U.obj a),
      g b ((U.map f).toFunctor.obj x) = P.map f.as (g a x))
    (hinj : ∀ (a : LocallyDiscrete Cᵒᵖ) (x y : U.obj a) (φ ψ : x ⟶ y),
      (π.app a).toFunctor.map φ = (π.app a).toFunctor.map ψ → φ = ψ)
    (hfull : ∀ (a : LocallyDiscrete Cᵒᵖ) (x y : U.obj a), g a x = g a y →
      ∀ φ : (π.app a).toFunctor.obj x ⟶ (π.app a).toFunctor.obj y,
        ∃ ψ : x ⟶ y, (π.app a).toFunctor.map ψ = φ)
    (hess : ∀ (a : LocallyDiscrete Cᵒᵖ) (q : P.obj a.as) (m : M.obj a),
      ∃ x : U.obj a, g a x = q ∧ Nonempty ((π.app a).toFunctor.obj x ≅ m)) :
    ∃ (pP : Pseudofunctor.ofPresheaf.{1} P ⟶ Pseudofunctor.ofPresheaf.{1} T)
      (pM : M ⟶ (Pseudofunctor.ofPresheaf.{1} T).comp catULift.{1}),
      homOfStrongTrans pP = p ∧
      ∃ u : U ⟶ TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} (liftStrongTrans.{1} pP) pM,
        (∀ a, (u.app a).toFunctor.IsEquivalence) ∧
        Nonempty (u ≫ TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (liftStrongTrans.{1} pP) pM
          ≅ π) ∧
        ∀ (σ : M ⟶ U) (r : T ⟶ P),
          (∀ (a : LocallyDiscrete Cᵒᵖ) (m : M.obj a),
            g a ((σ.app a).toFunctor.obj m) = r.app a.as (t a.as)) →
          ∃ secP : Pseudofunctor.ofPresheaf.{1} T ⟶ Pseudofunctor.ofPresheaf.{1} P,
            homOfStrongTrans secP = r ∧
            Nonempty (σ ≫ u ≫
              TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} (liftStrongTrans.{1} pP) pM ≅
              pM ≫ liftStrongTrans.{1} secP) := by
  have hsub := subsingleton_hom_liftedPresheaf (P := P)
  have hsubT := subsingleton_hom_liftedPresheaf (P := T)
  have hT (a : LocallyDiscrete Cᵒᵖ)
      (A B : ((Pseudofunctor.ofPresheaf.{1} T).comp catULift.{1}).obj a) : A = B :=
    ULift.ext (Discrete.ext ((ht _ _).trans (ht _ _).symm))
  obtain ⟨s, hs⟩ := exists_strongTrans_liftedPresheaf g hmap hnat
  obtain ⟨pM, hpM⟩ := exists_strongTrans_liftedPresheaf (M := M) (P := T) (fun a _ => t a.as)
    (fun _ _ _ _ => rfl) (fun f _ => (ht _ _).symm)
  let pP : Pseudofunctor.ofPresheaf.{1} P ⟶ Pseudofunctor.ofPresheaf.{1} T :=
    Pseudofunctor.ofPresheafMap p
  obtain ⟨e⟩ := nonempty_iso_of_obj_eq (s ≫ liftStrongTrans.{1} pP) (π ≫ pM)
    (fun a x => hT a _ _)
  let u : U ⟶ TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} (liftStrongTrans.{1} pP) pM :=
    TauCeti.Stack.twoFiberProduct.lift.{0, 1, 0, 1} (liftStrongTrans.{1} pP) pM s π e
  refine ⟨pP, pM, rfl, u, fun a => ?_,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{0, 1, 0, 1} (liftStrongTrans.{1} pP) pM s π e⟩, ?_⟩
  · have hu : (u.app a).toFunctor = TauCeti.Stack.twoFiberProduct.liftApp.{0, 1, 0, 1}
      (liftStrongTrans.{1} pP) pM s π e a := rfl
    rw [hu]
    exact
      { faithful := ⟨fun {x y} φ ψ h => hinj a x y φ ψ (congrArg (fun k => k.snd) h)⟩
        full := ⟨fun {x y} F => by
          have h1 : g a x = g a y := by
            have k := F.fst
            have k' : (s.app a).toFunctor.obj x ⟶ (s.app a).toFunctor.obj y := k
            rw [hs, hs] at k'
            exact Discrete.eq_of_hom k'.down
          obtain ⟨ψ, hψ⟩ := hfull a x y h1 F.snd
          exact ⟨ψ, CategoricalPullback.hom_ext ((hsub _ _ _).elim _ _) hψ⟩⟩
        essSurj := ⟨fun Z => by
          obtain ⟨x, hx, ⟨i⟩⟩ := hess a (show ULift (Discrete (P.obj a.as)) from Z.fst).down.as Z.snd
          have hz : (s.app a).toFunctor.obj x = Z.fst := by
            rw [hs]
            exact ULift.ext (Discrete.ext hx)
          exact ⟨x, ⟨CategoricalPullback.mkIso (eqToIso hz) i ((hsubT _ _ _).elim _ _)⟩⟩⟩ }
  · intro σ r hr
    refine ⟨Pseudofunctor.ofPresheafMap r, rfl, nonempty_iso_of_obj_eq _ _ fun a m => ?_⟩
    have h1 : (s.app a).toFunctor.obj ((σ.app a).toFunctor.obj m) =
        ((liftStrongTrans.{1} (Pseudofunctor.ofPresheafMap r)).app a).toFunctor.obj
          ((pM.app a).toFunctor.obj m) := by
      rw [hs, hpM, hr]
      rfl
    exact h1

end HodgeAtoms.Stack
