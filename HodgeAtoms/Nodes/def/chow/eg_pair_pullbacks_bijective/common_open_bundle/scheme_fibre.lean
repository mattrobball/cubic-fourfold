module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-! # 2-fibre products that are represented by schemes

Let `h_A ⟶ D` and `h_B ⟶ D` be maps from schemes to a stack in groupoids. If the triples of a map
`T ⟶ A`, a map `T ⟶ B` and an isomorphism between the two objects of `D(T)` correspond to the maps
`T ⟶ W`, compatibly with base change, then `h_W` is the 2-fibre product. The second result
restricts a 2-fibre square with a scheme to an open part.
-/

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The points of a map to a scheme commute with base change. -/
theorem schemeStackHom_pt_map {P : SchPseudofunctor.{u}} {W : Scheme.{u}}
    (F : P ⟶ (schemeStack W).toSchPseudofunctor) {V V' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (s : V ⟶ V') (x : P.obj V) :
    ((F.app V').toFunctor.obj ((P.map s).toFunctor.obj x)).down.as =
      s.as.unop ≫ ((F.app V).toFunctor.obj x).down.as :=
  hom_eq (yoneda.obj W) ((Cat.Hom.toNatIso (F.naturality s)).hom.app x)

/-- A map to a scheme is an equivalence on `T`-points if the source has at most one arrow between
two objects, and its isomorphism classes are the maps `T ⟶ W`. -/
theorem schemeStackHom_isEquivalence_app {P : SchPseudofunctor.{u}} {W : Scheme.{u}}
    (F : P ⟶ (schemeStack W).toSchPseudofunctor) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (hsub : ∀ (x y : P.obj V) (f g : x ⟶ y), f = g)
    (hinj : ∀ x y : P.obj V, ((F.app V).toFunctor.obj x).down.as =
      ((F.app V).toFunctor.obj y).down.as → Nonempty (x ⟶ y))
    (hsurj : ∀ g : V.as.unop ⟶ W, ∃ x, ((F.app V).toFunctor.obj x).down.as = g) :
    (F.app V).toFunctor.IsEquivalence where
  faithful := ⟨fun {x y f g} _ => hsub x y f g⟩
  full := ⟨fun {x y} f => by
    obtain ⟨k⟩ := hinj x y (hom_eq (yoneda.obj W) f)
    exact ⟨k, Discrete.hom_eq⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨x, hx⟩ := hsurj y.down.as
    exact ⟨x, ⟨eqToIso (ULift.ext (Discrete.ext hx))⟩⟩⟩

section Pair

variable {D : StackInGroupoids.{u}} {A B W : Scheme.{u}}
  (cA : StackInGroupoids.Hom (schemeStack A) D) (cB : StackInGroupoids.Hom (schemeStack B) D)

/-- Suppose the triples `(T ⟶ A, T ⟶ B, i)`, with `i` an isomorphism between the two objects of
`D(T)`, correspond to the maps `T ⟶ W` over `A`, compatibly with base change. Then `h_W` is the
2-fibre product of `h_A` and `h_B` over `D`, as a stack over `h_A`. -/
theorem exists_twoFiber_scheme_overEquiv (r : W ⟶ A)
    (θ : ∀ {T : Scheme.{u}} (qa : T ⟶ A) (qb : T ⟶ B),
      ((cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb⟩⟩) → (T ⟶ W))
    (hr : ∀ {T : Scheme.{u}} (qa : T ⟶ A) (qb : T ⟶ B) (i), θ qa qb i ≫ r = qa)
    (hnat : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) (qa : T ⟶ A) (qb : T ⟶ B)
      (i : (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb⟩⟩),
      θ (s ≫ qa) (s ≫ qb)
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} cA cB s.op ⟨⟨⟨qa⟩⟩, ⟨⟨qb⟩⟩, i⟩) =
          s ≫ θ qa qb i)
    (hinj : ∀ {T : Scheme.{u}} (qa : T ⟶ A) (qb qb' : T ⟶ B) (i i'),
      θ qa qb i = θ qa qb' i' → ∃ h : qb = qb', h ▸ i = i')
    (hsurj : ∀ {T : Scheme.{u}} (g : T ⟶ W), ∃ qa qb i, θ qa qb i = g) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} cA cB ⟶ (schemeStack W).toSchPseudofunctor,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ schemeStackMap r ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cA cB) := by
  have key : ∀ {T : Scheme.{u}} {qa qa' : T ⟶ A} {qb qb' : T ⟶ B}
      (i : (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb⟩⟩)
      (i' : (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa'⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb'⟩⟩)
      (f₁ : (⟨⟨qa⟩⟩ : (schemeStack A).toSchPseudofunctor.obj ⟨op T⟩) ⟶ ⟨⟨qa'⟩⟩)
      (f₂ : (⟨⟨qb⟩⟩ : (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩) ⟶ ⟨⟨qb'⟩⟩)
      (_ : (cA.app ⟨op T⟩).toFunctor.map f₁ ≫ i'.hom =
        i.hom ≫ (cB.app ⟨op T⟩).toFunctor.map f₂), θ qa qb i = θ qa' qb' i' := by
    intro T qa qa' qb qb' i i' f₁ f₂ w
    obtain rfl : qa = qa' := hom_eq (yoneda.obj A) f₁
    obtain rfl : qb = qb' := hom_eq (yoneda.obj B) f₂
    obtain rfl : f₁ = 𝟙 _ := Discrete.hom_eq
    obtain rfl : f₂ = 𝟙 _ := Discrete.hom_eq
    have w' : i'.hom = i.hom := (Category.id_comp _).symm.trans
      ((congrArg (· ≫ i'.hom) ((cA.app ⟨op T⟩).toFunctor.map_id _).symm).trans
        (w.trans ((congrArg (i.hom ≫ ·) ((cB.app ⟨op T⟩).toFunctor.map_id _)).trans
          (Category.comp_id _))))
    exact congrArg (θ qa qb) (Iso.ext w'.symm)
  have key' : ∀ {T : Scheme.{u}} {qa qa' : T ⟶ A} {qb qb' : T ⟶ B}
      (i : (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb⟩⟩)
      (i' : (cA.app ⟨op T⟩).toFunctor.obj ⟨⟨qa'⟩⟩ ≅ (cB.app ⟨op T⟩).toFunctor.obj ⟨⟨qb'⟩⟩),
      θ qa qb i = θ qa' qb' i' →
        Nonempty ((⟨⟨⟨qa⟩⟩, ⟨⟨qb⟩⟩, i⟩ :
          TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} cA cB (op T)) ⟶
            ⟨⟨⟨qa'⟩⟩, ⟨⟨qb'⟩⟩, i'⟩) := by
    intro T qa qa' qb qb' i i' h
    obtain rfl : qa = qa' := (hr qa qb i).symm.trans ((congrArg (· ≫ r) h).trans (hr qa' qb' i'))
    obtain ⟨rfl, rfl⟩ := hinj qa qb qb' i i' h
    exact ⟨𝟙 _⟩
  let F : StackInGroupoids.Hom (StackInGroupoids.twoFiberProduct cA cB) (schemeStack W) :=
    schemeStackHomOfPoints (K := StackInGroupoids.twoFiberProduct cA cB) (S := W)
      (fun V x => θ (T := V.as.unop) x.fst.down.as x.snd.down.as x.iso)
      (fun V {x y} f => key (T := V.as.unop) x.iso y.iso f.fst f.snd f.w)
      (fun {V V'} s x => hnat s.as.unop x.fst.down.as x.snd.down.as x.iso)
  refine ⟨F, fun ⟨⟨T⟩⟩ => schemeStackHom_isEquivalence_app F ⟨op T⟩ ?_ ?_ ?_, ⟨eqToIso ?_⟩⟩
  · intro x y f g
    exact CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq
  · intro x y h
    exact key' x.iso y.iso h
  · intro g
    obtain ⟨qa, qb, i, h⟩ := hsurj g
    exact ⟨⟨⟨⟨qa⟩⟩, ⟨⟨qb⟩⟩, i⟩, h⟩
  · exact strongTrans_eq_of_pt (P := yoneda.obj A) fun T x => hr x.fst.down.as x.snd.down.as x.iso

end Pair

/-- Let `E ⟶ M ×_{h_B} h_{E'}` be a fibrewise equivalence and let `j : U ⟶ E` be the inclusion of
the part of `E` whose points in `E'` factor through a monomorphism `ι : W ⟶ E'`. Then
`U ⟶ M ×_{h_B} h_W` is a fibrewise equivalence over `M`. -/
theorem exists_openPart_overEquiv {E M U : SchPseudofunctor.{u}} {B E' W : Scheme.{u}}
    (π : M ⟶ (schemeStack B).toSchPseudofunctor) (r : E' ⟶ B) (p : E ⟶ M)
    (τ : E ⟶ (schemeStack E').toSchPseudofunctor) (θ : p ≫ π ≅ τ ≫ schemeStackMap r)
    (hL : ∀ X, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π (schemeStackMap r) p τ θ).app
      X).toFunctor.IsEquivalence)
    (ι : W ⟶ E') [Mono ι] (j : U ⟶ E) (hfull : ∀ X, (j.app X).toFunctor.Full)
    (hfaith : ∀ X, (j.app X).toFunctor.Faithful) (τU : U ⟶ (schemeStack W).toSchPseudofunctor)
    (hτ : ∀ X (y : U.obj X), ((τU.app X).toFunctor.obj y).down.as ≫ ι =
      ((τ.app X).toFunctor.obj ((j.app X).toFunctor.obj y)).down.as)
    (hess : ∀ X (y : E.obj X) (g : X.as.unop ⟶ W), g ≫ ι = ((τ.app X).toFunctor.obj y).down.as →
      ∃ y' : U.obj X, Nonempty ((j.app X).toFunctor.obj y' ≅ y)) :
    ∃ G : U ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π (schemeStackMap (ι ≫ r)),
      (∀ X, (G.app X).toFunctor.IsEquivalence) ∧
      Nonempty (G ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π (schemeStackMap (ι ≫ r)) ≅
        j ≫ p) := by
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π (schemeStackMap r) p τ θ
  have hpt : ∀ X (y : E.obj X), ((π.app X).toFunctor.obj ((p.app X).toFunctor.obj y)).down.as =
      ((τ.app X).toFunctor.obj y).down.as ≫ r := fun X y =>
    hom_eq (yoneda.obj B) ((θ.hom.as.app X).toNatTrans.app y)
  have heq : (j ≫ p) ≫ π = τU ≫ schemeStackMap (ι ≫ r) :=
    strongTrans_eq_of_pt (P := yoneda.obj B) fun T y =>
      (hpt ⟨op T⟩ ((j.app ⟨op T⟩).toFunctor.obj y)).trans
        ((congrArg (· ≫ r) (hτ ⟨op T⟩ y)).symm.trans (Category.assoc _ ι r))
  let G := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π (schemeStackMap (ι ≫ r)) (j ≫ p) τU
    (eqToIso heq)
  refine ⟨G, fun X => ?_, ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π
    (schemeStackMap (ι ≫ r)) (j ≫ p) τU (eqToIso heq)⟩⟩
  have hLX := hL X
  have hfX := hfull X
  have hffX := hfaith X
  refine { faithful := ⟨fun {y y' f g} h => ?_⟩, full := ⟨fun {y y'} h => ?_⟩,
           essSurj := ⟨fun z => ?_⟩ }
  · have h1 : (p.app X).toFunctor.map ((j.app X).toFunctor.map f) =
        (p.app X).toFunctor.map ((j.app X).toFunctor.map g) :=
      congrArg CategoricalPullback.Hom.fst h
    have h2 : (L.app X).toFunctor.map ((j.app X).toFunctor.map f) =
        (L.app X).toFunctor.map ((j.app X).toFunctor.map g) :=
      CategoricalPullback.hom_ext h1 Discrete.hom_eq
    exact (j.app X).toFunctor.map_injective ((L.app X).toFunctor.map_injective h2)
  · have hs : ((τ.app X).toFunctor.obj ((j.app X).toFunctor.obj y)).down.as =
        ((τ.app X).toFunctor.obj ((j.app X).toFunctor.obj y')).down.as :=
      (hτ X y).symm.trans ((congrArg (· ≫ ι) (hom_eq (yoneda.obj W) h.snd)).trans (hτ X y'))
    let h' : (L.app X).toFunctor.obj ((j.app X).toFunctor.obj y) ⟶
        (L.app X).toFunctor.obj ((j.app X).toFunctor.obj y') :=
      { fst := h.fst
        snd := eqToHom (ULift.ext (Discrete.ext hs))
        w := Discrete.hom_eq }
    obtain ⟨k, hk⟩ := (L.app X).toFunctor.map_surjective h'
    obtain ⟨k', rfl⟩ := (j.app X).toFunctor.map_surjective k
    have h1 := congrArg CategoricalPullback.Hom.fst hk
    exact ⟨k', CategoricalPullback.hom_ext h1 Discrete.hom_eq⟩
  · have hz : ((π.app X).toFunctor.obj z.fst).down.as = (z.snd.down.as ≫ ι) ≫ r :=
      (hom_eq (yoneda.obj B) z.iso.hom).trans (Category.assoc _ ι r).symm
    let z' : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} π (schemeStackMap r) X.as :=
      ⟨z.fst, ⟨⟨z.snd.down.as ≫ ι⟩⟩, eqToIso (ULift.ext (Discrete.ext hz))⟩
    let y := (L.app X).toFunctor.objPreimage z'
    let e : (L.app X).toFunctor.obj y ≅ z' := (L.app X).toFunctor.objObjPreimageIso z'
    have hy : ((τ.app X).toFunctor.obj y).down.as = z.snd.down.as ≫ ι :=
      hom_eq (yoneda.obj E') e.hom.snd
    obtain ⟨y', ⟨φ⟩⟩ := hess X y z.snd.down.as hy.symm
    have hy' : ((τU.app X).toFunctor.obj y').down.as = z.snd.down.as := by
      rw [← cancel_mono ι, hτ X y', ← hy]
      exact hom_eq (yoneda.obj E') ((τ.app X).toFunctor.map φ.hom)
    let e₁ : (p.app X).toFunctor.obj y ≅ z.fst := (CategoricalPullback.π₁ _ _).mapIso e
    exact ⟨y', ⟨CategoricalPullback.mkIso ((p.app X).toFunctor.mapIso φ ≪≫ e₁)
      (eqToIso (ULift.ext (Discrete.ext hy'))) Discrete.hom_eq⟩⟩

end HodgeAtoms.Stack
