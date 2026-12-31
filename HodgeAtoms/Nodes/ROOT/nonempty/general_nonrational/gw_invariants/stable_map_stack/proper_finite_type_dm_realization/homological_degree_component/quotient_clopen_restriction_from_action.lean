module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_to_full

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

universe u
universe w₃ w₂ w₁ v₂ u₂

section PostComp

variable {S : Scheme.{u}} {G P PB : Over S} [GrpObj G] [ModObj G P] [ModObj G PB]
  {m : PB ⟶ P} [Mono m] [IsModHom G m]

/-- Postcomposition with `m` on equivariant maps: an object of `[PB/G]` over `T` sent to the
object of `[P/G]` with the same torsor and equivariant map composed with `m`. -/
private def postMObj {T : Over S} (q' : QuotientStackObj G PB T) : QuotientStackObj G P T where
  E := q'.E
  π := q'.π
  act := q'.act
  isTorsor := q'.isTorsor
  eps := q'.eps ≫ m
  isEquivariant := by
    have hm : IsModHom G m := inferInstance
    refine ⟨?_⟩
    calc γ[G, q'.E] ≫ (q'.eps ≫ m) = (γ[G, q'.E] ≫ q'.eps) ≫ m := (Category.assoc _ _ _).symm
      _ = ((G ◁ q'.eps) ≫ γ[G, PB]) ≫ m := congrArg (fun f => f ≫ m) q'.isEquivariant.smul_hom
      _ = (G ◁ q'.eps) ≫ (γ[G, PB] ≫ m) := Category.assoc _ _ _
      _ = (G ◁ q'.eps) ≫ ((G ◁ m) ≫ γ[G, P]) :=
        congrArg (fun f => (G ◁ q'.eps) ≫ f) hm.smul_hom
      _ = ((G ◁ q'.eps) ≫ (G ◁ m)) ≫ γ[G, P] := (Category.assoc _ _ _).symm
      _ = (G ◁ (q'.eps ≫ m)) ≫ γ[G, P] :=
        congrArg (fun f => f ≫ γ[G, P]) (whiskerLeft_comp G q'.eps m).symm

/-- The functor `[PB/G](T) ⥤ [P/G](T)` given by postcomposition with `m`. -/
private def postMFunctor (T : Over S) : QuotientStackObj G PB T ⥤ QuotientStackObj G P T where
  obj := postMObj (m := m)
  map {x y} φ :=
    { u := φ.u
      overT := φ.overT
      isIso := φ.isIso
      equivariant := φ.equivariant
      commutes := by
        show φ.u ≫ (y.eps ≫ m) = x.eps ≫ m
        rw [← Category.assoc, φ.commutes] }
  map_id x := QuotientStackHom.ext rfl
  map_comp φ ψ := QuotientStackHom.ext rfl

private theorem postMFaithful (T : Over S) : (postMFunctor (G := G) (m := m) T).Faithful :=
  ⟨fun {x y} φ ψ h => by
    apply QuotientStackHom.ext
    have hu := congrArg QuotientStackHom.u h
    exact hu⟩

private theorem postMFull (T : Over S) : (postMFunctor (G := G) (m := m) T).Full := by
  refine ⟨fun {x y} φ => ⟨⟨φ.u, φ.overT, φ.isIso, φ.equivariant, ?_⟩, QuotientStackHom.ext rfl⟩⟩
  exact (cancel_mono m).mp ((Category.assoc _ _ _).trans φ.commutes)

/-- Postcomposition with `m` commutes with base change, by the identity torsor map. -/
private noncomputable def postMPullbackIso {S : Scheme.{u}} {G P PB T T' : Over S} [GrpObj G]
    [ModObj G P] [ModObj G PB] {m : PB ⟶ P} [Mono m] [IsModHom G m] (t : T' ⟶ T) :
    QuotientStack.pullbackFunctor (G := G) (P := PB) t ⋙ postMFunctor (G := G) (m := m) T' ≅
      postMFunctor (G := G) (m := m) T ⋙ QuotientStack.pullbackFunctor (G := G) (P := P) t :=
  NatIso.ofComponents (fun q' =>
    { hom := ⟨𝟙 _, Category.id_comp _, ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩, by
                refine ⟨?_⟩
                simp [postMFunctor, postMObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
                rfl, by
                show (𝟙 _) ≫ (pullback.fst q'.π t ≫ (q'.eps ≫ m)) =
                  (pullback.fst q'.π t ≫ q'.eps) ≫ m
                rw [Category.id_comp, Category.assoc]⟩
      inv := ⟨𝟙 _, Category.id_comp _, ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩, by
                refine ⟨?_⟩
                simp [postMFunctor, postMObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj]
                rfl, by
                show (𝟙 _) ≫ ((pullback.fst q'.π t ≫ q'.eps) ≫ m) =
                  pullback.fst q'.π t ≫ (q'.eps ≫ m)
                rw [Category.id_comp, Category.assoc]⟩
      hom_inv_id := QuotientStackHom.ext (by
        show (𝟙 _) ≫ (𝟙 _) = 𝟙 _
        exact Category.comp_id _)
      inv_hom_id := QuotientStackHom.ext (by
        show (𝟙 _) ≫ (𝟙 _) = 𝟙 _
        exact Category.comp_id _) })
    (fun {x y} φ => QuotientStackHom.ext (by
      show ((QuotientStack.pullbackHom t φ).u ≫ 𝟙 _) =
        (𝟙 _ ≫ (QuotientStack.pullbackHom t
          ((postMFunctor (G := G) (m := m) T).map φ)).u)
      rw [Category.comp_id, Category.id_comp]
      rfl))

end PostComp

section FactorProperty

variable {S : Scheme.{u}} {G P PB : Over S} [GrpObj G] [ModObj G P] [ModObj G PB]
  {m : PB ⟶ P} [Mono m] [IsModHom G m]

/-- The object property of `[P/G]` cut out by equivariant maps factoring through `m`: an object
over `T` has the property when its equivariant map to `P` factors through `m`. -/
private def factorsThroughProperty : (quotientSlice G P).ObjectProperty where
  prop T x := ∃ l : x.E ⟶ PB, l ≫ m = x.eps

private instance : (factorsThroughProperty (G := G) (P := P) (PB := PB)
    (m := m)).IsClosedUnderMapObj where
  map_obj {T T'} {x} hx f := by
    obtain ⟨l, hl⟩ := hx
    refine ⟨pullback.fst x.π f.as.unop ≫ l, ?_⟩
    show (pullback.fst x.π f.as.unop ≫ l) ≫ m = pullback.fst x.π f.as.unop ≫ x.eps
    rw [Category.assoc, hl]

private theorem sliceMapPostMPullback_u {a b c : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : (quotientSlice G PB).obj a) :
    ((((Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) f.as.unop)).hom ▷
      (quotientSlice G P).map g).toNatTrans.app x)).u =
      𝟙 _ := by
  exact pullback.map_id

/-- A composite of an identity and `b` equals the composite of `b` and five identities. -/
private theorem comp_eq_of_ids {C : Type*} [Category C] {X Y : C} {a : X ⟶ X} {b r p : X ⟶ Y}
    {q₁ q₂ q₃ q₄ q₅ : Y ⟶ Y} (ha : a = 𝟙 X) (hb : b = r) (hp : p = r) (h₁ : q₁ = 𝟙 Y)
    (h₂ : q₂ = 𝟙 Y) (h₃ : q₃ = 𝟙 Y) (h₄ : q₄ = 𝟙 Y) (h₅ : q₅ = 𝟙 Y) :
    a ≫ b = p ≫ q₁ ≫ q₂ ≫ q₃ ≫ q₄ ≫ q₅ := by
  subst ha hb hp h₁ h₂ h₃ h₄ h₅
  simp

/-- From a torsor isomorphism `u : q'.E ≅ q.E` compatible with the maps to the base and, after
`m`, to `P`, get an isomorphism of `[P/G]`-objects between the postcomposition of `q'` and `q`. -/
private def postMIso {T : Over S} {q' : QuotientStackObj G PB T} {q : QuotientStackObj G P T}
    (u : q'.E ≅ q.E) (hπ : u.hom ≫ q.π = q'.π) (heps : q'.eps ≫ m = u.hom ≫ q.eps)
    (hmod : IsModHom G u.hom) : (postMFunctor (G := G) (m := m) T).obj q' ≅ q where
  hom := ⟨u.hom, hπ, ⟨⟨u.inv, Iso.hom_inv_id u, Iso.inv_hom_id u⟩⟩, hmod, heps.symm⟩
  inv := ⟨u.inv, by
            calc u.inv ≫ q'.π = u.inv ≫ (u.hom ≫ q.π) := by rw [← hπ]
              _ = q.π := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp],
          ⟨⟨u.hom, Iso.inv_hom_id u, Iso.hom_inv_id u⟩⟩, by
            refine ⟨?_⟩
            apply (cancel_mono u.hom).mp
            calc (γ[G, q.E] ≫ u.inv) ≫ u.hom = γ[G, q.E] := by
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
              _ = (G ◁ (𝟙 q.E)) ≫ γ[G, q.E] := by simp
              _ = (G ◁ (u.inv ≫ u.hom)) ≫ γ[G, q.E] := by rw [Iso.inv_hom_id]
              _ = ((G ◁ u.inv) ≫ (G ◁ u.hom)) ≫ γ[G, q.E] := by rw [whiskerLeft_comp]
              _ = (G ◁ u.inv) ≫ ((G ◁ u.hom) ≫ γ[G, q.E]) := Category.assoc _ _ _
              _ = (G ◁ u.inv) ≫ (γ[G, q'.E] ≫ u.hom) := by rw [hmod.smul_hom]; rfl
              _ = ((G ◁ u.inv) ≫ γ[G, q'.E]) ≫ u.hom := (Category.assoc _ _ _).symm, by
            calc u.inv ≫ (q'.eps ≫ m) = u.inv ≫ (u.hom ≫ q.eps) := by rw [heps]
              _ = q.eps := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩
  hom_inv_id := QuotientStackHom.ext (Iso.hom_inv_id u)
  inv_hom_id := QuotientStackHom.ext (Iso.inv_hom_id u)

private theorem postMCompAppU {a b c : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (quotientSlice G PB).obj a) :
    (((Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) (f ≫ g).as.unop)).hom ≫
      (postMFunctor (G := G) (m := m) a.as.unop).toCatHom ◁
        ((quotientSlice G P).mapComp f g).hom).toNatTrans.app x).u =
    ((((quotientSlice G PB).mapComp f g).hom ▷
        (postMFunctor (G := G) (m := m) c.as.unop).toCatHom ≫
      (Bicategory.associator ((quotientSlice G PB).map f) ((quotientSlice G PB).map g)
        (postMFunctor (G := G) (m := m) c.as.unop).toCatHom).hom ≫
      ((quotientSlice G PB).map f) ◁
        (Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) g.as.unop)).hom ≫
      (Bicategory.associator ((quotientSlice G PB).map f)
        (postMFunctor (G := G) (m := m) b.as.unop).toCatHom
        ((quotientSlice G P).map g)).inv ≫
      (Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) f.as.unop)).hom ▷
        (quotientSlice G P).map g ≫
      (Bicategory.associator (postMFunctor (G := G) (m := m) a.as.unop).toCatHom
        ((quotientSlice G P).map f) ((quotientSlice G P).map g)).hom).toNatTrans.app x).u := by
  have h1 : (((Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) (f ≫ g).as.unop)).hom).toNatTrans.app x).u =
      𝟙 _ := rfl
  have h2 : (((postMFunctor (G := G) (m := m) a.as.unop).toCatHom ◁
      ((quotientSlice G P).mapComp f g).hom).toNatTrans.app x).u =
      (pullbackLeftPullbackSndIso x.π f.as.unop g.as.unop).inv := rfl
  have h3 : ((((quotientSlice G PB).mapComp f g).hom ▷
      (postMFunctor (G := G) (m := m) c.as.unop).toCatHom).toNatTrans.app x).u =
      (pullbackLeftPullbackSndIso x.π f.as.unop g.as.unop).inv := rfl
  have h4 : ((((quotientSlice G PB).map f) ◁
      (Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) g.as.unop)).hom).toNatTrans.app x).u =
      𝟙 _ := rfl
  have h5 : (((Bicategory.associator ((quotientSlice G PB).map f) ((quotientSlice G PB).map g)
      (postMFunctor (G := G) (m := m) c.as.unop).toCatHom).hom).toNatTrans.app x).u =
      𝟙 _ := rfl
  have h6 : (((Bicategory.associator ((quotientSlice G PB).map f)
      (postMFunctor (G := G) (m := m) b.as.unop).toCatHom
      ((quotientSlice G P).map g)).inv).toNatTrans.app x).u =
      𝟙 _ := rfl
  have h7 : ((((Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) f.as.unop)).hom ▷
      (quotientSlice G P).map g).toNatTrans.app x)).u =
      𝟙 _ := sliceMapPostMPullback_u f g x
  have h8 : (((Bicategory.associator (postMFunctor (G := G) (m := m) a.as.unop).toCatHom
      ((quotientSlice G P).map f) ((quotientSlice G P).map g)).hom).toNatTrans.app x).u =
      𝟙 _ := rfl
  have key := comp_eq_of_ids h1 h2 h3 h5 h4 h6 h7 h8
  exact key

/-- Postcomposition with `m` as a strong transformation `[PB/G] ⟶ [P/G]`: the fibre functors
are postcomposition, and naturality is the identity torsor map commuting with base change. -/
private noncomputable def postMStrongTrans :
    (quotientSlice G PB).StrongTrans (quotientSlice G P) where
  app T := (postMFunctor (G := G) (m := m) T.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) f.as.unop)
  naturality_naturality := by
    intro a b f g hη
    obtain rfl := LocallyDiscrete.eq_of_hom hη
    obtain rfl : hη = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _).symm)))
  naturality_id := by
    intro a
    ext x
    apply QuotientStackHom.ext
    show (((Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) (𝟙 a.as).unop)).hom).toNatTrans.app x).u ≫
        (((postMFunctor (G := G) (m := m) a.as.unop).toCatHom ◁
          ((quotientSlice G P).mapId a).hom).toNatTrans.app x).u =
      ((((quotientSlice G PB).mapId a).hom ▷
          (postMFunctor (G := G) (m := m) a.as.unop).toCatHom).toNatTrans.app x).u ≫
        (((Bicategory.leftUnitor (postMFunctor (G := G) (m := m) a.as.unop).toCatHom).hom).toNatTrans.app x).u ≫
        (((Bicategory.rightUnitor (postMFunctor (G := G) (m := m) a.as.unop).toCatHom).inv).toNatTrans.app x).u
    have hId : (((Cat.Hom.isoMk (postMPullbackIso (G := G) (m := m) (𝟙 a.as).unop)).hom).toNatTrans.app x).u =
        𝟙 _ := rfl
    have w1 : (((postMFunctor (G := G) (m := m) a.as.unop).toCatHom ◁
        ((quotientSlice G P).mapId a).hom).toNatTrans.app x).u =
        pullback.fst x.π (𝟙 a.as.unop) := rfl
    have w2 : ((((quotientSlice G PB).mapId a).hom ▷
        (postMFunctor (G := G) (m := m) a.as.unop).toCatHom).toNatTrans.app x).u =
        pullback.fst x.π (𝟙 a.as.unop) := rfl
    have w3 : (((Bicategory.leftUnitor (postMFunctor (G := G) (m := m) a.as.unop).toCatHom).hom).toNatTrans.app x).u =
        𝟙 x.E := rfl
    have w4 : (((Bicategory.rightUnitor (postMFunctor (G := G) (m := m) a.as.unop).toCatHom).inv).toNatTrans.app x).u =
        𝟙 x.E := rfl
    rw [hId, w1, w2, w3, w4]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id _)).symm
  naturality_comp := by
    intro a b c f g
    ext x
    apply QuotientStackHom.ext
    exact postMCompAppU f g x

end FactorProperty

/-- Once the monomorphic and equivariant inclusion `m : PB ⟶ P` and the object lift are given,
the restricted quotient pseudofunctor realizes the full sub-pseudofunctor cut out by maps factoring
through `m`, via a strong transformation from `K` to `[PB/G]` that is an equivalence over every
test scheme. -/
@[blueprint "quotient_clopen_restriction_from_action"]
theorem quotientClopenRestrictionFromAction {S : Scheme.{u}} (G P PB : Over S)
    [GrpObj G] [ModObj G P] [ModObj G PB] (m : PB ⟶ P) [Mono m] [IsModHom G m]
    (hLift : ∀ (T : Over S) (q : QuotientStackObj G P T) (l : q.E ⟶ PB),
      l ≫ m = q.eps →
        ∃ q' : QuotientStackObj G PB T, ∃ u : q'.E ≅ q.E,
          letI := q'.act
          letI := q.act
          (u.hom ≫ q.π = q'.π ∧ q'.eps ≫ m = u.hom ≫ q.eps ∧ IsModHom G u.hom))
    {K St : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (inc : K.StrongTrans St)
    (hinc : ∀ T : Over S, Nonempty ((inc.app ⟨op T⟩).toFunctor.FullyFaithful))
    (Θ : St.StrongTrans (quotientSlice G P))
    (hΘ : ∀ T : Over S, (Θ.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hess : ∀ (T : Over S) (x : St.obj ⟨op T⟩),
      (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅ x)) ↔
        ∃ l : ((Θ.app ⟨op T⟩).toFunctor.obj x).E ⟶ PB,
          l ≫ m = ((Θ.app ⟨op T⟩).toFunctor.obj x).eps) :
    ∃ Θ' : K.StrongTrans (quotientSlice G PB),
      (∀ T : Over S, (Θ'.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      ∀ (T : Over S) (y : K.obj ⟨op T⟩),
        let q' := (Θ'.app ⟨op T⟩).toFunctor.obj y
        let q := (Θ.app ⟨op T⟩).toFunctor.obj ((inc.app ⟨op T⟩).toFunctor.obj y)
        ∃ u : q'.E ≅ q.E,
          letI := q'.act
          letI := q.act
          (u.hom ≫ q.π = q'.π ∧ q'.eps ≫ m = u.hom ≫ q.eps ∧ IsModHom G u.hom) := by
  classical
  let R : (quotientSlice G P).ObjectProperty :=
    factorsThroughProperty (G := G) (P := P) (PB := PB) (m := m)
  haveI : R.IsClosedUnderMapObj :=
    (inferInstance : (factorsThroughProperty (G := G) (P := P) (PB := PB)
      (m := m)).IsClosedUnderMapObj)
  have ha : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (x : K.obj a),
      R.prop a (((inc.vcomp Θ).app a).toFunctor.obj x) := by
    intro a x
    exact (hess a.as.unop ((inc.app ⟨op a.as.unop⟩).toFunctor.obj x)).mp ⟨x, ⟨Iso.refl _⟩⟩
  have hb : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (x : (quotientSlice G PB).obj a),
      R.prop a (((postMStrongTrans (G := G) (P := P) (PB := PB) (m := m)).app a).toFunctor.obj x) := by
    intro a x
    exact ⟨x.eps, rfl⟩
  let a : K.StrongTrans R.fullsubcategory :=
    strongTransLiftToFull (α := inc.vcomp Θ) (R := R) ha
  let b : (quotientSlice G PB).StrongTrans R.fullsubcategory :=
    strongTransLiftToFull (α := postMStrongTrans (G := G) (P := P) (PB := PB) (m := m))
      (R := R) hb
  have haEquiv : ∀ T : Over S, ((a.app ⟨op T⟩).toFunctor).IsEquivalence := by
    intro T
    haveI : (((inc.vcomp Θ).app ⟨op T⟩).toFunctor).Faithful := by
      haveI := (hinc T).some.faithful
      haveI := (hΘ T).faithful
      show (((inc.app ⟨op T⟩).toFunctor) ⋙ ((Θ.app ⟨op T⟩).toFunctor)).Faithful
      infer_instance
    haveI : (((inc.vcomp Θ).app ⟨op T⟩).toFunctor).Full := by
      haveI := (hinc T).some.full
      haveI := (hΘ T).full
      show (((inc.app ⟨op T⟩).toFunctor) ⋙ ((Θ.app ⟨op T⟩).toFunctor)).Full
      infer_instance
    haveI : ((a.app ⟨op T⟩).toFunctor).Faithful := by
      show (((R.prop ⟨op T⟩).lift (((inc.vcomp Θ).app ⟨op T⟩).toFunctor) (ha ⟨op T⟩))).Faithful
      infer_instance
    haveI : ((a.app ⟨op T⟩).toFunctor).Full := by
      show (((R.prop ⟨op T⟩).lift (((inc.vcomp Θ).app ⟨op T⟩).toFunctor) (ha ⟨op T⟩))).Full
      infer_instance
    haveI := (hΘ T).essSurj
    refine { essSurj := ⟨fun z => ?_⟩ }
    obtain ⟨l, hl⟩ := z.property
    obtain ⟨x, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage ((Θ.app ⟨op T⟩).toFunctor) z.obj
    obtain ⟨y, ⟨j⟩⟩ := (hess T x).mpr
      ⟨i.hom.u ≫ l, by rw [Category.assoc, hl]; exact i.hom.commutes⟩
    exact ⟨y, ⟨(R.prop ⟨op T⟩).isoMk (show ((a.app ⟨op T⟩).toFunctor.obj y).obj ≅ z.obj from
      ((Θ.app ⟨op T⟩).toFunctor.mapIso j) ≪≫ i)⟩⟩
  have hbEquiv : ∀ T : Over S, ((b.app ⟨op T⟩).toFunctor).IsEquivalence := by
    intro T
    haveI : ((postMStrongTrans (G := G) (P := P) (PB := PB) (m := m)).app ⟨op T⟩).toFunctor.Faithful :=
      postMFaithful (G := G) (m := m) T
    haveI : ((postMStrongTrans (G := G) (P := P) (PB := PB) (m := m)).app ⟨op T⟩).toFunctor.Full :=
      postMFull (G := G) (m := m) T
    haveI : ((b.app ⟨op T⟩).toFunctor).Faithful := by
      show (((R.prop ⟨op T⟩).lift
        ((postMStrongTrans (G := G) (P := P) (PB := PB) (m := m)).app ⟨op T⟩).toFunctor
        (hb ⟨op T⟩))).Faithful
      infer_instance
    haveI : ((b.app ⟨op T⟩).toFunctor).Full := by
      show (((R.prop ⟨op T⟩).lift
        ((postMStrongTrans (G := G) (P := P) (PB := PB) (m := m)).app ⟨op T⟩).toFunctor
        (hb ⟨op T⟩))).Full
      infer_instance
    refine { essSurj := ⟨fun z => ?_⟩ }
    obtain ⟨l, hl⟩ := z.property
    obtain ⟨q', u, hπ, heps, hmod⟩ := hLift T z.obj l hl
    exact ⟨q', ⟨(R.prop ⟨op T⟩).isoMk
      (show ((b.app ⟨op T⟩).toFunctor.obj q').obj ≅ z.obj from
        postMIso (m := m) u hπ heps hmod)⟩⟩
  haveI : ∀ a : LocallyDiscrete (Over S)ᵒᵖ, ((b.app a).toFunctor).IsEquivalence :=
    fun a => hbEquiv a.as.unop
  refine ⟨a.vcomp b.equivalenceOfIsEquivalence.inv, fun T => ?_, fun T y => ?_⟩
  · haveI := haEquiv T
    haveI := hbEquiv T
    show (((a.app ⟨op T⟩).toFunctor) ⋙ ((b.app ⟨op T⟩).toFunctor.inv)).IsEquivalence
    infer_instance
  · haveI := hbEquiv T
    let α := (b.app ⟨op T⟩).toFunctor.asEquivalence.counitIso.app
      ((a.app ⟨op T⟩).toFunctor.obj y)
    haveI : IsIso α.hom.hom.u := α.hom.hom.isIso
    let u := asIso α.hom.hom.u
    have probeL : ((Θ.app ⟨op T⟩).toFunctor.obj ((inc.app ⟨op T⟩).toFunctor.obj y)).π =
        ((𝟭 ↑(R.fullsubcategory.obj ⟨op T⟩)).obj ((a.app ⟨op T⟩).toFunctor.obj y)).obj.π := rfl
    have probeR : (((a.vcomp b.equivalenceOfIsEquivalence.inv).app ⟨op T⟩).toFunctor.obj y).π =
        (((b.app ⟨op T⟩).toFunctor.asEquivalence.inverse ⋙
          (b.app ⟨op T⟩).toFunctor.asEquivalence.functor).obj
            ((a.app ⟨op T⟩).toFunctor.obj y)).obj.π := rfl
    have probeU : u.hom = α.hom.hom.u := rfl
    have h1 : u.hom ≫ ((Θ.app ⟨op T⟩).toFunctor.obj ((inc.app ⟨op T⟩).toFunctor.obj y)).π =
        (((a.vcomp b.equivalenceOfIsEquivalence.inv).app ⟨op T⟩).toFunctor.obj y).π := by
      rw [probeL, probeR, probeU]
      exact α.hom.hom.overT
    have probeE : ((Θ.app ⟨op T⟩).toFunctor.obj ((inc.app ⟨op T⟩).toFunctor.obj y)).eps =
        ((𝟭 ↑(R.fullsubcategory.obj ⟨op T⟩)).obj ((a.app ⟨op T⟩).toFunctor.obj y)).obj.eps := rfl
    have probeE2 : (((a.vcomp b.equivalenceOfIsEquivalence.inv).app ⟨op T⟩).toFunctor.obj y).eps ≫ m =
        (((b.app ⟨op T⟩).toFunctor.asEquivalence.inverse ⋙
          (b.app ⟨op T⟩).toFunctor.asEquivalence.functor).obj
            ((a.app ⟨op T⟩).toFunctor.obj y)).obj.eps := rfl
    have h2 : (((a.vcomp b.equivalenceOfIsEquivalence.inv).app ⟨op T⟩).toFunctor.obj y).eps ≫ m =
        u.hom ≫ ((Θ.app ⟨op T⟩).toFunctor.obj ((inc.app ⟨op T⟩).toFunctor.obj y)).eps := by
      rw [probeE, probeE2, probeU]
      exact α.hom.hom.commutes.symm
    have h3 : letI := (((b.app ⟨op T⟩).toFunctor.asEquivalence.inverse ⋙
          (b.app ⟨op T⟩).toFunctor.asEquivalence.functor).obj
            ((a.app ⟨op T⟩).toFunctor.obj y)).obj.act
        letI := ((𝟭 ↑(R.fullsubcategory.obj ⟨op T⟩)).obj
          ((a.app ⟨op T⟩).toFunctor.obj y)).obj.act
        IsModHom G α.hom.hom.u := α.hom.hom.equivariant
    exact ⟨u, h1, h2, h3⟩

end HodgeAtoms.HilbertGraph
