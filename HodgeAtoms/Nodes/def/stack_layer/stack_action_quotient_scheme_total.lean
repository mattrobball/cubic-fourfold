module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck QuotientStack

variable {S : Scheme.{u}} (G : Grp (Over S)) (P : Over S) [ModObj G.X P]

/-- The map on total spaces of a torsor is the fibre map followed by the pullback
projection. -/
theorem torsorTotalSpace_map_hom
    {x y : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))} (k : x ⟶ y) :
    ((torsorTotalSpace G).map k).hom = k.fiber.u ≫ pullback.fst y.fiber.π k.base := rfl

/-- Pullback of equivariant maps along an equivariant map, as the map of the
equivariant-maps functor on the opposite arrow. -/
theorem coherentEquivariantMapsFunctor_map_op_obj
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) {Q R : Mod (Over S) G.X} (m : Q ⟶ R)
    (f : CoherentEquivariantMaps G A R) :
    ((coherentEquivariantMapsFunctor G A).map (op m)).toFunctor.obj f =
      (coherentEquivariantMapsPrecomp G A m).obj f := rfl

/-- The unique morphism from an object of `Over S` to the terminal object. -/
private def toTerminalOverHom (T : Over S) : T ⟶ Over.mk (𝟙 S) :=
  Over.homMk T.hom (Category.comp_id _)

/-- An object of `[P/G]` over `T`, with its map to `P` forgotten to the terminal
object: an object of `[Point/G]` over `T` with the same torsor. -/
private def forgetEpsQuotientObj {T : Over S} (q : QuotientStackObj G.X P T) :
    QuotientStackObj G.X (Over.mk (𝟙 S)) T where
  E := q.E
  π := q.π
  act := q.act
  isTorsor := q.isTorsor
  eps := q.π ≫ toTerminalOverHom T
  isEquivariant := ⟨Over.mkIdTerminal.hom_ext _ _⟩

/-- The underlying map of a composition of quotient-stack morphisms. -/
private lemma quotientStackHom_comp_u {T : Over S} {a b c : QuotientStackObj G.X P T}
    (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).u = f.u ≫ g.u := rfl

/-- The underlying map of an identity transport in the quotient-stack category. -/
private lemma quotientStackHom_eqToHom_u {T : Over S} {a b : QuotientStackObj G.X P T} (h : a = b) :
    (eqToHom h).u = eqToHom (congrArg QuotientStackObj.E h) := by
  cases h; rfl

/-- Two fibre morphisms over equal base arrows with equal underlying maps are equal
up to the transport along the base equality. -/
private lemma quotientStackHom_eq_of_u_heq {U T : Over S} {x : QuotientStackObj G.X P U}
    {y : QuotientStackObj G.X P T} {b₁ b₂ : U ⟶ T} (h : b₁ = b₂)
    {u₁ : x ⟶ pullbackObj b₁ y} {u₂ : x ⟶ pullbackObj b₂ y} (hu : u₁.u ≍ u₂.u) :
    u₁ = u₂ ≫ eqToHom (congrArg (fun t => pullbackObj t y) h.symm) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact QuotientStackHom.ext (eq_of_heq hu)

/-- Forgetting the map to `P`: the functor from the total category of `[P/G]` to the
total category of `[Point/G]` over the identity of `Over S`. -/
def schemeQuotientTorsorForget :
    (quotientSlice G.X P).CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck where
  obj x := ⟨x.base, forgetEpsQuotientObj G P x.fiber⟩
  map f := ⟨f.base, { u := f.fiber.u
                      overT := f.fiber.overT
                      isIso := f.fiber.isIso
                      equivariant := f.fiber.equivariant
                      commutes := Over.mkIdTerminal.hom_ext _ _ }⟩
  map_id x := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    apply QuotientStackHom.ext
    dsimp only
    simp only [eqToHom_refl]
    apply (cancel_mono (pullback.fst x.fiber.π (𝟙 x.base))).mp
    have h1 : QuotientStackHom.u (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 x)) ≫
        pullback.fst x.fiber.π (𝟙 x.base) = 𝟙 x.fiber.E :=
      congrArg QuotientStackHom.u ((pullbackIdIso x.base).app x.fiber).inv_hom_id
    have h2 : QuotientStackHom.u (Pseudofunctor.CoGrothendieck.Hom.fiber
        (𝟙 (⟨x.base, forgetEpsQuotientObj G P x.fiber⟩ :
          (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck))) ≫
        pullback.fst x.fiber.π (𝟙 x.base) = 𝟙 x.fiber.E :=
      congrArg QuotientStackHom.u
        ((pullbackIdIso x.base).app (forgetEpsQuotientObj G P x.fiber)).inv_hom_id
    change QuotientStackHom.u (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 x)) ≫
        pullback.fst x.fiber.π (𝟙 x.base) =
      QuotientStackHom.u (Pseudofunctor.CoGrothendieck.Hom.fiber
        (𝟙 (⟨x.base, forgetEpsQuotientObj G P x.fiber⟩ :
          (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck))) ≫ 𝟙 _ ≫
        pullback.fst x.fiber.π (𝟙 x.base)
    rw [h1]
    erw [Category.id_comp, h2]
  map_comp {x y z} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    apply QuotientStackHom.ext
    dsimp only
    simp only [eqToHom_refl]
    exact Eq.refl _

/-- The scheme `P` as a scheme with `G`-action. -/
private abbrev schemePMod : Mod (Over S) G.X := { X := P, mod := inferInstance }

/-- The construction of coherent equivariant maps from equivariant scheme maps,
from the equivariant-maps specification. -/
private noncomputable def schemeMkEq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    ∀ {Q : Mod (Over S) G.X}, (Q ⟶ schemePMod G P) → CoherentEquivariantMaps G A Q :=
  (schemeAction_equivariantMaps_spec G P A hA).choose

/-- Evaluation of coherent equivariant maps at the tautological point, from the
equivariant-maps specification. -/
private noncomputable def schemeEv {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    ∀ {Q : Mod (Over S) G.X}, CoherentEquivariantMaps G A Q → (Q ⟶ schemePMod G P) :=
  (Classical.choose_spec (schemeAction_equivariantMaps_spec G P A hA)).choose

/-- The five properties of the equivariant-maps correspondence. -/
private theorem schemeSpecProps {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (∀ {Q : Mod (Over S) G.X} (a : Q ⟶ schemePMod G P), schemeEv G P A hA (schemeMkEq G P A hA a) = a) ∧
    (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, (f₁ ⟶ f₂) →
      schemeEv G P A hA f₁ = schemeEv G P A hA f₂) ∧
    (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q},
      schemeEv G P A hA f₁ = schemeEv G P A hA f₂ → f₁ = f₂) ∧
    (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}, Subsingleton (f₁ ⟶ f₂)) ∧
    (∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
      schemeEv G P A hA ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ schemeEv G P A hA f) :=
  Classical.choose_spec (Classical.choose_spec (schemeAction_equivariantMaps_spec G P A hA))

/-- Evaluating the equivariant map constructed from a scheme map recovers it. -/
private theorem schemeEv_mkEq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {Q : Mod (Over S) G.X} (a : Q ⟶ schemePMod G P) :
    schemeEv G P A hA (schemeMkEq G P A hA a) = a :=
  (schemeSpecProps G P A hA).1 a

/-- A morphism of coherent equivariant maps induces equality of evaluations. -/
private theorem schemeEv_eq_of_hom {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q} (α : f₁ ⟶ f₂) :
    schemeEv G P A hA f₁ = schemeEv G P A hA f₂ :=
  (schemeSpecProps G P A hA).2.1 α

/-- Coherent equivariant maps with equal evaluations are equal. -/
private theorem schemeEq_of_ev_eq {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q}
    (h : schemeEv G P A hA f₁ = schemeEv G P A hA f₂) : f₁ = f₂ :=
  (schemeSpecProps G P A hA).2.2.1 h

/-- Hom-sets of coherent equivariant maps into a scheme action are subsingletons. -/
private theorem schemeHom_subsingleton {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q} : Subsingleton (f₁ ⟶ f₂) :=
  (schemeSpecProps G P A hA).2.2.2.1

/-- Evaluation respects precomposition. -/
private theorem schemeEv_precomp {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂) :
    schemeEv G P A hA ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ schemeEv G P A hA f :=
  (schemeSpecProps G P A hA).2.2.2.2 m f

/-- The lift data for the functor from the scheme quotient total category to the
stack-action quotient total category. -/
private noncomputable def schemeQuotientLiftData {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      (schemeQuotientTorsorForget G P) where
  pt d := schemeMkEq G P A hA { hom := d.fiber.eps, isModHom := d.fiber.isEquivariant }
  hom {a b} f := eqToHom (schemeEq_of_ev_eq G P A hA (by
    rw [schemeEv_mkEq, Functor.comp_map, Functor.op_map]
    erw [coherentEquivariantMapsFunctor_map_op_obj, schemeEv_precomp, schemeEv_mkEq]
    apply Mod.Hom.ext
    change a.fiber.eps =
      ((torsorTotalSpace G).map ((schemeQuotientTorsorForget G P).map f)).hom ≫ b.fiber.eps
    erw [torsorTotalSpace_map_hom]
    exact f.fiber.commutes.symm))
  id_obj a := by
    erw [CategoryTheory.Functor.map_id] <;> rfl
  hom_id a := (schemeHom_subsingleton G P A hA).elim _ _
  comp_obj {a b c} f g := by
    rw [Functor.map_comp, op_comp, Functor.map_comp] <;> rfl
  hom_comp {a b c} f g := (schemeHom_subsingleton G P A hA).elim _ _

/-- The categories of coherent equivariant maps to a scheme action are groupoids. -/
private theorem schemeEquivariantMaps_isGroupoid {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (Q : Mod (Over S) G.X) : IsGroupoid (CoherentEquivariantMaps G A Q) where
  all_isIso f := ⟨eqToHom (schemeEq_of_ev_eq G P A hA (schemeEv_eq_of_hom G P A hA f)).symm,
    (schemeHom_subsingleton G P A hA).elim _ _, (schemeHom_subsingleton G P A hA).elim _ _⟩

/-- An arrow between values of the comparison functor comes from an arrow of the scheme
quotient. -/
private theorem schemeQuotientLiftData_full
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (schemeQuotientLiftData G P A hA).functor.Full := by
  refine ⟨fun {a b} g => ?_⟩
  obtain ⟨m, ξ, -, hm⟩ := (schemeQuotientLiftData G P A hA).exists_map_eq_iff g
  have h : schemeEv G P A hA ((schemeQuotientLiftData G P A hA).pt a) =
      schemeEv G P A hA ((coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map m)).obj
        ((schemeQuotientLiftData G P A hA).pt b)) := schemeEv_eq_of_hom G P A hA ξ
  have h₁ := (((schemeEv_mkEq G P A hA _).symm.trans h).trans
    (schemeEv_precomp G P A hA _ _)).trans (congrArg _ (schemeEv_mkEq G P A hA _))
  have h₂ : a.fiber.eps = (m.fiber.u ≫ pullback.fst b.fiber.π m.base) ≫ b.fiber.eps :=
    congrArg Mod.Hom.hom h₁
  exact ⟨⟨m.base, { u := m.fiber.u
                    overT := m.fiber.overT
                    isIso := m.fiber.isIso
                    equivariant := m.fiber.equivariant
                    commutes := (Category.assoc _ _ _).symm.trans h₂.symm }⟩,
    (hm _).2 ⟨rfl, (schemeHom_subsingleton G P A hA).elim _ _⟩⟩

/-- A torsor object of the one-point quotient does not depend on its map to the point. -/
private theorem quotientStackObj_eps_irrel {T : Over S}
    (q : QuotientStackObj G.X (Over.mk (𝟙 S)) T) (eps : q.E ⟶ Over.mk (𝟙 S))
    (h : letI := q.act; IsModHom G.X eps) :
    ({ E := q.E, π := q.π, act := q.act, isTorsor := q.isTorsor, eps := eps,
       isEquivariant := h } : QuotientStackObj G.X (Over.mk (𝟙 S)) T) = q := by
  obtain rfl := Over.mkIdTerminal.hom_ext eps q.eps
  rfl

/-- Every torsor with a coherent equivariant map to the scheme comes from the scheme quotient. -/
private theorem schemeQuotientLiftData_essSurj
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (schemeQuotientLiftData G P A hA).functor.EssSurj := by
  refine ⟨fun t => ?_⟩
  let e := schemeEv G P A hA (Q := (torsorTotalSpace G).obj t.base) t.fiber
  let a : (quotientSlice G.X P).CoGrothendieck :=
    ⟨t.base.base, { E := t.base.fiber.E
                    π := t.base.fiber.π
                    act := t.base.fiber.act
                    isTorsor := t.base.fiber.isTorsor
                    eps := e.hom
                    isEquivariant := e.isModHom }⟩
  have hβ : (schemeQuotientTorsorForget G P).obj a = t.base :=
    congrArg (fun r => (⟨t.base.base, r⟩ :
      Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))))
      (quotientStackObj_eps_irrel G t.base.fiber _ _)
  have h : schemeEv G P A hA ((coherentEquivariantMapsPrecomp G A
      ((torsorTotalSpace G).map (eqToHom hβ))).obj t.fiber) =
        schemeEv G P A hA ((schemeQuotientLiftData G P A hA).pt a) :=
    ((schemeEv_precomp G P A hA _ _).trans
      ((congrArg (· ≫ e) (eqToHom_map (torsorTotalSpace G) hβ)).trans (Category.id_comp e))).trans
      (schemeEv_mkEq G P A hA _).symm
  obtain ⟨k, -⟩ := (schemeQuotientLiftData G P A hA).exists_iso
    (fun c => schemeEquivariantMaps_isGroupoid G P A hA _) t (eqToIso hβ.symm)
    (eqToHom (schemeEq_of_ev_eq G P A hA h))
  exact ⟨a, ⟨k.symm⟩⟩

/-- The functor from the scheme quotient total category to the stack-action
quotient total category is an equivalence. -/
private theorem schemeQuotientLiftData_functor_isEquivalence
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (schemeQuotientLiftData G P A hA).functor.IsEquivalence := by
  refine ⟨⟨?_⟩, schemeQuotientLiftData_full G P A hA, schemeQuotientLiftData_essSurj G P A hA⟩
  intro a b p q hpq
  have hβ : (schemeQuotientTorsorForget G P).map p =
      (schemeQuotientTorsorForget G P).map q := by
    rw [← StrictLiftData.functor_forget (schemeQuotientLiftData G P A hA)]
    exact congrArg (fun f : (schemeQuotientLiftData G P A hA).functor.obj a ⟶
      (schemeQuotientLiftData G P A hA).functor.obj b =>
      Pseudofunctor.CoGrothendieck.Hom.base f) hpq
  have hβ' : p.base = q.base :=
    congrArg (fun f : (schemeQuotientTorsorForget G P).obj a ⟶
      (schemeQuotientTorsorForget G P).obj b =>
      Pseudofunctor.CoGrothendieck.Hom.base f) hβ
  have hu : p.fiber.u ≍ q.fiber.u := by
    have hu' : ((schemeQuotientTorsorForget G P).map p).fiber.u ≍
        ((schemeQuotientTorsorForget G P).map q).fiber.u := hβ ▸ HEq.refl _
    exact hu'
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hβ' ?_
  exact quotientStackHom_eq_of_u_heq G P hβ' hu

/-- The forgetful functor lies over the identity. -/
private lemma schemeQuotientTorsorForget_forget :
    (schemeQuotientTorsorForget G P) ⋙
        Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))) =
      Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X P) := by
  refine CategoryTheory.Functor.hext (fun x => Eq.refl _) (fun x y f => ?_)
  exact HEq.refl _

/-- The total category of the scheme quotient `[P/G]` is equivalent over `Over S`
to the total category of the stack-action quotient. -/
theorem schemeQuotientTotalEquivalence {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    ∃ e : (quotientSlice G.X P).CoGrothendieck ≌ StackActionQuotientTotal G A,
      e.functor ⋙ stackActionQuotientProjection G A =
        Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X P) := by
  haveI : (schemeQuotientLiftData G P A hA).functor.IsEquivalence :=
    schemeQuotientLiftData_functor_isEquivalence G P A hA
  refine ⟨(schemeQuotientLiftData G P A hA).functor.asEquivalence, ?_⟩
  show (schemeQuotientLiftData G P A hA).functor ⋙ stackActionQuotientProjection G A = _
  have h2 : stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor
        ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)) ⋙
      Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))) :=
    Eq.refl _
  rw [h2, ← CategoryTheory.Functor.assoc, StrictLiftData.functor_forget]
  exact schemeQuotientTorsorForget_forget G P

end HodgeAtoms.Stack
