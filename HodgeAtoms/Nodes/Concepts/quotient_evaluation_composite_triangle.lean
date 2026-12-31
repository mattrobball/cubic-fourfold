module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_action_section_restriction_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
import Mathlib.Data.Fintype.Order
import HodgeAtoms.Nodes.Concepts.quotient_fibre_modification_composition
import HodgeAtoms.Nodes.Concepts.scheme_action_section_restriction_composition

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] torsorTotalSpace schemeActionLabelsMap

private theorem precomp_fiberInclusion_naturality {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {Q R : Mod (Over S) G.X} (v : Q ⟶ R)
    {f : CoherentEquivariantMaps G A Q} {g : CoherentEquivariantMaps G A R}
    (α : f ⟶ (coherentEquivariantMapsPrecomp G A v).obj g)
    {k l' : SchemeActionLabels G Q} (δm : k ⟶ l') :
    f.val.map δm ≫ (Functor.Fiber.fiberInclusion.map α).app l' =
      (Functor.Fiber.fiberInclusion.map α).app k ≫
        g.val.map ((schemeActionLabelsMap G v).map δm) :=
  (Functor.Fiber.fiberInclusion.map α).naturality δm

private theorem qect_paste {D E : Type*} [Category* D] [Category* E] (H : D ⥤ E)
    {d₀' d₀ d₁ d₂ : D} {k l y₁ : E}
    (j : H.obj d₀' ⟶ k) (r : k ⟶ l) (a : l ⟶ y₁) (yδ : k ⟶ y₁) (a' : k ⟶ H.obj d₀)
    (α : y₁ ⟶ H.obj d₁) (δn : d₀' ⟶ d₀) (uδ : d₀ ⟶ d₁) (δc : d₀' ⟶ d₂) (h : d₁ = d₂)
    (d : l ⟶ H.obj d₂) (hb : d = a ≫ α ≫ eqToHom (congrArg H.obj h))
    (hr : r ≫ a = yδ) (hj : j ≫ a' = H.map δn) (hs : yδ ≫ α = a' ≫ H.map uδ)
    (hij : δn ≫ uδ ≫ eqToHom h = δc) : (j ≫ r) ≫ d = H.map δc := by
  subst h
  subst hij
  subst hb
  have e : (j ≫ r) ≫ a ≫ α = H.map δn ≫ H.map uδ := by
    rw [Category.assoc, ← Category.assoc r, hr, hs, ← Category.assoc, hj]
  simpa only [eqToHom_refl, Category.comp_id, H.map_comp] using e

private theorem qect_generic {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {Q R T : Mod (Over S) G.X} (u : Q ⟶ R) (v : R ⟶ T) (w : Q ⟶ T) (hw : w = u ≫ v)
    {f : CoherentEquivariantMaps G A Q} {g : CoherentEquivariantMaps G A R}
    {h : CoherentEquivariantMaps G A T}
    (α : f ⟶ (coherentEquivariantMapsPrecomp G A u).obj g)
    (β : g ⟶ (coherentEquivariantMapsPrecomp G A v).obj h)
    (cf : f ⟶ (coherentEquivariantMapsPrecomp G A w).obj h)
    (he : ∀ l : SchemeActionLabels G Q, (schemeActionLabelsMap G v).obj
      ((schemeActionLabelsMap G u).obj l) = (schemeActionLabelsMap G w).obj l)
    (hcf : ∀ l : SchemeActionLabels G Q, (Functor.Fiber.fiberInclusion.map cf).app l =
      (Functor.Fiber.fiberInclusion.map α).app l ≫
        (Functor.Fiber.fiberInclusion.map β).app ((schemeActionLabelsMap G u).obj l) ≫
        eqToHom (congrArg h.val.obj (he l)))
    {U V W : Over S} (b : U ⟶ V) (c : V ⟶ W)
    (s : U ⟶ Q.X) (t : V ⟶ R.X) (p : W ⟶ T.X)
    (hm : b ≫ t = s ≫ u.hom) (hn : c ≫ p = t ≫ v.hom) (hc : (b ≫ c) ≫ p = s ≫ w.hom) :
    let B := (yonedaGrp.obj G).singleObjSection.toFunctor
    let l : SchemeActionLabels G Q := ⟨B.obj (op U), ⟨⟨s⟩⟩⟩
    let k : SchemeActionLabels G R := ⟨B.obj (op V), ⟨⟨t⟩⟩⟩
    let o : SchemeActionLabels G T := ⟨B.obj (op W), ⟨⟨p⟩⟩⟩
    ∀ (r : g.val.obj k ⟶ f.val.obj l) (j : h.val.obj o ⟶ g.val.obj k),
      r ≫ (Functor.Fiber.fiberInclusion.map α).app l =
        g.val.map (schemeActionSectionRestrictionArrow G u b s t hm).val →
      j ≫ (Functor.Fiber.fiberInclusion.map β).app k =
        h.val.map (schemeActionSectionRestrictionArrow G v c t p hn).val →
      (j ≫ r) ≫ (Functor.Fiber.fiberInclusion.map cf).app l =
        h.val.map (schemeActionSectionRestrictionArrow G w (b ≫ c) s p hc).val := by
  intro B l k o r j hr hj
  exact qect_paste h.val j r _ _ _ _ _ _ _ (he l) _ (hcf l) hr hj
    (precomp_fiberInclusion_naturality G A v β _)
    (schemeActionSectionRestrictionComposition G u v hw b c s t p hm hn)

private theorem qect_step_h {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x y z : StackActionQuotientTotal G A} (m : x ⟶ y) (n : y ⟶ z)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base)) :
    (schemeActionLabelsMap G ((torsorTotalSpace G).map n.base)).obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l) =
    (schemeActionLabelsMap G ((torsorTotalSpace G).map (m.base ≫ n.base))).obj l := by
  let L := schemeActionLabelCategories G
  have hw := (torsorTotalSpace G).map_comp m.base n.base
  have law : L.map ((torsorTotalSpace G).map (m.base ≫ n.base)) =
      L.map ((torsorTotalSpace G).map m.base) ≫ L.map ((torsorTotalSpace G).map n.base) :=
    (congrArg L.map hw).trans (L.map_comp _ _)
  exact congrArg (fun f : L.obj ((torsorTotalSpace G).obj x.base) ⟶
    L.obj ((torsorTotalSpace G).obj z.base) => f.toFunctor.obj l) law.symm

/-- Composition of triangles for arbitrary arrows between evaluated points,
without assuming that the fibres are groupoids. -/
@[blueprint "quotient_evaluation_composite_triangle"]
theorem quotientEvaluationCompositeTriangle {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x y z : StackActionQuotientTotal G A} (m : x ⟶ y) (n : y ⟶ z)
    {U V W : Over S} (b : U ⟶ V) (c : V ⟶ W) :
    let u := (torsorTotalSpace G).map m.base
    let v := (torsorTotalSpace G).map n.base
    let w := (torsorTotalSpace G).map (m.base ≫ n.base)
    ∀ (s : U ⟶ ((torsorTotalSpace G).obj x.base).X) (t : V ⟶ ((torsorTotalSpace G).obj y.base).X)
      (p : W ⟶ ((torsorTotalSpace G).obj z.base).X)
      (hm : b ≫ t = s ≫ u.hom) (hn : c ≫ p = t ≫ v.hom),
      let hc : (b ≫ c) ≫ p = s ≫ w.hom := by
        have hw : w = u ≫ v := (torsorTotalSpace G).map_comp m.base n.base
        rw [hw, Category.assoc, hn, ← Category.assoc, hm, Category.assoc]
        rfl
      let B := (yonedaGrp.obj G).singleObjSection.toFunctor
      let l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base) := ⟨B.obj (op U), ⟨⟨s⟩⟩⟩
      let k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base) := ⟨B.obj (op V), ⟨⟨t⟩⟩⟩
      let o : SchemeActionLabels G ((torsorTotalSpace G).obj z.base) := ⟨B.obj (op W), ⟨⟨p⟩⟩⟩
      let a := (Functor.Fiber.fiberInclusion.map m.fiber).app l
      let a' := (Functor.Fiber.fiberInclusion.map n.fiber).app k
      let d := (Functor.Fiber.fiberInclusion.map (Pseudofunctor.CoGrothendieck.Hom.fiber (m ≫ n))).app l
      let δm := (schemeActionSectionRestrictionArrow G u b s t hm).val
      let δn := (schemeActionSectionRestrictionArrow G v c t p hn).val
      let δc := (schemeActionSectionRestrictionArrow G w (b ≫ c) s p hc).val
      ∀ (r : y.fiber.val.obj k ⟶ x.fiber.val.obj l) (j : z.fiber.val.obj o ⟶ y.fiber.val.obj k),
        r ≫ a = y.fiber.val.map δm → j ≫ a' = z.fiber.val.map δn →
        (j ≫ r) ≫ d = z.fiber.val.map δc := by
  intro u v w s t p hm hn hc B l k o a a' d δm δn δc r j hr hj
  exact qect_generic G A u v w ((torsorTotalSpace G).map_comp m.base n.base)
    m.fiber n.fiber (Pseudofunctor.CoGrothendieck.Hom.fiber (m ≫ n)) (qect_step_h G A m n)
    (fun l => quotientFibreModificationComposition G A m n l) b c s t p hm hn hc r j hr hj

end HodgeAtoms.Stack
