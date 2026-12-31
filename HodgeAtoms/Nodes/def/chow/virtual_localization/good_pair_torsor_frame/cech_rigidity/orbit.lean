module

public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_laws
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {S : Scheme.{0}} {G E B : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ B) [h : IsFppfGTorsor (G := G) π] {Z : StackInGroupoids.{0}}
    (z : StackInGroupoids.Hom Z (schemeStack B.left))

/-- On a principal overlap, the first object and the second torsor coordinate
determine the object up to isomorphism. -/
theorem torsor_overlap_iso :
    let q : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap π.left)) Z := TauCeti.Stack.twoFiberProduct.fst.{1,0} z (schemeStackMap π.left)
    let R := twoFibreProductStack q q
    ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x y : R.toSchPseudofunctor.obj V),
      x.fst = y.fst → x.snd.snd.down.as = y.snd.snd.down.as → Nonempty (x ≅ y) := by
  intro q R V x y hxy he
  let a := eqToIso hxy
  let b := x.iso.symm ≪≫ (q.app V).toFunctor.mapIso a ≪≫ y.iso
  have e : x.snd.snd = y.snd.snd := ULift.ext (Discrete.ext he)
  let c : x.snd ≅ y.snd :=
    CategoricalPullback.mkIso b (eqToIso e) (by
      exact Discrete.hom_eq (X := ((z.app V).toFunctor.obj x.snd.fst).down)
        (Y := (((schemeStackMap π.left).app V).toFunctor.obj y.snd.snd).down))
  refine ⟨CategoricalPullback.mkIso a c ?_⟩
  change (q.app V).toFunctor.map a.hom ≫ y.iso.hom = x.iso.hom ≫ b.hom
  simp [b]

include h in
/-- Translating a lift along the group defines a map to the overlap keeping the
first lift fixed. Its value on a test is computed by the torsor action. -/
theorem torsor_translate_overlap :
    let P := twoFibreProductStack z (schemeStackMap π.left)
    let q : StackInGroupoids.Hom P Z := TauCeti.Stack.twoFiberProduct.fst.{1,0} z (schemeStackMap π.left)
    let R := twoFibreProductStack q q
    ∀ (a : StackInGroupoids.Hom P (schemeStack E.left))
      (_ : a.vcomp (schemeStackMap π.left) = q.vcomp z),
    let t := a.vcomp (schemeStackMap E.hom)
    let W := (groupSchemeActionProduct G ⟨P, t⟩).X
    ∃ L : StackInGroupoids.Hom W R,
      ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.toSchPseudofunctor.obj V),
        ((L.app V).toFunctor.obj x).fst = x.snd ∧
        ∀ y : V.as.unop ⟶ (G ⊗ E).left, y ≫ (fst G E).left = x.fst.down.as →
          y ≫ (snd G E).left = ((a.app V).toFunctor.obj x.snd).down.as →
          ((L.app V).toFunctor.obj x).snd.snd.down.as = y ≫ γ[G,E].left := by
  intro P q R a ha t W
  let p : StackInGroupoids.Hom W P := groupSchemeActionProjectionPseudofunctor G ⟨P, t⟩
  let g : StackInGroupoids.Hom W (schemeStack G.left) := actFst (G := G) t
  have hg : g.vcomp (schemeStackMap G.hom) = (p.vcomp a).vcomp (schemeStackMap E.hom) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let pair : StackInGroupoids.Hom W (schemeStack (G ⊗ E).left) :=
    schemeStackMapToSchemePullback G.hom E.hom g (p.vcomp a) hg
  let e := pair.vcomp (schemeStackMap γ[G,E].left)
  have he : (p.vcomp q).vcomp z = e.vcomp (schemeStackMap π.left) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj B.left)
    intro V x
    have act : γ[G,E].left ≫ π.left = (snd G E).left ≫ π.left :=
      congrArg Over.Hom.left h.actOver
    change (((q.vcomp z).app _).toFunctor.obj x.snd).down.as =
      ((((pair.app _).toFunctor.obj x).down.as ≫ γ[G,E].left) ≫ π.left)
    rw [← ha, Category.assoc, act, ← Category.assoc]
    exact (congrArg (· ≫ π.left) (pullback.lift_snd _ _ _)).symm
  let p' : StackInGroupoids.Hom W P := TauCeti.Stack.twoFiberProduct.lift.{1,0}
    z (schemeStackMap π.left) (p.vcomp q) e (eqToIso he)
  have hp : p'.vcomp q = p.vcomp q := twoFiberProductLift_fst _ _ _ _ (eqToIso he)
  refine ⟨TauCeti.Stack.twoFiberProduct.lift.{1,0} q q p p' (eqToIso hp.symm), ?_⟩
  intro V x
  refine ⟨rfl, fun y hy hz => ?_⟩
  change ((pair.app V).toFunctor.obj x).down.as ≫ γ[G,E].left = _
  apply congrArg (· ≫ γ[G,E].left)
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans hy.symm
  · exact (pullback.lift_snd _ _ _).trans hz.symm

end HodgeAtoms
