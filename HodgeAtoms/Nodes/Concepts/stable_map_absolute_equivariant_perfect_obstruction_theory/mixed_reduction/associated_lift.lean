module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
import HodgeAtoms.Nodes.Concepts.scheme_stack_map_to_scheme_pullback_projections

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false in
local notation "pt[" f "," V "," x "]" => (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)).obj x

/-- A compatible pair of maps to the associated-bundle cover determines a
map to the action diagram with prescribed group and target components. -/
theorem associatedTargetOverlapLift {S : Scheme.{0}} {G U X B : Over S}
    [GrpObj G] [ModObj G U] [ModObj G X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[G,U] γ[G,X] π Y cover)
    {D : StackInGroupoids.{0}} :
    let P := U ⊗ X
    let A := G ⊗ P
    let R := schemeStack A.left
    let M : StackOver S := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    let W := (groupSchemeActionProduct G M).X
    let a := schemeStackMap (snd G P).left
    let b := schemeStackMap (lift (G ◁ fst U X ≫ γ[G,U]) (G ◁ snd U X ≫ γ[G,X])).left
    let g := actFst (G := G) M.toBase
    let s := groupSchemeActionProjectionPseudofunctor G M
    ∀ (t : StackInGroupoids.Hom R W),
      t.vcomp g = schemeStackMap (fst G P).left →
      t.vcomp s = a.vcomp (schemeStackMap (snd U X).left) →
    ∀ (j k : StackInGroupoids.Hom D (schemeStack P.left)) (v : StackInGroupoids.Hom D W),
      v.vcomp s = j.vcomp (schemeStackMap (snd U X).left) →
      j.vcomp (schemeStackMap cover.left) = k.vcomp (schemeStackMap cover.left) →
      (∀ V (o : D.toSchPseudofunctor.obj V),
        ∃ (w : V.as.unop ⟶ S) (z : Over.mk w ⟶ G) (u : Over.mk w ⟶ U),
          (pt[v,V,o]).fst.down.as = z.left ∧
          (pt[j,V,o]).down.as ≫ (fst U X).left = u.left ∧
          (pt[k,V,o]).down.as ≫ (fst U X).left = (z • u).left) →
      ∃ r : StackInGroupoids.Hom D R, j = r.vcomp a ∧ k = r.vcomp b ∧ v = r.vcomp t := by
  intro P A R M W a b g s t hg hs j k v hv he hc
  let f : StackInGroupoids.Hom D (schemeStack G.left) := v.vcomp g
  have hw : f.vcomp (schemeStackMap G.hom) = j.vcomp (schemeStackMap P.hom) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro T o
    obtain ⟨w,z,u,hz,hu,-⟩ := hc ⟨op T⟩ o
    change (pt[v,⟨op T⟩,o]).fst.down.as ≫ G.hom = (pt[j,⟨op T⟩,o]).down.as ≫ (U ⊗ X).hom
    rw [hz, z.w, ← (fst U X).w, ← Category.assoc, hu, u.w]
  let r : StackInGroupoids.Hom D R := schemeStackMapToSchemePullback G.hom P.hom f j hw
  have proj := schemeStackMapToSchemePullbackProjections G.hom P.hom f j hw
  have hj : j = r.vcomp a := by
    apply strongTrans_eq_of_pt (P := yoneda.obj P.left)
    exact fun T o => (proj ⟨op T⟩ o).2.1.symm
  refine ⟨r, hj, ?_, ?_⟩
  · apply strongTrans_eq_of_pt (P := yoneda.obj P.left)
    intro T o
    let V := LocallyDiscrete.mk (op T)
    obtain ⟨w,z,u,hz,hu,hu'⟩ := hc V o
    let m : Over.mk w ⟶ G ⊗ P := Over.homMk (pt[r,V,o]).down.as (by
      rw [← (fst G P).w, ← Category.assoc]
      exact (congrArg (· ≫ G.hom) ((proj V o).1.trans hz)).trans z.w)
    have hm : m ≫ fst G P = z := Over.OverMorphism.ext ((proj V o).1.trans hz)
    have hn : (m ≫ snd G P) ≫ fst U X = u := Over.OverMorphism.ext
      ((congrArg (· ≫ (fst U X).left) (proj V o).2.1).trans hu)
    obtain ⟨hp,hi⟩ := (isAlgebraicAssociatedBundle_iff ..).mp h
    let d := lift (G ◁ fst U X ≫ γ[G,U]) (G ◁ snd U X ≫ γ[G,X])
    change (pt[k,V,o]).down.as = (m ≫ d).left
    let n : Over.mk w ⟶ P := Over.homMk (pt[k,V,o]).down.as (by
      change _ ≫ (U ⊗ X).hom = _
      rw [← (fst U X).w, ← Category.assoc, hu', Over.w])
    suffices n = m ≫ d from congrArg Over.Hom.left this
    apply hp.hom_ext
    · have h₁ : (pt[j,V,o]).down.as ≫ cover.left = (pt[k,V,o]).down.as ≫ cover.left :=
        congrArg (fun l : StackInGroupoids.Hom D (schemeStack Y.left) => (pt[l,V,o]).down.as) he
      have h₂ : (m ≫ d) ≫ cover = (m ≫ snd G P) ≫ cover := by rw [Category.assoc, hi, Category.assoc]
      apply Over.OverMorphism.ext
      exact h₁.symm.trans (((congrArg (· ≫ cover.left) (proj V o).2.1).symm).trans
        (congrArg Over.Hom.left h₂.symm))
    · have h₁ : m ≫ (G ◁ fst U X) = lift z u := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, hm, lift_fst]
        · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, hn, lift_snd]
      have h₂ : (m ≫ d) ≫ fst U X = z • u := by
        dsimp only [d]
        rw [Category.assoc, lift_fst, ← Category.assoc, h₁]
        rfl
      exact Over.OverMorphism.ext <| hu'.trans (congrArg Over.Hom.left h₂.symm)
  · apply equivariantLinearization_hbq_action_product_hom_ext (G := G) (X := M.X) (toBase := M.toBase)
    · rw [strongTrans_vcomp_assoc, hg]
      apply strongTrans_eq_of_pt (P := yoneda.obj G.left)
      exact fun T o => (proj ⟨op T⟩ o).1.symm
    · rw [strongTrans_vcomp_assoc, hs, ← strongTrans_vcomp_assoc, ← hj, hv]

end HodgeAtoms
