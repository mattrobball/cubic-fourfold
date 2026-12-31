module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_lift
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false in
local notation "pt[" f "," V "," x "]" => (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)).obj x

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The three cells for restriction of an associated target marking follow
from the action and projection squares on curves and the torsor coordinates. -/
theorem associatedTargetOverlapOfCurves {S : Scheme.{0}} {G U X B : Over S}
    [GrpObj G] [ModObj G U] [ModObj G X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[G,U] γ[G,X] π Y cover)
    {D V Z H Q : StackInGroupoids.{0}} {C N : StackOver S}
    {actC : DmStackGroupAction (G := G) C.X C.toBase}
    {actN : DmStackGroupAction (G := G) N.X N.toBase}
    {actX : DmStackGroupAction (G := G) (schemeStack X.left) (schemeStackMap X.hom)}
    {p : StackInGroupoids.Hom C.X N.X} {F : StackInGroupoids.Hom C.X (schemeStack X.left)}
    (m : EquivariantDmStackMorphism C.X N.X C.toBase N.toBase p actC actN)
    (n : EquivariantDmStackMorphism C.X (schemeStack X.left) C.toBase (schemeStackMap X.hom) F actC actX)
    (i j : StackInGroupoids.Hom D V) (z : StackInGroupoids.Hom D (groupSchemeActionProduct G C).X)
    (k : StackInGroupoids.Hom V Z) (l : StackInGroupoids.Hom V C.X)
    (u : StackInGroupoids.Hom V Q) (r : StackInGroupoids.Hom D H)
    (a₀ b₀ : StackInGroupoids.Hom H Q)
    (d : StackInGroupoids.Hom H (groupSchemeActionProduct G N).X)
    (w : StackInGroupoids.Hom Q (schemeStack U.left))
    (ν : StackInGroupoids.Hom Z (schemeStack Y.left))
    (κ : StackInGroupoids.Hom V (schemeStack (U ⊗ X).left))
    (cq : Cell(V,schemeStack Y.left;k.vcomp ν,κ.vcomp (schemeStackMap cover.left)))
    (cp : Cell(V,schemeStack X.left;κ.vcomp (schemeStackMap (snd U X).left),l.vcomp F))
    (cu : Cell(V,schemeStack U.left;κ.vcomp (schemeStackMap (fst U X).left),u.vcomp w))
    (c : Cell(D,Z;i.vcomp k,j.vcomp k))
    (ci : Cell(D,Q;i.vcomp u,r.vcomp a₀)) (cj : Cell(D,Q;j.vcomp u,r.vcomp b₀))
    (ct : Cell(D,(groupSchemeActionProduct G N).X;z.vcomp m.onProduct,r.vcomp d))
    (c₀ : Cell(D,C.X;i.vcomp l,z.vcomp (groupSchemeActionProjectionPseudofunctor G C)))
    (coord : ∀ T (o : H.toSchPseudofunctor.obj T),
      ∃ (b : T.as.unop ⟶ S) (g : Over.mk b ⟶ G) (y : Over.mk b ⟶ U),
        (pt[d,T,o]).fst.down.as = g.left ∧
        (pt[a₀.vcomp w,T,o]).down.as = y.left ∧
        (pt[b₀.vcomp w,T,o]).down.as = (g • y).left) :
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
      Cell(R,schemeStack X.left;a.vcomp (schemeStackMap (snd U X).left),t.vcomp s) →
      ∃ r' : StackInGroupoids.Hom D R,
        i.vcomp κ = r'.vcomp a ∧ j.vcomp κ = r'.vcomp b ∧
        z.vcomp n.onProduct = r'.vcomp t := by
  intro P A R M W a b g s t hg hb
  refine associatedTargetOverlapLift (D := D) h t hg (hom_schemeStack_eq_of_iso hb).symm
    (i.vcomp κ) (j.vcomp κ) (z.vcomp n.onProduct) ?_ ?_ ?_
  · have he := hom_schemeStack_eq_of_iso
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₀ F)
    change (i.vcomp l).vcomp F = (z.vcomp (groupSchemeActionProjectionPseudofunctor G C)).vcomp F at he
    have hs : n.onProduct.vcomp s = (groupSchemeActionProjectionPseudofunctor G C).vcomp F :=
      n.onProduct_snd
    rw [strongTrans_vcomp_assoc, hs, ← strongTrans_vcomp_assoc, ← he,
      strongTrans_vcomp_assoc i κ, hom_schemeStack_eq_of_iso cp, strongTrans_vcomp_assoc]
  · have he := hom_schemeStack_eq_of_iso
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c ν)
    change (i.vcomp k).vcomp ν = (j.vcomp k).vcomp ν at he
    rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc j, ← hom_schemeStack_eq_of_iso cq,
      ← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc j, he]
  · intro T o
    obtain ⟨y,f,x,hf,hx,hy⟩ := coord T (pt[r,T,o])
    let gN := actFst (G := G) N.toBase
    have he : (z.vcomp n.onProduct).vcomp g = (r.vcomp d).vcomp gN := by
      have hn : n.onProduct.vcomp g = actFst (G := G) C.toBase := n.onProduct_fst
      have hm : m.onProduct.vcomp gN = actFst (G := G) C.toBase := m.onProduct_fst
      rw [strongTrans_vcomp_assoc, hn, ← hm, ← strongTrans_vcomp_assoc]
      exact hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ct gN)
    have aux (i' : StackInGroupoids.Hom D V) (a' : StackInGroupoids.Hom H Q)
        (e : Cell(D,Q;i'.vcomp u,r.vcomp a')) :
        (pt[i'.vcomp κ,T,o]).down.as ≫ (fst U X).left = (pt[a'.vcomp w,T,pt[r,T,o]]).down.as := by
      have h' : (i'.vcomp κ).vcomp (schemeStackMap (fst U X).left) = (r.vcomp a').vcomp w := by
        rw [strongTrans_vcomp_assoc, hom_schemeStack_eq_of_iso cu, ← strongTrans_vcomp_assoc]
        exact hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e w)
      exact congrArg (fun f : StackInGroupoids.Hom D (schemeStack U.left) => (pt[f,T,o]).down.as) h'
    exact ⟨y,f,x,(congrArg (fun l : StackInGroupoids.Hom D (schemeStack G.left) =>
      (pt[l,T,o]).down.as) he).trans hf, (aux i a₀ ci).trans hx, (aux j b₀ cj).trans hy⟩

end HodgeAtoms
