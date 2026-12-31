module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.diagonal
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.linear
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.torsor

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

local notation "A(" S "," n ")" => Over.mk (AffineSpace (ULift (Fin n)) S ↘ S)

set_option backward.isDefEq.respectTransparency false in
/-- The free locus of the product representation over the associated bundle
is an open torsor for the diagonal action. -/
theorem roofProductOpenTorsor {S : Scheme.{u}} {G U V B : Over S}
    [GrpObj G] [ModObj G U] [ModObj G V]
    {π : U ⟶ B} [IsFppfGTorsor (G := G) π]
    {Y : Over B.left} {cover : U ⊗ V ⟶ (Over.map B.hom).obj Y}
    (hY : IsAlgebraicAssociatedBundle γ[G,U] γ[G,V] π Y cover)
    {m n : ℕ} [a : ModObj G A(S,m)] [b : ModObj G A(S,n)]
    (ha : EdidinGrahamLinearAction S G m a) (hb : EdidinGrahamLinearAction S G n b)
    (i : U ⟶ A(S,m)) (j : V ⟶ A(S,n)) [IsModHom G i] [IsModHom G j]
    [IsOpenImmersion i.left] [IsOpenImmersion j.left] :
    ∃ (c : ModObj G A(S,m+n)) (d : ModObj G (U ⊗ V)) (ε : U ⊗ V ⟶ A(S,m+n)),
      letI := c
      letI := d
      EdidinGrahamLinearAction S G (m+n) c ∧
      d.smul = lift (G ◁ fst U V ≫ γ[G,U]) (G ◁ snd U V ≫ γ[G,V]) ∧
      IsFppfGTorsor (G := G) cover ∧ IsModHom G ε ∧ IsOpenImmersion ε.left ∧
      ∃ e : A(S,m) ⊗ A(S,n) ≅ A(S,m+n), ε = (i ⊗ₘ j) ≫ e.hom := by
  obtain ⟨e,c,hl,he⟩ := edidinGrahamLinearAction_product ha hb
  obtain ⟨d,hd⟩ := exists_modObj_product G U V
  let := c
  let := d
  let X := A(S,m)
  let Z := A(S,n)
  let r := lift (G ◁ fst X Z ≫ a.smul) (G ◁ snd X Z ≫ b.smul)
  have hr : d.smul ≫ (i ⊗ₘ j) = G ◁ (i ⊗ₘ j) ≫ r := by
    have hi : γ[G,U] ≫ i = G ◁ i ≫ a.smul := IsModHom.smul_hom (A := G) (f := i)
    have hj : γ[G,V] ≫ j = G ◁ j ≫ b.smul := IsModHom.smul_hom (A := G) (f := j)
    dsimp only [r]
    apply CartesianMonoidalCategory.hom_ext
    · rw [hd, Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, hi,
        Category.assoc (G ◁ (i ⊗ₘ j)), lift_fst, ← whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc G (i ⊗ₘ j), tensorHom_fst]
    · rw [hd, Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc, hj,
        Category.assoc (G ◁ (i ⊗ₘ j)), lift_snd, ← whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc G (i ⊗ₘ j), tensorHom_snd]
  refine ⟨c,d,(i ⊗ₘ j) ≫ e.hom,hl,hd,isFppfGTorsor_associatedBundle hY hd,?_,?_,e,rfl⟩
  · constructor
    change d.smul ≫ (i ⊗ₘ j) ≫ e.hom = G ◁ ((i ⊗ₘ j) ≫ e.hom) ≫ c.smul
    rw [← Category.assoc, hr, Category.assoc, whiskerLeft_comp, Category.assoc, he]
  · have : IsOpenImmersion (i ⊗ₘ j).left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @IsOpenImmersion) ‹IsOpenImmersion i.left›
        ‹IsOpenImmersion j.left› i.w.symm j.w.symm
    rw [Over.comp_left]
    infer_instance

end HodgeAtoms.Stack
