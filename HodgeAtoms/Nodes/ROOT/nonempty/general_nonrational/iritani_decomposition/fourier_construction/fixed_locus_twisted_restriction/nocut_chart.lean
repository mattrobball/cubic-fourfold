module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_lift
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The comparison on the ordering chart is determined by the same group
point and agreement over the faithful prestable morphism. -/
theorem bigJFixed_nocut_chart {S : Scheme.{0}} (T : Over S) (M : StackOver S)
    {W U : StackInGroupoids.{0}} (t : S ⟶ T.left) :
    let X := M.X
    let Z := (groupSchemeActionProduct T M).X
    let p := groupSchemeActionProjectionPseudofunctor T M
    ∀ (a : StackInGroupoids.Hom Z X) (j : StackInGroupoids.Hom W Z)
    (τ : StackInGroupoids.Hom W X) (ep : Cell(W,X;j.vcomp p,τ)) (ea : Cell(W,X;j.vcomp a,τ))
    (w : StackInGroupoids.Hom U W) (k : StackInGroupoids.Hom U Z)
    (r : StackInGroupoids.Hom U X) (c : Cell(U,X;w.vcomp τ,r))
    (jp : Cell(U,X;k.vcomp p,r)) (ja : Cell(U,X;k.vcomp a,r))
    {B : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X B)
    (_hg : ∀ T, (g.app T).toFunctor.Faithful)
    (path : Cell(Z,B;p.vcomp g,a.vcomp g))
    (_hj : (Pseudofunctor.StrongTrans.associator j p g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ep g).hom =
      j ◁ path.hom ≫ (Pseudofunctor.StrongTrans.associator j a g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ea g).hom)
    (_hk : (Pseudofunctor.StrongTrans.associator k p g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) jp g).hom =
      k ◁ path.hom ≫ (Pseudofunctor.StrongTrans.associator k a g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ja g).hom)
    (_hj₁ : j.vcomp (actFst (G := T) M.toBase) = (τ.vcomp M.toBase).vcomp (schemeStackMap t))
    (_hk₁ : k.vcomp (actFst (G := T) M.toBase) = (r.vcomp M.toBase).vcomp (schemeStackMap t)),
    ∃ α : Cell(U,Z;k,w.vcomp j),
    jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c ∧
    ja = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ c := by
  intro X Z p a j τ ep ea w k r c jp ja B g hg path hj hk hj₁ hk₁
  have he : (w.vcomp τ).vcomp M.toBase = r.vcomp M.toBase := hom_schemeStack_eq_of_iso (X := U) (S := S)
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c M.toBase)
  have hh : k.vcomp (actFst (G := T) M.toBase) =
      (w.vcomp j).vcomp (actFst (G := T) M.toBase) := by
    rw [hk₁, ← he]
    exact ((Category.assoc (obj := StackInGroupoids.{0}) w j (actFst (G := T) M.toBase)).trans
      ((congrArg (Pseudofunctor.StrongTrans.vcomp w) hj₁).trans
        ((Category.assoc (obj := StackInGroupoids.{0}) w (τ.vcomp M.toBase) (schemeStackMap t)).symm.trans
          (congrArg (fun z => Pseudofunctor.StrongTrans.vcomp z (schemeStackMap t))
            (Category.assoc (obj := StackInGroupoids.{0}) w τ M.toBase).symm)))).symm
  obtain ⟨α,hp⟩ := bigJFixed_projection_lift T M (U := U) (W := W) w k j r τ c jp ep hh
  have ha := bigJFixed_action_compatibility (X := X) (Z := Z) (U := U) (W := W) (B := B) p a j τ ep ea w k r c α jp ja hp g hg path hj hk
  exact ⟨α,hp,ha⟩
end HodgeAtoms.Stack
