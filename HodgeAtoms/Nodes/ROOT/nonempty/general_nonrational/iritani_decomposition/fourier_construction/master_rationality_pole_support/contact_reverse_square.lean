module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_reverse_functor
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_reverse_square {S : Scheme.{0}}
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let Z := (Over.forget S).op.toPseudofunctor.comp V
    ∀ [h : ∀ u, IsGroupoid (Z.obj u)],
    let U := contact_reverse_functor Z ⋙ coGrothendieckPrecomp (Over.forget S) V
    let Q := coGrothendieckPrecomp (Over.forget S) V
    ∀ {x y : Z.CoGrothendieck} (m : x ⟶ y)
      {p q : Z.Grothendieck} (f : q ⟶ p)
      (i : (⟨op x.base,x.fiber⟩ : Z.Grothendieck) ⟶ p)
      (j : (⟨op y.base,y.fiber⟩ : Z.Grothendieck) ⟶ q)
      {a b : V.CoGrothendieck} (g : a ⟶ b)
      (r : Q.obj x ⟶ a) (s : Q.obj y ⟶ b),
      Q.map m ≫ s = r ≫ g →
      j ≫ f = (⟨m.base.op, inv m.fiber⟩ :
        (⟨op y.base,y.fiber⟩ : Z.Grothendieck) ⟶ ⟨op x.base,x.fiber⟩) ≫ i →
      U.map f.op ≫ U.map j.op ≫ s = (U.map i.op ≫ r) ≫ g := by
  intro Z h U Q x y m p q f i j a b g r s hn he
  let d : (⟨op y.base,y.fiber⟩ : Z.Grothendieck) ⟶ ⟨op x.base,x.fiber⟩ :=
    ⟨m.base.op, inv m.fiber⟩
  have hd : (contact_reverse_functor Z).map d.op = m := by
    change (⟨m.base, inv (inv m.fiber)⟩ : x ⟶ y) = m
    rw [IsIso.inv_inv]
    rfl
  have hu : U.map d.op = Q.map m := congrArg Q.map hd
  have hh : U.map f.op ≫ U.map j.op = U.map i.op ≫ U.map d.op := by
    rw [← U.map_comp, ← U.map_comp]
    exact congrArg (fun k => U.map k.op) he
  rw [← Category.assoc, hh, hu, Category.assoc, hn, Category.assoc]

end HodgeAtoms.Stack
