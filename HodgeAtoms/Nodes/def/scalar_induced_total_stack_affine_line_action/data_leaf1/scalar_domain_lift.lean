module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_coherence

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)


variable {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}} (q : K ⟶ totalStack P)
  (r : ∀ T, K.obj T → R.obj T.as)
  (rMap : ∀ T {x y : K.obj T}, (x ⟶ y) → r T x = r T y)
  (rPull : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : K.obj a),
    R.map f.as (r a x) = r b ((K.map f).toFunctor.obj x))

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_domain_lift"]
def scalarDomainLift : K ⟶ D where
  app a := (scalarDomainLiftApp q r rMap a).toCatHom
  naturality f := Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull f)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id := (scalarDomainLiftNat_coherence q r rMap rPull).1
  naturality_comp := (scalarDomainLiftNat_coherence q r rMap rPull).2

end HodgeAtoms.Stack
