module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_components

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
@[blueprint "scalar_domain_lift_naturality"]
theorem scalarDomainLiftNat_natural {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    {x y : K.obj a} (k : x ⟶ y) :
    ((K.map f).toFunctor ⋙ scalarDomainLiftApp q r rMap b).map k ≫
        (scalarDomainLiftNatApp q r rMap rPull f y).hom =
      (scalarDomainLiftNatApp q r rMap rPull f x).hom ≫
        (scalarDomainLiftApp q r rMap a ⋙ ((D).map f).toFunctor).map k := by
  let i := Cat.Hom.toNatIso (q.naturality f)
  let j := CategoryTheory.Functor.whiskerRight i.hom ((totalStackProj P).app b).toFunctor
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  ·
    apply CategoryTheory.Prod.hom_ext
    · exact Subsingleton.elim _ _
    ·
      dsimp only [Functor.comp_map, scalarDomainLiftApp, scalarDomainLiftNatApp]
      exact j.naturality k
  ·
    dsimp only [Functor.comp_map, scalarDomainLiftApp, scalarDomainLiftNatApp]
    exact i.hom.naturality k

set_option backward.isDefEq.respectTransparency false in
def scalarDomainLiftNat {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) :
    (K.map f).toFunctor ⋙ scalarDomainLiftApp q r rMap b ≅
      scalarDomainLiftApp q r rMap a ⋙ ((D).map f).toFunctor :=
  NatIso.ofComponents (scalarDomainLiftNatApp q r rMap rPull f)
    (fun k => scalarDomainLiftNat_natural q r rMap rPull f k)

end HodgeAtoms.Stack
