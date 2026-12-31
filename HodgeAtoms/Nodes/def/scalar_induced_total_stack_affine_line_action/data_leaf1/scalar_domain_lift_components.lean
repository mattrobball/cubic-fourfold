module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_product_projection
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack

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
@[blueprint "scalar_domain_lift_components"]
def scalarDomainLiftApp (T : LocallyDiscrete Cᵒᵖ) : K.obj T ⥤ (D).obj T :=
  let e := (q.app T).toFunctor
  let proj := ((totalStackProj P).app T).toFunctor
  let s : K.obj T ⥤ Discrete (R.obj T.as) :=
    { obj := fun x => Discrete.mk (r T x)
      map := fun k => Discrete.eqToHom (rMap T k)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    ((scalarProdSnd R X).app T).toFunctor proj (K.obj T)).obj
    { fst := s.prod' (e ⋙ proj)
      snd := e
      iso := NatIso.ofComponents (fun x => Iso.refl ((e ⋙ proj).obj x))
        (by
          intro x y f
          change (e ⋙ proj).map f ≫ 𝟙 _ = 𝟙 _ ≫ (e ⋙ proj).map f
          simp) }

/-!
`rPull` is the scalar-coordinate compatibility required for this comparison: it identifies
the restriction of `r a x` with the coordinate of the restricted object. The first component
of the pullback isomorphism below uses this equality, and the second is the naturality
isomorphism of `q`.
-/
set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_domain_lift_nat_app"]
def scalarDomainLiftNatApp {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : K.obj a) :
    ((K.map f).toFunctor ⋙ scalarDomainLiftApp q r rMap b).obj x ≅
      (scalarDomainLiftApp q r rMap a ⋙ ((D).map f).toFunctor).obj x := by
  let i := (Cat.Hom.toNatIso (q.naturality f)).app x
  let j := (totalStackProj P).app b |>.toFunctor.mapIso i
  refine CategoricalPullback.mkIso ((Discrete.eqToIso (rPull f x).symm).prod j) i ?_
  change j.hom ≫
      ((((D).map f.as.toLoc).toFunctor.obj ((scalarDomainLiftApp q r rMap a).obj x)).iso.hom) =
    𝟙 _ ≫ j.hom
  rw [twoFibreProduct_map_obj_iso_hom]
  simp [scalarProdSnd, totalStackProj, scalarDomainLiftApp, j]
  let y := ((q.app a).toFunctor.obj x).base
  change i.hom.base ≫ 𝟙 ((X.map f).toFunctor.obj y) ≫
      (X.map f).toFunctor.map (𝟙 y) ≫ 𝟙 _ = i.hom.base
  rw [(X.map f).toFunctor.map_id]
  simp only [Category.comp_id]
  exact Category.comp_id _

end HodgeAtoms.Stack
