module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action_fibre
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws

public section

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

local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

set_option backward.isDefEq.respectTransparency false in
@[expose]
def nativeScalarRestriction_naturality_fiber_coherenceJ_obj (T : C) (e : Fibre(T)) :
    P.CoGrothendieck :=
  ⟨(ι X T).obj e.base, e.fiber⟩

set_option backward.isDefEq.respectTransparency false in
@[expose]
def nativeScalarRestriction_naturality_fiber_coherenceJ_hom {T : C} {e e' : Fibre(T)}
    (q : e ⟶ e') :
    nativeScalarRestriction_naturality_fiber_coherenceJ_obj T e ⟶
      nativeScalarRestriction_naturality_fiber_coherenceJ_obj T e' :=
  ⟨(ι X T).map q.base, q.fiber⟩

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_native_restriction_naturality_fiber_coherenceBase"]
theorem nativeScalarRestriction_naturality_fiber_coherenceBase {T T' : C} (f : T' ⟶ T)
    {a b : (D).obj ⟨op T⟩} (k : a ⟶ b)
    (hbase :
      ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫
          (nativeScalarRestrictionApp L f b).hom).base =
        ((nativeScalarRestrictionApp L f a).hom ≫
          (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).base) :
    (nativeScalarRestriction_naturality_fiber_coherenceJ_hom
      ((((D).map f.op.toLoc).toFunctor ⋙ nativeScalarActionApp L T').map k ≫
        (nativeScalarRestrictionApp L f b).hom)).base =
      (nativeScalarRestriction_naturality_fiber_coherenceJ_hom
        ((nativeScalarRestrictionApp L f a).hom ≫
          (nativeScalarActionApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k)).base := by
  exact congrArg ((ι X T').map) hbase

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_native_restriction_naturality_fiber_coherenceFiber"]
theorem nativeScalarRestriction_naturality_fiber_coherenceFiber {T T' : C} (f : T' ⟶ T)
    {a b : (D).obj ⟨op T⟩} (k : a ⟶ b) :
    (coGrothendieckPrecomp (ι X T') P).map
        ((nativeScalarActionApp L T').map (((D).map f.op.toLoc).toFunctor.map k)) ≫
      (coGrothendieckPrecomp (ι X T') P).map (nativeScalarRestrictionApp L f b).hom ≫
        cartesianLift (F := P) ((nativeScalarActionApp L T).obj b).fiber
          (cartesianLift (F := X) ((nativeScalarActionApp L T).obj b).base f) =
    (coGrothendieckPrecomp (ι X T') P).map (nativeScalarRestrictionApp L f a).hom ≫
      cartesianLift (F := P) ((nativeScalarActionApp L T).obj a).fiber
        (cartesianLift (F := X) ((nativeScalarActionApp L T).obj a).base f) ≫
      (coGrothendieckPrecomp (ι X T) P).map ((nativeScalarActionApp L T).map k) := by
  let S := scalarProdPseudofunctor ((forget X).op ⋙ R) P
  let α := scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L
  let A := Pseudofunctor.CoGrothendieck.map α
  let i (U : C) := coGrothendieckPrecomp (ι X U) S
  let c (e : (D).obj ⟨op T⟩) := cartesianLift (F := S) (scalarActionDomainObj T e).fiber
    (cartesianLift (F := X) (scalarActionDomainObj T e).base f)
  have lift (e : (D).obj ⟨op T⟩) :
      (coGrothendieckPrecomp (ι X T') P).map (nativeScalarRestrictionApp L f e).hom ≫
        cartesianLift (F := P) ((nativeScalarActionApp L T).obj e).fiber
          (cartesianLift (F := X) ((nativeScalarActionApp L T).obj e).base f) =
      A.map (c e) := by
    exact totalStackMorphism_restriction_app_lift α f (scalarActionDomainObj T e)
  -- Before applying the action, the scalar coordinate is discrete and the
  -- second coordinate is the usual cartesian square for the total stack.
  have square :
      (i T').map (scalarActionDomainMap T' (((D).map f.op.toLoc).toFunctor.map k)) ≫ c b =
      c a ≫ (i T).map (scalarActionDomainMap T k) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (cartesianLift_comp_ι_map f k.snd.base).symm ?_
    apply CategoryTheory.Prod.hom_ext
    · apply Subsingleton.elim
    · erw [CategoryTheory.prod_comp]
      dsimp only [CategoryTheory.Prod.mkHom]
      erw [CategoryTheory.eqToHom_snd]
      exact Pseudofunctor.CoGrothendieck.Hom.congr (totalStackJHom_mapHom f k.snd)
  rw [lift b, ← Category.assoc, lift a]
  exact (A.map_comp _ _).symm.trans ((congrArg A.map square).trans (A.map_comp _ _))
