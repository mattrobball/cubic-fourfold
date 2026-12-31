module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false in
/-- Abstract gluing-twist formula for `mixedCanonicalTorsorMapGen`: post-composing the fibre-product
gluing isomorphism `x.fiber.iso` by an automorphism `e` inserts `σH.map (ι.map e.hom)` before `toT`. -/
theorem mixedCanonicalTorsorMapGen_app_twist
    {C : Type*} [Category* C]
    {F' B' K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qL : F' ⟶ K) (cL : B' ⟶ K)
    {D₁ D₂ T_tot : Type*} [Category* D₁] [Category* D₂] [Category* T_tot]
    (σF : F'.CoGrothendieck ⥤ D₁) (σH : K.CoGrothendieck ⥤ D₂)
    (Mα : D₁ ⥤ D₂)
    (compQinv : σF ⋙ Mα ⟶ Pseudofunctor.CoGrothendieck.map qL ⋙ σH)
    (E_P : D₁ ⥤ T_tot) (U_tot : T_tot ⥤ D₂)
    (αinv : E_P ⋙ U_tot ⟶ Mα)
    (t : D₂)
    (toT : Pseudofunctor.CoGrothendieck.map cL ⋙ σH ⟶ (Functor.const _).obj t)
    (x : (TauCeti.Stack.twoFiberProduct.{1, 0} qL cL).CoGrothendieck)
    (e : ((cL.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd) ≅
      ((cL.app ⟨op x.base⟩).toFunctor.obj x.fiber.snd)) :
    let cFst := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL)
    let cSnd := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} qL cL)
    let x' : (TauCeti.Stack.twoFiberProduct.{1, 0} qL cL).CoGrothendieck :=
      ⟨x.base, ⟨x.fiber.fst, x.fiber.snd, x.fiber.iso ≪≫ e⟩⟩
    (mixedCanonicalTorsorMapGen qL cL σF σH Mα compQinv E_P U_tot αinv t toT).app x' =
      (αinv.app (σF.obj (cFst.obj x)) ≫
        compQinv.app (cFst.obj x) ≫
        σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom)) ≫
        σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map e.hom) ≫
        toT.app (cSnd.obj x) := by
  intro cFst cSnd x'
  rw [mixedCanonicalTorsorMapGen_app]
  have hcomp :
      σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map (x.fiber.iso.hom ≫ e.hom)) =
      σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom) ≫
        σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map e.hom) := by
    rw [(Pseudofunctor.CoGrothendieck.ι K x.base).map_comp, σH.map_comp]
  change αinv.app (σF.obj (cFst.obj x)) ≫ compQinv.app (cFst.obj x) ≫
    σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map (x.fiber.iso.hom ≫ e.hom)) ≫
    toT.app (cSnd.obj x) = _
  let A := αinv.app (σF.obj (cFst.obj x))
  let B := compQinv.app (cFst.obj x)
  let C := σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom)
  let D := σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map e.hom)
  let T := toT.app (cSnd.obj x)
  have hCD :
      σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map (x.fiber.iso.hom ≫ e.hom)) =
      C ≫ D := hcomp
  have h :
      A ≫ B ≫ σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map (x.fiber.iso.hom ≫ e.hom)) ≫ T =
      A ≫ B ≫ (C ≫ D) ≫ T :=
    congrArg (fun k => A ≫ B ≫ k ≫ T) hCD
  change A ≫ B ≫ σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map (x.fiber.iso.hom ≫ e.hom)) ≫ T =
    (A ≫ B ≫ C) ≫ D ≫ T
  calc A ≫ B ≫ σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map (x.fiber.iso.hom ≫ e.hom)) ≫ T
      = A ≫ B ≫ (C ≫ D) ≫ T := h
    _ = (A ≫ B ≫ C) ≫ D ≫ T := by
      rw [Category.assoc C D T]
      rw [Category.assoc A (B ≫ C) (D ≫ T)]
      rw [Category.assoc B C (D ≫ T)]

end HodgeAtoms.Stack
