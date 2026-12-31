module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_zero
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence


public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

set_option quotPrecheck false in
local notation "nM" => (m.functor ⋙ totalStackComparison P)
variable {π b L E m h} {D : NormalScalarDiagram π b L E m h}

set_option quotPrecheck false in
local notation "A(" T ", " s ")" =>
  (scalarSectionOnTest π b T s ⋙ (D.α.app ⟨op T⟩).toFunctor)


set_option quotPrecheck false in
local notation "M(" z ", " r ")" =>
  (⟨(z).base, (A((z).base, r)).obj (z).fiber⟩ : N.toSchPseudofunctor.CoGrothendieck)
set_option quotPrecheck false in
local notation "V(" z ", " r ")" =>
  (⟨((nM).obj z).base, (L.scalar ((nM).obj z).base r).obj ((nM).obj z).fiber⟩ :
    P.CoGrothendieck)
set_option quotPrecheck false in
local notation "arrow(" f ", " r ", " x ", " y ")" =>
  (show M(x, (f).base.appTop r) ⟶ M(y, r) from
    ⟨(f).base, (A((x).base, (f).base.appTop r)).map (f).fiber ≫
      scalarActionPullbackAt π b D.α (f).base r
        (scalarSectionRestrictionIso X N π b (f).base r) (y).fiber⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted zero arrows commute with every total arrow. -/
theorem normalSmallZeroNatural (K : NormalScalarSections D)
    (o : ∀ z : N.toSchPseudofunctor.CoGrothendieck, M(z, 0) ⟶ CG(π ≫ D.z).obj z)
    (ho : ∀ z, (K.c z 0).hom ≫ eqToHom (congrArg (fun a => V(z, a)) (map_zero (D.s z))) ≫
          (ι P ((nM).obj z).base).map
            ((L.scalarZero ((nM).obj z).base).hom.app ((nM).obj z).fiber) =
        (nM).map (o z) ≫ (K.z0 z).hom)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    (eqToHom (congrArg (fun a => M(x, a)) (map_zero f.base.appTop.hom).symm) ≫
        arrow(f, 0, x, y)) ≫ o y = o x ≫ CG(π ≫ D.z).map f := by
  let _ := totalStackComparison_isEquivalence P
  have hn := normalSmallSectionNaturality K f 0 0 (map_zero f.base.appTop.hom) 0 0
    (map_zero (D.s y)) (map_zero (D.s x))
    (map_zero ((pr(F).op ⋙ R(Base)).map ((nM).map f).base.op).hom).symm
  have hw := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq π D.z).symm f
  change CG(D.z).map (CG(π).map f) = eqToHom rfl ≫ CG(π ≫ D.z).map f ≫ eqToHom rfl at hw
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hw
  apply (nM).map_injective
  apply (cancel_mono (K.z0 y).hom).mp
  rw [Functor.map_comp, Functor.map_comp (nM) (o x), Category.assoc, ← ho,
    Category.assoc, ← hw, K.zeroNatural, ← Category.assoc ((nM).map (o x)), ← ho]
  refine Eq.trans ((reassoc_of% hn) _) ?_
  simp only [Category.assoc]
  exact congrArg (fun q => (K.c x 0).hom ≫
    eqToHom (congrArg (fun a => V(x, a)) (map_zero (D.s x))) ≫ q)
    (normalPicardScaledArrowFrom_zero L ((nM).map f))

end HodgeAtoms.Stack
