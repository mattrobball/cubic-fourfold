module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_one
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
/-- The lifted unit arrows commute with every total arrow after restriction of the scalar one. -/
theorem normalSmallUnitNatural (K : NormalScalarSections D)
    (u : ∀ z : N.toSchPseudofunctor.CoGrothendieck, z ⟶ M(z, 1))
    (hu : ∀ z, (nM).map (u z) ≫ (K.c z 1).hom ≫
          eqToHom (congrArg (fun a => V(z, a)) (map_one (D.s z))) ≫
          (ι P ((nM).obj z).base).map
            ((L.scalarOne ((nM).obj z).base).hom.app ((nM).obj z).fiber) = 𝟙 ((nM).obj z))
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
    f ≫ u y = u x ≫ eqToHom (congrArg (fun a => M(x, a)) (map_one f.base.appTop.hom).symm) ≫
      arrow(f, 1, x, y) := by
  let _ := totalStackComparison_isEquivalence P
  let c (z : N.toSchPseudofunctor.CoGrothendieck) : (nM).obj M(z, 1) ≅ V(z, 1) :=
    K.c z 1 ≪≫ eqToIso (congrArg (fun a => V(z, a)) (map_one (D.s z)))
  have hc (z : N.toSchPseudofunctor.CoGrothendieck) :
      (nM).map (u z) ≫ (c z).hom =
        (ι P ((nM).obj z).base).map
          ((L.scalarOne ((nM).obj z).base).inv.app ((nM).obj z).fiber) := by
    let i := (ι P ((nM).obj z).base).mapIso
      ((L.scalarOne ((nM).obj z).base).app ((nM).obj z).fiber)
    apply (cancel_mono i.hom).mp
    rw [Category.assoc]
    exact (show _ = 𝟙 _ from by
      change (nM).map (u z) ≫ ((K.c z 1).hom ≫ eqToHom (congrArg (fun a => V(z, a)) (map_one (D.s z)))) ≫ i.hom = _
      rw [Category.assoc]
      exact hu z).trans i.inv_hom_id.symm
  have hn := normalSmallSectionNaturality K f 1 1 (map_one f.base.appTop.hom) 1 1
    (map_one (D.s y)) (map_one (D.s x))
    (map_one ((pr(F).op ⋙ R(Base)).map ((nM).map f).base.op).hom).symm
  apply (nM).map_injective
  apply (cancel_mono (c y).hom).mp
  rw [Functor.map_comp, Functor.map_comp (nM) (u x), Category.assoc, hc, Category.assoc]
  refine (normalPicardScaledArrowFrom_one L ((nM).map f)).trans ?_
  rw [← hc, Category.assoc]
  exact congrArg (fun q => (nM).map (u x) ≫ q) (by
    simp only [c, Iso.trans_hom, eqToIso.hom, Category.assoc]
    exact hn.symm)

end HodgeAtoms.Stack
