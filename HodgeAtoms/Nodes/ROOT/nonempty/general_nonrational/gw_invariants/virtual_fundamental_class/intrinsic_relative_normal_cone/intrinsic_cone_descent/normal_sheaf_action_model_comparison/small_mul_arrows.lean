module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_res
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_cancel

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_diagram

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_total_eq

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
  (CG(D.α).obj (⟨(z).base, (scalarSectionOnTest π b (z).base r).obj (z).fiber⟩ :
      (actionDomain X N π b).CoGrothendieck))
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

set_option quotPrecheck false in
local notation "W(" n ", " B ", " Q ", " z ", " v ")" =>
  (⟨((n).obj z).base, ((B).scalar ((n).obj z).base v).obj ((n).obj z).fiber⟩ : (Q).CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
/-- A full functor lifts a comparison with a composite of two invertible arrows. -/
theorem normalSmallMulPreimage
    {U V : Type*} [Category* U] [Category* V] (G : U ⥤ V) [G.Full]
    {x y : U} {z w : V} (p : G.obj x ⟶ w) (i : G.obj y ≅ z) (q : z ⟶ w)
    (hq : IsIso q) : ∃ a : x ⟶ y, p = G.map a ≫ i.hom ≫ q := by
  let e := i ≪≫ asIso q
  refine ⟨G.preimage (p ≫ e.inv), ?_⟩
  change p = G.map (G.preimage (p ≫ e.inv)) ≫ e.hom
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The multiplication comparison lifts to arrows in the total category satisfying the prescribed scalar equation. -/
theorem normalSmallMulArrows
    {C : Type*} [Category* C] {J' : GrothendieckTopology C}
    {O : Sheaf J' CommRingCat.{1}}
    {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (B : StructureSheafLinearPicardStack J' O Q)
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck) [n.Full]
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) ≃+* O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      n.obj M(z, s) ≅ W(n, B, Q, z, r z s))
    (hc : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      r M(z, t) s = O.obj.map (c z t).hom.base.op (r z s))
    : ∃ a, normalSmallMulTotalEquation (D := D) B n r c hc a := by
  have aux (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)) :
      ∃ g : M(z, s * t) ⟶ M(M(z, t), s),
      (c z (s * t)).hom ≫ eqToHom (congrArg (fun v => W(n, B, Q, z, v)) (map_mul (r z) s t)) ≫
        (ι Q (n.obj z).base).map ((B.scalarMul (n.obj z).base
          (r z s) (r z t)).hom.app (n.obj z).fiber) =
      n.map g ≫ (c M(z, t) s).hom ≫
        normalPicardScaledArrowFrom B (c z t).hom (r z s) (r M(z, t) s)
          (hc z s t) := by
    exact normalSmallMulPreimage n _ (c M(z, t) s) _
      (normalPicardScaledArrowFrom_isIso B (c z t) _ _ (hc z s t))
  exact ⟨fun z s t => (aux z s t).choose, fun z s t => (aux z s t).choose_spec⟩

end HodgeAtoms.Stack
