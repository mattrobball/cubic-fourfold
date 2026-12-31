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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_base

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_law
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

set_option backward.isDefEq.respectTransparency false in

/-- The total multiplication arrow lies over the composite of the outer and inner scalar projection cells. -/
abbrev normalSmallMulProjectionLaw
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), M(z, s * t) ⟶ M(M(z, t), s)) : Prop :=
  ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
    CG(π).map (a z s t) ≫ (ι X.toSchPseudofunctor M(z, t).base).map
      (scalarOverAt π b D.α D.over M(z, t).base s M(z, t).fiber) ≫
      (ι X.toSchPseudofunctor z.base).map (scalarOverAt π b D.α D.over z.base t z.fiber) =
      (ι X.toSchPseudofunctor z.base).map (scalarOverAt π b D.α D.over z.base (s * t) z.fiber)

set_option backward.isDefEq.respectTransparency false in

/-- A family of projected triangles descends to the required action cells. -/
theorem normalSmallMulAtBase
    {C : Type*} [Category* C] {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck)
    (e : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (hn : n ⋙ pr(Q) = CG(π) ⋙ e)
    (p : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (n.obj M(z, s)).base ⟶ (n.obj z).base)
    (q : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      CG(π).obj M(z, s) ⟶ CG(π).obj z)
    (hq : ∀ z s, p z s ≫ (eqToIso hn).hom.app z =
        (eqToIso hn).hom.app M(z, s) ≫ e.map (q z s))
    (he : ∀ z s, q z s = (ι X.toSchPseudofunctor z.base).map
        (scalarOverAt π b D.α D.over z.base s z.fiber))
    (hE : e.FullyFaithful) (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), M(z, s * t) ⟶ M(M(z, t), s))
    (hp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), p z (s * t) =
      (n.map (a z s t)).base ≫ p M(z, t) s ≫ p z t) :
    normalSmallMulProjectionLaw (D := D) a := by
  intro z s t
  have hh := normalSmallMulBase D n e hn p q hq hE z s t (a z s t) (hp z s t)
  rw [he, he, he] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- The total comparison formula projects to the triangle of section bases. -/
theorem normalSmallMulProjectedFamily
    {C : Type*} [Category* C] {J' : GrothendieckTopology C}
    {O : Sheaf J' CommRingCat.{1}}
    {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (B : StructureSheafLinearPicardStack J' O Q)
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck)
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) ≃+* O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      n.obj M(z, s) ≅ ⟨(n.obj z).base, (B.scalar (n.obj z).base (r z s)).obj (n.obj z).fiber⟩)
    (hc : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      r M(z, t) s = O.obj.map (c z t).hom.base.op (r z s))
    (e : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (hn : n ⋙ pr(Q) = CG(π) ⋙ e)
    (q : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      CG(π).obj M(z, s) ⟶ CG(π).obj z)
    (hq : ∀ z s, (c z s).hom.base ≫ (eqToIso hn).hom.app z =
        (eqToIso hn).hom.app M(z, s) ≫ e.map (q z s))
    (he : ∀ z s, q z s = (ι X.toSchPseudofunctor z.base).map
        (scalarOverAt π b D.α D.over z.base s z.fiber))
    (hE : e.FullyFaithful) (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), M(z, s * t) ⟶ M(M(z, t), s))
    (ha : normalSmallMulTotalEquation (D := D) B n r c hc a) :
    normalSmallMulProjectionLaw (D := D) a := by
  exact normalSmallMulAtBase (D := D) n e hn (fun z s => (c z s).hom.base) q hq he hE a
    (normalSmallMulProjection (D := D) B n r c hc a ha)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar comparison identity forces the projected multiplication equation by faithfulness. -/
theorem normalSmallMulOverFamily (K : NormalScalarSections D)
    (ht : E ⋙ pr(F) ⋙ Over.forget Base = pr(X.toSchPseudofunctor))
    (hE : E.FullyFaithful) (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), M(z, s * t) ⟶ M(M(z, t), s))
    (ha : normalSmallMulTotalEquation (D := D) L (nM) D.s K.c (normalSmallMulRes K ht) a) :
    normalSmallMulProjectionLaw (D := D) a := by
  obtain ⟨q, hq, _, he⟩ := normalSmallScalarBaseArrow K
  exact normalSmallMulProjectedFamily (D := D) L (nM) D.s K.c (normalSmallMulRes K ht)
    E D.hn q hq he hE a ha

end HodgeAtoms.Stack
