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


/-- Product scalar transport gives the comparison square for a single action by the product. -/
theorem normalSmallMulOuter (K : NormalScalarSections D)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s t : Γ(y.base, ⊤))
    (hm : D.s x (f.base.appTop s) * D.s x (f.base.appTop t) =
      (pr(F).op ⋙ R(Base)).map ((nM).map f).base.op (D.s y s * D.s y t)) :
    (nM).map (eqToHom (congrArg (fun r => M(x, r)) (map_mul f.base.appTop.hom s t).symm) ≫
        arrow(f, s * t, x, y)) ≫ (K.c y (s * t)).hom ≫
          eqToHom (congrArg (fun r => V(y, r)) (map_mul (D.s y) s t)) =
      ((K.c x (f.base.appTop s * f.base.appTop t)).hom ≫
        eqToHom (congrArg (fun r => V(x, r)) (map_mul (D.s x) (f.base.appTop s) (f.base.appTop t)))) ≫
        normalPicardScaledArrowFrom L ((nM).map f) (D.s y s * D.s y t)
          (D.s x (f.base.appTop s) * D.s x (f.base.appTop t)) hm := by
  rw [Category.assoc (K.c x _).hom]
  exact normalSmallSectionNaturality K f _ _ (map_mul f.base.appTop.hom s t) _ _
    (map_mul (D.s y) s t) (map_mul (D.s x) _ _) hm

set_option quotPrecheck false in
local notation "W(" n ", " B ", " Q ", " z ", " v ")" =>
  (⟨((n).obj z).base, ((B).scalar ((n).obj z).base v).obj ((n).obj z).fiber⟩ : (Q).CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the scalar and product comparisons implies naturality of their lifted multiplication family. -/
theorem normalSmallMulDiagram
    {C : Type*} [Category* C] {J' : GrothendieckTopology C}
    {O : Sheaf J' CommRingCat.{1}}
    {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (B : StructureSheafLinearPicardStack J' O Q)
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck) [n.Faithful]
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) ≃+* O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      n.obj M(z, s) ≅ W(n, B, Q, z, r z s))
    (res : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤)),
      r x (f.base.appTop s) = O.obj.map (n.map f).base.op (r y s))
    (hc : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      r M(z, t) s = O.obj.map (c z t).hom.base.op (r z s))
    (hn : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤)),
      n.map arrow(f, s, x, y) ≫ (c y s).hom = (c x (f.base.appTop s)).hom ≫
        normalPicardScaledArrowFrom B (n.map f) (r y s) (r x (f.base.appTop s)) (res f s))
    (ho : ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s t : Γ(y.base, ⊤))
    (hm : r x (f.base.appTop s) * r x (f.base.appTop t) =
      O.obj.map (n.map f).base.op (r y s * r y t)),
    n.map (eqToHom (congrArg (fun v => M(x, v)) (map_mul f.base.appTop.hom s t).symm) ≫
        arrow(f, s * t, x, y)) ≫ (c y (s * t)).hom ≫
          eqToHom (congrArg (fun v => W(n, B, Q, y, v)) (map_mul (r y) s t)) =
      ((c x (f.base.appTop s * f.base.appTop t)).hom ≫
        eqToHom (congrArg (fun v => W(n, B, Q, x, v)) (map_mul (r x) (f.base.appTop s) (f.base.appTop t)))) ≫
        normalPicardScaledArrowFrom B (n.map f) (r y s * r y t)
          (r x (f.base.appTop s) * r x (f.base.appTop t)) hm)
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), M(z, s * t) ⟶ M(M(z, t), s))
    (ha : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      (c z (s * t)).hom ≫ eqToHom (congrArg (fun v => W(n, B, Q, z, v)) (map_mul (r z) s t)) ≫
        (ι Q (n.obj z).base).map ((B.scalarMul (n.obj z).base
          (r z s) (r z t)).hom.app (n.obj z).fiber) =
      n.map (a z s t) ≫ (c M(z, t) s).hom ≫
        normalPicardScaledArrowFrom B (c z t).hom (r z s) (r M(z, t) s)
          (hc z s t)) :
    ∀ {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s t : Γ(y.base, ⊤)),
      (eqToHom (congrArg (fun v => M(x, v)) (map_mul f.base.appTop.hom s t).symm) ≫
        arrow(f, s * t, x, y)) ≫ a y s t =
      a x (f.base.appTop s) (f.base.appTop t) ≫
        arrow(arrow(f, t, x, y), s, M(x, f.base.appTop t), M(y, t)) := by
  intro x y f s t
  let k := arrow(f, t, x, y)
  let i := eqToHom (congrArg (fun v => M(x, v)) (map_mul f.base.appTop.hom s t).symm) ≫
    arrow(f, s * t, x, y)
  let j := arrow(k, s, M(x, f.base.appTop t), M(y, t))
  let s' := f.base.appTop s
  let t' := f.base.appTop t
  have hm : r x s' * r x t' =
      O.obj.map (n.map f).base.op (r y s * r y t) := by
    exact (congrArg₂ (fun u v => u * v) (res f s) (res f t)).trans
      (map_mul (O.obj.map (n.map f).base.op).hom _ _).symm
  have hx := ha x s' t'
  have hy := ha y s t
  rw [← Category.assoc (c x _).hom] at hx
  rw [← Category.assoc (c y _).hom] at hy
  exact normalSmallMulInner B n (n.map f) (n.map k)
    (r y s) (r y t) (r x s') (r x t')
    (r M(y, t) s) (r M(x, t') s')
    (res f s) (res f t) (res k s) hm
    (c x t') (c y t) (hc x s' t') (hc y s t)
    i j (a x s' t') (a y s t)
    ((c x (s' * t')).hom ≫ eqToHom (congrArg (fun v => W(n, B, Q, x, v)) (map_mul (r x) s' t')))
    ((c y (s * t)).hom ≫ eqToHom (congrArg (fun v => W(n, B, Q, y, v)) (map_mul (r y) s t)))
    (c M(x, t') s') (c M(y, t) s) (hn f t)
    (ho f s t hm) (hn k s) hx hy






end HodgeAtoms.Stack
