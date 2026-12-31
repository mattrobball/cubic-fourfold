module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_res
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_mul_arrows

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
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


/-- Three projected comparison squares and a naturality square determine the base of multiplication by faithfulness. -/
theorem normalSmallProjectedMul
    {U V : Type*} [Category* U] [Category* V] {G : U ⥤ V} (hg : G.FullyFaithful)
    {x y z w : U} {x' y' z' w' : V}
    (ix : x' ≅ G.obj x) (iy : y' ≅ G.obj y) (iz : z' ≅ G.obj z) (iw : w' ≅ G.obj w)
    {a : x ⟶ y} {b : y ⟶ z} {c : z ⟶ w} {d : x ⟶ w}
    {a' : x' ⟶ y'} {b' : y' ⟶ z'} {c' : z' ⟶ w'} {d' : x' ⟶ w'}
    (p : d' = a' ≫ b' ≫ c')
    (ha : a' ≫ iy.hom = ix.hom ≫ G.map a)
    (hb : b' ≫ iz.hom = iy.hom ≫ G.map b)
    (hc : c' ≫ iw.hom = iz.hom ≫ G.map c)
    (hd : d' ≫ iw.hom = ix.hom ≫ G.map d) :
    a ≫ b ≫ c = d := by
  apply hg.map_injective
  apply (cancel_epi ix.hom).mp
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← ha, Category.assoc,
    ← hd, p, Category.assoc, Category.assoc, hc, ← Category.assoc b', hb, Category.assoc]

set_option backward.isDefEq.respectTransparency false in

/-- The projection of linear multiplication discards the scalar transport and preserves the base of the scaled arrow. -/
theorem normalPicardMulProjection
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P) (x y z w : P.CoGrothendieck)
    (s t r : O.obj.obj (op x.base)) (u : O.obj.obj (op y.base))
    (hm : r = s * t)
    (c : y ⟶ (⟨x.base, (L.scalar x.base t).obj x.fiber⟩ : P.CoGrothendieck))
    (h : u = O.obj.map c.base.op s)
    (a : z ⟶ w) (b : w ⟶ (⟨y.base, (L.scalar y.base u).obj y.fiber⟩ : P.CoGrothendieck))
    (d : z ⟶ (⟨x.base, (L.scalar x.base r).obj x.fiber⟩ : P.CoGrothendieck))
    (e : d ≫ eqToHom (congrArg (fun v =>
        (⟨x.base, (L.scalar x.base v).obj x.fiber⟩ : P.CoGrothendieck)) hm) ≫
          (ι P x.base).map ((L.scalarMul x.base s t).hom.app x.fiber) =
        a ≫ b ≫ normalPicardScaledArrowFrom L c s u h) :
    d.base = a.base ≫ b.base ≫ c.base := by
  subst r
  rw [eqToHom_refl, Category.id_comp, normalPicardScaledArrowFrom_eq] at e
  have hh := congrArg (fun g => pr(P).map g) e
  simp only [Functor.map_comp] at hh
  change d.base ≫ 𝟙 x.base = a.base ≫ b.base ≫ c.base at hh
  exact (Category.comp_id _).symm.trans hh

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the Picard fibre of the multiplication formula gives the composite of the two comparison projections. -/
theorem normalSmallMulProjection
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
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)), M(z, s * t) ⟶ M(M(z, t), s))
    (ha : normalSmallMulTotalEquation (D := D) B n r c hc a)
    (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)) :
    (c z (s * t)).hom.base =
      (n.map (a z s t)).base ≫ (c M(z, t) s).hom.base ≫
        (c z t).hom.base := by
  exact normalPicardMulProjection B (n.obj z) (n.obj M(z, t))
    (n.obj M(z, s * t)) (n.obj M(M(z, t), s))
    (r z s) (r z t) (r z (s * t)) (r M(z, t) s) (map_mul (r z) s t)
    (c z t).hom (hc z s t) (n.map (a z s t))
    (c M(z, t) s).hom (c z (s * t)).hom (ha z s t)

set_option backward.isDefEq.respectTransparency false in

/-- The base arrow of the section comparison over the literal action-domain object gives the scalar projection. -/
theorem normalSmallSectionProjected (K : NormalScalarSections D)
    (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)) :
    (K.c z s).hom.base ≫ (eqToIso D.hn).hom.app z =
      (eqToIso D.hn).hom.app M(z, s) ≫ E.map ((ι X.toSchPseudofunctor z.base).map
        (scalarOverAt π b D.α D.over z.base s z.fiber)) := by
  exact normalSmallSectionBase K z s

set_option backward.isDefEq.respectTransparency false in

/-- The projection triangle descends along the faithful model comparison. -/
theorem normalSmallMulOver
    {C : Type*} [Category* C] {Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck)
    (e : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (hn : n ⋙ pr(Q) = CG(π) ⋙ e)
    (hE : e.FullyFaithful)
    {x y z w : N.toSchPseudofunctor.CoGrothendieck} (g : x ⟶ y)
    {u : (n.obj y).base ⟶ (n.obj z).base}
    {v : (n.obj z).base ⟶ (n.obj w).base}
    {d : (n.obj x).base ⟶ (n.obj w).base}
    {u' : CG(π).obj y ⟶ CG(π).obj z}
    {v' : CG(π).obj z ⟶ CG(π).obj w}
    {d' : CG(π).obj x ⟶ CG(π).obj w}
    (p : d = (n.map g).base ≫ u ≫ v)
    (hu : u ≫ (eqToIso hn).hom.app z = (eqToIso hn).hom.app y ≫ e.map u')
    (hv : v ≫ (eqToIso hn).hom.app w = (eqToIso hn).hom.app z ≫ e.map v')
    (hd : d ≫ (eqToIso hn).hom.app w = (eqToIso hn).hom.app x ≫ e.map d') :
    CG(π).map g ≫ u' ≫ v' = d' := by
  exact normalSmallProjectedMul hE ((eqToIso hn).app x) ((eqToIso hn).app y)
    ((eqToIso hn).app z) ((eqToIso hn).app w) p ((eqToIso hn).hom.naturality g) hu hv hd

/-- An arrow completing a triangle of vertical arrows is itself vertical. -/
theorem normalSmallMulVerticalBase
    {T : Scheme.{0}} {x y z w : X.toSchPseudofunctor.obj ⟨op T⟩}
    (g : (ι X.toSchPseudofunctor T).obj x ⟶ (ι X.toSchPseudofunctor T).obj y)
    (u : y ⟶ z) (v : z ⟶ w) (d : x ⟶ w)
    (p : g ≫ (ι X.toSchPseudofunctor T).map u ≫ (ι X.toSchPseudofunctor T).map v =
      (ι X.toSchPseudofunctor T).map d) : g.base = 𝟙 T := by
  have hv := congrArg (fun f => (pr(X.toSchPseudofunctor)).map f) p
  change g.base ≫ 𝟙 T ≫ 𝟙 T = 𝟙 T at hv
  exact ((Category.assoc _ _ _).symm.trans
    ((Category.comp_id _).trans (Category.comp_id _))).symm.trans hv

set_option backward.isDefEq.respectTransparency false in

/-- The projected comparison arrows are the inclusions of the specified scalar cells and lie over identities. -/
theorem normalSmallScalarBaseArrow (K : NormalScalarSections D) :
    ∃ q : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      CG(π).obj M(z, s) ⟶ CG(π).obj z,
      (∀ z s, (K.c z s).hom.base ≫ (eqToIso D.hn).hom.app z =
        (eqToIso D.hn).hom.app M(z, s) ≫ E.map (q z s)) ∧
      (∀ z s, (q z s).base = 𝟙 z.base) ∧
      ∀ z s, q z s = (ι X.toSchPseudofunctor z.base).map
        (scalarOverAt π b D.α D.over z.base s z.fiber) := by
  exact ⟨fun z s => (ι X.toSchPseudofunctor z.base).map
      (scalarOverAt π b D.α D.over z.base s z.fiber),
    normalSmallSectionProjected K, fun _ _ => rfl, fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The lifted multiplication arrows lie over the composite of the two scalar cells. -/
theorem normalSmallMulBase (D : NormalScalarDiagram π b L E m h)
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
    (hE : e.FullyFaithful) (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤))
    (g : M(z, s * t) ⟶ M(M(z, t), s))
    (hb : p z (s * t) =
      (n.map g).base ≫ p M(z, t) s ≫ p z t) :
    CG(π).map g ≫ q M(z, t) s ≫ q z t = q z (s * t) := by
  exact normalSmallMulOver n e hn (π := π) (z := M(z, t)) (w := z)
    (u := p M(z, t) s) (v := p z t) (d := p z (s * t))
    (u' := q M(z, t) s) (v' := q z t) (d' := q z (s * t))
    hE g hb (hq M(z, t) s) (hq z t) (hq z (s * t))

end HodgeAtoms.Stack
