module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_unit_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_pastes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_lift_domain_iso
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_snd.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_point

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map)

namespace HodgeAtoms.Stack

/-- Three commuting squares side by side. -/
theorem squarePaste {F : Type*} [Category* F] {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F}
    {f₀ : a₀ ⟶ b₀} {p : b₀ ⟶ b₁} {p' : a₀ ⟶ a₁} {f₁ : a₁ ⟶ b₁} {t : b₁ ⟶ b₂} {t' : a₁ ⟶ a₂}
    {f₂ : a₂ ⟶ b₂} {q : b₂ ⟶ b₃} {q' : a₂ ⟶ a₃} {f₃ : a₃ ⟶ b₃}
    (h₁ : f₀ ≫ p = p' ≫ f₁) (h₂ : f₁ ≫ t = t' ≫ f₂) (h₃ : q' ≫ f₃ = f₂ ≫ q) :
    f₀ ≫ p ≫ t ≫ q = (p' ≫ t' ≫ q') ≫ f₃ := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc f₁, h₂]
  simp only [Category.assoc, h₃]

/-- An inverse pair and an identity drop out of a composite with prescribed factors, where the
objects may be written in two ways. -/
theorem trianglePaste {F : Type*} [Category* F] {a a' b b' c c' d : F} (ha : a' = a) (hb : b' = b)
    (hc : c' = c) {f : a' ⟶ b'} {p : a ⟶ b} {s : b' ⟶ c'} {t : b ⟶ c} (hf : HEq f p)
    (hs : HEq s t) (q : c ≅ d) {σ : c ⟶ c'} (hσ : HEq σ (𝟙 c)) {r : a' ⟶ c'}
    (hr : HEq r ((p ≫ t ≫ q.hom) ≫ q.inv ≫ σ)) : f ≫ s = r := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hr
  simp

/-- A functor carries arrows which agree up to a change of source to such arrows. -/
theorem mapHEq {D F : Type*} [Category* D] [Category* F] (f : D ⥤ F) {w w' z : D} (hw : w' = w)
    {s : w' ⟶ z} {s₀ : w ⟶ z} (hs : HEq s s₀) : HEq (f.map s) (f.map s₀) := by
  subst hw
  obtain rfl := eq_of_heq hs
  rfl

variable {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{1}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}

set_option quotPrecheck false

local notation "dom(" E ")" => (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
  (scalarProdSnd R X) (totalStackProj E)).CoGrothendieck
local notation "pr(" E ")" => map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
  (scalarProdSnd R X) (totalStackProj E))
local notation "act(" L ")" => map (nativeScalarAction L)
local notation "tot(" m ")" => map (totalStackMorphism m)
local notation "scal(" m ")" => map (scalarDomainMorphism (R := R) m)
local notation "sec(" E ", " c ")" => map (scalarSection (R := R) (P := E) c)

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed projections of two compared scalar points form a commuting square. -/
theorem scalarPoints_square (μ : P ⟶ Q)
    {x' x : dom(P)} (g : x' ⟶ x) {y' y : dom(Q)} (k : y' ⟶ y)
    {a' a : (totalStack P).CoGrothendieck} (p' : pr(P).obj x' ⟶ a') (p : pr(P).obj x ⟶ a)
    (r : a' ⟶ a) (hp : pr(P).map g ≫ p = p' ≫ r)
    {e' e : (totalStack Q).CoGrothendieck} (t' : tot(μ).obj a' ⟶ e') (t : tot(μ).obj a ⟶ e)
    (h : e' ⟶ e) (ht : tot(μ).map r ≫ t = t' ≫ h)
    (q' : e' ⟶ pr(Q).obj y') (q : e ⟶ pr(Q).obj y) (hq : q' ≫ pr(Q).map k = h ≫ q) :
    pr(Q).map (scal(μ).map g) ≫ tot(μ).map p ≫ t ≫ q =
      (tot(μ).map p' ≫ t' ≫ q') ≫ pr(Q).map k := by
  have hd : pr(Q).map (scal(μ).map g) ≫ tot(μ).map p = tot(μ).map p' ≫ tot(μ).map r :=
    (congrArg (· ≫ tot(μ).map p) (nativeLift_map_snd μ g)).trans (mapSquare tot(μ) hp)
  exact squarePaste hd ht hq

set_option backward.isDefEq.respectTransparency false in
/-- An identification of a scalar point with the canonical point at a fixed scalar is carried to
the corresponding identification of the image point. -/
theorem scalarPoints_triangle (μ : P ⟶ Q) (c : Bool)
    {x : dom(P)} {a : (totalStack P).CoGrothendieck} (p : pr(P).obj x ⟶ a)
    {y : dom(Q)} {e : (totalStack Q).CoGrothendieck} (t : tot(μ).obj a ⟶ e)
    (q : e ≅ pr(Q).obj y)
    (σ : a ⟶ pr(P).obj (sec(P, c).obj a)) (hσ : σ = 𝟙 a)
    (σ' : e ⟶ pr(Q).obj (sec(Q, c).obj e)) (hσ' : σ' = 𝟙 e)
    (s : scal(μ).obj (sec(P, c).obj a) ⟶ sec(Q, c).obj e) (hs : HEq s (sec(Q, c).map t))
    (u : x ⟶ sec(P, c).obj a) (hu : pr(P).map u = p ≫ σ) :
    pr(Q).map (scal(μ).map u) ≫ pr(Q).map s =
      (tot(μ).map p ≫ t ≫ q.hom) ≫ q.inv ≫ σ' := by
  have hu' : pr(P).map u = p :=
    hu.trans ((congrArg (p ≫ ·) hσ).trans (Category.comp_id _))
  have hd : pr(Q).map (scal(μ).map u) = tot(μ).map p :=
    (nativeLift_map_snd μ u).trans (congrArg tot(μ).map hu')
  have hw : scal(μ).obj (sec(P, c).obj a) = sec(Q, c).obj (tot(μ).obj a) := rfl
  have hs' : HEq (pr(Q).map s) t :=
    (mapHEq pr(Q) hw hs).trans (heq_of_eq (scalarSection_snd_map c t))
  exact trianglePaste (a := tot(μ).obj (pr(P).obj x)) (b := tot(μ).obj a) (c := e)
    rfl rfl rfl (heq_of_eq hd) hs' q (heq_of_eq hσ') HEq.rfl

variable {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (M : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ M)
  {V : Type*} [Category* V] (b : V ⥤ (totalStack Q).CoGrothendieck) [b.Faithful]

local notation "𝓑" => coGrothendieckMapIso (totalStackEquivariance LP LQ M K)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of an intertwiner at arbitrary scalar points: two comparisons of scalar points over
matching inputs give a commuting square of their actions. -/
theorem scalarIntertwiner_natural
    {x' x : dom(P)} (g : x' ⟶ x) {y' y : dom(Q)} (k : y' ⟶ y)
    {a₁' a₁ a₂' a₂ : (totalStack P).CoGrothendieck}
    (p' : pr(P).obj x' ⟶ a₁') (p : pr(P).obj x ⟶ a₁) (r : a₁' ⟶ a₁)
    (hp : pr(P).map g ≫ p = p' ≫ r)
    (j' : a₂' ⟶ act(LP).obj x') (j : a₂ ⟶ act(LP).obj x) (r₂ : a₂' ⟶ a₂)
    (hj : r₂ ≫ j = j' ≫ act(LP).map g)
    {v₀' v₀ v₁ v₂ v₃ v₄ : V}
    (t' : tot(M.toStrongTrans).obj a₁' ⟶ b.obj v₀') (t : tot(M.toStrongTrans).obj a₁ ⟶ b.obj v₀)
    (h : v₀' ⟶ v₀) (ht : tot(M.toStrongTrans).map r ≫ t = t' ≫ b.map h)
    (q' : b.obj v₀' ⟶ pr(Q).obj y') (q : b.obj v₀ ⟶ pr(Q).obj y)
    (hq : q' ≫ pr(Q).map k = b.map h ≫ q)
    (m' : v₁ ⟶ v₂) (l : v₂ ⟶ v₄) (n : v₁ ⟶ v₃) (m : v₃ ⟶ v₄)
    (w' : b.obj v₂ ⟶ act(LQ).obj y') (w : b.obj v₄ ⟶ act(LQ).obj y) [Mono w]
    (hl : b.map l ≫ w = w' ≫ act(LQ).map k)
    (τ' : b.obj v₁ ⟶ tot(M.toStrongTrans).obj a₂') (τ : b.obj v₃ ⟶ tot(M.toStrongTrans).obj a₂)
    (hτ : b.map n ≫ τ = τ' ≫ tot(M.toStrongTrans).map r₂)
    (hc' : ∃ e : scal(M.toStrongTrans).obj x' ≅ y',
      pr(Q).map e.hom = tot(M.toStrongTrans).map p' ≫ t' ≫ q' ∧
      b.map m' ≫ w' = τ' ≫ tot(M.toStrongTrans).map j' ≫ (𝓑).hom.app x' ≫ act(LQ).map e.hom)
    (hc : ∃ e : scal(M.toStrongTrans).obj x ≅ y,
      pr(Q).map e.hom = tot(M.toStrongTrans).map p ≫ t ≫ q ∧
      b.map m ≫ w = τ ≫ tot(M.toStrongTrans).map j ≫ (𝓑).hom.app x ≫ act(LQ).map e.hom) :
    m' ≫ l = n ≫ m := by
  have hpr : pr(Q).Faithful := (exists_scalarPointMaps (R := R) (X := X) (P := Q)).1
  exact totalPaste_natural (nativeScalarAction LP) (nativeScalarAction LQ)
    (totalStackMorphism M.toStrongTrans) (scalarDomainMorphism (R := R) M.toStrongTrans)
    (totalStackEquivariance LP LQ M K) pr(Q) b g k _ _
    (scalarPoints_square M.toStrongTrans g k p' p r hp t' t (b.map h) ht q' q hq)
    j' j r₂ hj m' l n m w' w hl τ' τ hτ hc' hc

set_option backward.isDefEq.respectTransparency false in
/-- The unit law of an intertwiner at an arbitrary scalar point that is identified with the
canonical point at the scalar one. -/
theorem scalarIntertwiner_unit
    {x : dom(P)} {y : dom(Q)} {a₁ a₂ : (totalStack P).CoGrothendieck} {v₁ v₂ v₃ : V}
    (p : pr(P).obj x ⟶ a₁) (t : b.obj v₁ ≅ tot(M.toStrongTrans).obj a₁)
    (q : b.obj v₁ ≅ pr(Q).obj y)
    (r : a₁ ⟶ a₂) (j : a₂ ⟶ act(LP).obj x)
    (n : v₁ ⟶ v₂) (m : v₂ ⟶ v₃) (o : v₁ ⟶ v₃)
    (w : b.obj v₃ ⟶ act(LQ).obj y) [Mono w]
    (τ : b.obj v₂ ⟶ tot(M.toStrongTrans).obj a₂)
    (hτ : b.map n ≫ τ = t.hom ≫ tot(M.toStrongTrans).map r)
    (σ : a₁ ⟶ pr(P).obj (sec(P, true).obj a₁)) (hσ : σ = 𝟙 a₁)
    (σ' : b.obj v₁ ⟶ pr(Q).obj (sec(Q, true).obj (b.obj v₁))) (hσ' : σ' = 𝟙 (b.obj v₁))
    (η : a₁ ⟶ act(LP).obj (sec(P, true).obj a₁))
    (hη : η = (coGrothendieckMapIso (nativeScalarOne LP)).hom.app a₁)
    (η' : b.obj v₁ ⟶ act(LQ).obj (sec(Q, true).obj (b.obj v₁)))
    (hη' : η' = (coGrothendieckMapIso (nativeScalarOne LQ)).hom.app (b.obj v₁))
    (hc : ∃ e : scal(M.toStrongTrans).obj x ≅ y,
      pr(Q).map e.hom = tot(M.toStrongTrans).map p ≫ t.inv ≫ q.hom ∧
      b.map m ≫ w = τ ≫ tot(M.toStrongTrans).map j ≫ (𝓑).hom.app x ≫ act(LQ).map e.hom)
    (hu : ∃ u : x ≅ sec(P, true).obj a₁,
      pr(P).map u.hom = p ≫ σ ∧ r ≫ j ≫ act(LP).map u.hom = η)
    (hv : ∃ v : y ≅ sec(Q, true).obj (b.obj v₁),
      pr(Q).map v.hom = q.inv ≫ σ' ∧ b.map o ≫ w ≫ act(LQ).map v.hom = η') :
    n ≫ m = o := by
  have hpr : pr(Q).Faithful := (exists_scalarPointMaps (R := R) (X := X) (P := Q)).1
  subst hη hη'
  obtain ⟨s, hs⟩ : ∃ s : scal(M.toStrongTrans).obj (sec(P, true).obj a₁) ⟶
      sec(Q, true).obj (b.obj v₁), HEq s (sec(Q, true).map t.inv) := ⟨sec(Q, true).map t.inv, HEq.rfl⟩
  have hw : scal(M.toStrongTrans).obj (sec(P, true).obj a₁) =
      sec(Q, true).obj (tot(M.toStrongTrans).obj a₁) := rfl
  exact totalPoint_unit (nativeScalarAction LP) (nativeScalarAction LQ)
    (totalStackMorphism M.toStrongTrans) (scalarDomainMorphism (R := R) M.toStrongTrans)
    (totalStackEquivariance LP LQ M K) pr(Q) b pr(P) (scalarSection (R := R) (P := P) true)
    (scalarSection (R := R) (P := Q) true) (nativeScalarOne LP) (nativeScalarOne LQ)
    t hw s hs (heq_of_eq (totalScalarOne_law LP LQ M K a₁)) _ _ _
    (scalarPoints_triangle M.toStrongTrans true p t.inv q σ hσ σ' hσ' s hs)
    r j n m o w τ hτ hc hu hv

end HodgeAtoms.Stack
