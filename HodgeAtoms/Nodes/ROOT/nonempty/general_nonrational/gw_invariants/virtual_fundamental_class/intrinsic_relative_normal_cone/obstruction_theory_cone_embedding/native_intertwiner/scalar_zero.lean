module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_unit_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_pastes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.scalar_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_lift_domain_iso
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_snd.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_point

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map)

namespace HodgeAtoms.Stack

/-- Composites of arrows that agree up to a change of objects agree up to that change. -/
theorem scalarCompHEq {F : Type*} [Category* F] {a b b' c c' : F} (hb : b' = b) (hc : c' = c)
    {f' : a ⟶ b'} {f : a ⟶ b} (hf : HEq f' f) {g' : b' ⟶ c'} {g : b ⟶ c} (hg : HEq g' g) :
    HEq (f' ≫ g') (f ≫ g) := by
  subst hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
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
/-- The zero law of the scalar comparison, with the equivariance map read as ending at the
canonical zero point of the image object. -/
theorem scalarZero_pointLaw (a : (totalStack P).CoGrothendieck) :
    ∃ β₀ : tot(M.toStrongTrans).obj (act(LP).obj (sec(P, false).obj a)) ⟶
        act(LQ).obj (sec(Q, false).obj (tot(M.toStrongTrans).obj a)),
      HEq ((𝓑).hom.app (sec(P, false).obj a)) β₀ ∧
      HEq (tot(M.toStrongTrans).map ((coGrothendieckMapIso (nativeScalarZero LP)).hom.app a) ≫
          (coGrothendieckMapIso (totalStackZeroComparison LP LQ M K).1).hom.app
            ((map (totalStackProj P)).obj a))
        (β₀ ≫ (coGrothendieckMapIso (nativeScalarZero LQ)).hom.app
          (tot(M.toStrongTrans).obj a)) := by
  have hw : scal(M.toStrongTrans).obj (sec(P, false).obj a) =
      sec(Q, false).obj (tot(M.toStrongTrans).obj a) := rfl
  refine ⟨(𝓑).hom.app (sec(P, false).obj a), HEq.rfl,
    (heq_of_eq (totalScalarZero_law LP LQ M K a)).trans ?_⟩
  exact scalarCompHEq (congrArg act(LQ).obj hw) rfl HEq.rfl HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The zero law of an intertwiner at an arbitrary scalar point that is identified with the
canonical point at the scalar zero. -/
theorem scalarIntertwiner_zero
    (hproj : tot(M.toStrongTrans) ⋙ map (totalStackProj Q) = map (totalStackProj P))
    {x : dom(P)} {y : dom(Q)} {a₀ a₁ a₂ : (totalStack P).CoGrothendieck}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} {x₅ : X.CoGrothendieck}
    (p : pr(P).obj x ⟶ a₀) (t : b.obj v₀ ≅ tot(M.toStrongTrans).obj a₀)
    (q : b.obj v₀ ≅ pr(Q).obj y)
    (n : v₁ ⟶ v₂) (l : v₂ ⟶ v₅) (m : v₁ ⟶ v₃) (o : v₃ ⟶ v₄) (i : v₄ ⟶ v₅)
    {x₄ : X.CoGrothendieck}
    (c₅ : b.obj v₅ ⟶ (map (scalarZeroSection LQ)).obj x₅) [Mono c₅]
    (c₄ : b.obj v₄ ⟶ (map (scalarZeroSection LQ)).obj x₄)
    (θ : x₄ ⟶ x₅) (hi : b.map i ≫ c₅ = c₄ ≫ (map (scalarZeroSection LQ)).map θ)
    (ρ : x₄ ⟶ (map (totalStackProj Q)).obj (b.obj v₀))
    (π : x₅ ≅ (map (totalStackProj P)).obj a₀)
    (hθ : θ = ρ ≫ (map (totalStackProj Q)).map t.hom ≫ (eqToIso hproj).hom.app a₀ ≫ π.inv)
    (w : b.obj v₃ ⟶ act(LQ).obj y) (j : a₁ ⟶ act(LP).obj x) (ν : a₁ ⟶ a₂)
    (c₀ : a₂ ⟶ (map (scalarZeroSection LP)).obj x₅)
    (τ₁ : b.obj v₁ ⟶ tot(M.toStrongTrans).obj a₁) (τ₂ : b.obj v₂ ⟶ tot(M.toStrongTrans).obj a₂)
    (hτ : b.map n ≫ τ₂ = τ₁ ≫ tot(M.toStrongTrans).map ν)
    (hl : b.map l ≫ c₅ = τ₂ ≫ tot(M.toStrongTrans).map c₀ ≫
      (coGrothendieckMapIso (totalStackZeroComparison LP LQ M K).1).hom.app x₅)
    (σ : a₀ ⟶ pr(P).obj (sec(P, false).obj a₀)) (hσ : σ = 𝟙 a₀)
    (σ' : b.obj v₀ ⟶ pr(Q).obj (sec(Q, false).obj (b.obj v₀))) (hσ' : σ' = 𝟙 (b.obj v₀))
    (ζ : act(LP).obj (sec(P, false).obj a₀) ⟶
      (map (scalarZeroSection LP)).obj ((map (totalStackProj P)).obj a₀))
    (hζ : ζ = (coGrothendieckMapIso (nativeScalarZero LP)).hom.app a₀)
    (ζ' : act(LQ).obj (sec(Q, false).obj (b.obj v₀)) ⟶
      (map (scalarZeroSection LQ)).obj ((map (totalStackProj Q)).obj (b.obj v₀)))
    (hζ' : ζ' = (coGrothendieckMapIso (nativeScalarZero LQ)).hom.app (b.obj v₀))
    (hc : ∃ e : scal(M.toStrongTrans).obj x ≅ y,
      pr(Q).map e.hom = tot(M.toStrongTrans).map p ≫ t.inv ≫ q.hom ∧
      b.map m ≫ w = τ₁ ≫ tot(M.toStrongTrans).map j ≫ (𝓑).hom.app x ≫ act(LQ).map e.hom)
    (hu : ∃ u : x ≅ sec(P, false).obj a₀, pr(P).map u.hom = p ≫ σ ∧
      j ≫ act(LP).map u.hom ≫ ζ = ν ≫ c₀ ≫ (map (scalarZeroSection LP)).map π.hom)
    (hv : ∃ v : y ≅ sec(Q, false).obj (b.obj v₀), pr(Q).map v.hom = q.inv ≫ σ' ∧
      w ≫ act(LQ).map v.hom ≫ ζ' = b.map o ≫ c₄ ≫ (map (scalarZeroSection LQ)).map ρ) :
    n ≫ l = m ≫ o ≫ i := by
  have hpr : pr(Q).Faithful := (exists_scalarPointMaps (R := R) (X := X) (P := Q)).1
  subst hζ hζ'
  obtain ⟨s, hs⟩ : ∃ s : scal(M.toStrongTrans).obj (sec(P, false).obj a₀) ⟶
      sec(Q, false).obj (b.obj v₀), HEq s (sec(Q, false).map t.inv) := ⟨sec(Q, false).map t.inv, HEq.rfl⟩
  have hw : scal(M.toStrongTrans).obj (sec(P, false).obj a₀) =
      sec(Q, false).obj (tot(M.toStrongTrans).obj a₀) := rfl
  exact totalPoint_zero (nativeScalarAction LP) (nativeScalarAction LQ)
    (totalStackMorphism M.toStrongTrans) (scalarDomainMorphism (R := R) M.toStrongTrans)
    (totalStackEquivariance LP LQ M K) pr(Q) b pr(P) (scalarSection (R := R) (P := P) false)
    (scalarSection (R := R) (P := Q) false) (scalarZeroSection LP) (scalarZeroSection LQ)
    (totalStackZeroComparison LP LQ M K).1 (totalStackProj P) (totalStackProj Q)
    (nativeScalarZero LP) (nativeScalarZero LQ) hproj t hw s hs
    (scalarZero_pointLaw LP LQ M K a₀) _ _ _
    (scalarPoints_triangle M.toStrongTrans false p t.inv q σ hσ σ' hσ' s hs)
    n l m o i c₅ c₄ θ hi ρ π hθ w j ν c₀ τ₁ τ₂ hτ hl hc hu hv

end HodgeAtoms.Stack
