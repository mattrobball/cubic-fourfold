module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.mul_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_point

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map ι)

namespace HodgeAtoms.Stack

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
local notation "mult(" L ", " p ", " r ")" => nativeScalarMultiplicationAt L p r

variable {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (M : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ M)

local notation "𝓑" => coGrothendieckMapIso (totalStackEquivariance LP LQ M K)
local notation "Tₘ" => tot(M.toStrongTrans)
local notation "Sₘ" => scal(M.toStrongTrans)

/-- The multiplication law of an intertwiner at arbitrary scalar points: the comparisons at the
scalars `t`, `s * t` and `s`, and the multiplication clauses on both sides, give the law. The
families `σ`, `σ'` and `β` name the identifications of the acted-on objects and the scalar
comparison. -/
theorem scalarIntertwiner_mul
    {σ : ∀ y : dom(P), pr(Q).obj ((Sₘ).obj y) ⟶ (Tₘ).obj (pr(P).obj y)}
    {σ' : ∀ y : dom(P), (Tₘ).obj (pr(P).obj y) ⟶ pr(Q).obj ((Sₘ).obj y)}
    {β : ∀ y : dom(P), (Tₘ).obj (act(LP).obj y) ⟶ act(LQ).obj ((Sₘ).obj y)}
    (hσ : ∀ y, σ y = 𝟙 ((Tₘ).obj (pr(P).obj y))) (hσ' : ∀ y, σ' y = 𝟙 ((Tₘ).obj (pr(P).obj y)))
    (hβ : ∀ y, HEq (β y) ((𝓑).hom.app y)) (i₁ : ∀ y, σ y ≫ σ' y = 𝟙 _)
    (i₂ : ∀ y, σ' y ≫ σ y = 𝟙 _)
    (nσ : ∀ {y z : dom(P)} (k : y ⟶ z),
      pr(Q).map ((Sₘ).map k) ≫ σ z = σ y ≫ (Tₘ).map (pr(P).map k))
    (nβ : ∀ {y z : dom(P)} (k : y ⟶ z),
      (Tₘ).map (act(LP).map k) ≫ β z = β y ≫ act(LQ).map ((Sₘ).map k))
    {x xt xst xss : (totalStack P).CoGrothendieck}
    {y yt' yt yst ys yss nst nss : (totalStack Q).CoGrothendieck}
    (ut : ScalarActionComparisonAt pr(P) act(LP) x xt)
    (ust : ScalarActionComparisonAt pr(P) act(LP) x xst)
    (us : ScalarActionComparisonAt pr(P) act(LP) xt xss)
    (vt : ScalarActionComparisonAt pr(Q) act(LQ) y yt)
    (vst : ScalarActionComparisonAt pr(Q) act(LQ) y yst)
    (vs' : ScalarActionComparisonAt pr(Q) act(LQ) yt' ys)
    (vs : ScalarActionComparisonAt pr(Q) act(LQ) yt yss)
    (τ₀ : (Tₘ).obj x ⟶ y) (τt : yt' ⟶ (Tₘ).obj xt) (τt' : (Tₘ).obj xt ⟶ yt')
    (hτt : τt' ≫ τt = 𝟙 _) (τst : nst ⟶ (Tₘ).obj xst) (τss : nss ⟶ (Tₘ).obj xss)
    (mt : yt' ⟶ yt) (mst : nst ⟶ yst) (ms : nss ⟶ ys) (κ : ys ⟶ yss)
    (α : xst ⟶ xss) (α' : yst ⟶ yss) (ν : nst ⟶ nss) (hν : ν ≫ τss = τst ≫ (Tₘ).map α)
    (hk : ∃ k : vs'.point ⟶ vs.point,
      mt ≫ vs.projection.hom = vs'.projection.hom ≫ pr(Q).map k ∧
      κ ≫ vs.action.hom = vs'.action.hom ≫ act(LQ).map k)
    {r : R.obj (op ut.point.base)} {r' : R.obj (op vt.point.base)}
    (hP : scalarMultiplicationComparisonPasting ut ust us α (mult(LP, ut.point, r)))
    (hQ : scalarMultiplicationComparisonPasting vt vst vs α' (mult(LQ, vt.point, r')))
    (et : (Sₘ).obj ut.point ≅ vt.point) (hrt : R.map et.hom.base.op r' = r)
    (t₁ : pr(Q).map et.hom = σ ut.point ≫ (Tₘ).map ut.projection.inv ≫ τ₀ ≫ vt.projection.hom)
    (t₂ : mt ≫ vt.action.hom = τt ≫ (Tₘ).map ut.action.hom ≫ β ut.point ≫ act(LQ).map et.hom)
    (hst : ∃ e : (Sₘ).obj ust.point ≅ vst.point,
      pr(Q).map e.hom =
        σ ust.point ≫ (Tₘ).map ust.projection.inv ≫ τ₀ ≫ vst.projection.hom ∧
      mst ≫ vst.action.hom =
        τst ≫ (Tₘ).map ust.action.hom ≫ β ust.point ≫ act(LQ).map e.hom)
    (hs : ∃ e : (Sₘ).obj us.point ≅ vs'.point,
      pr(Q).map e.hom =
        σ us.point ≫ (Tₘ).map us.projection.inv ≫ τt' ≫ vs'.projection.hom ∧
      ms ≫ vs'.action.hom =
        τss ≫ (Tₘ).map us.action.hom ≫ β us.point ≫ act(LQ).map e.hom) :
    mst ≫ α' = ν ≫ ms ≫ κ := by
  have : pr(Q).Faithful := (exists_scalarPointMaps (R := R) (X := X) (P := Q)).1
  obtain ⟨x₀, t₀, c₀, hc₀, ⟨ξ⟩⟩ := exists_canonicalPoint_iso ut.point
  obtain ⟨V₁, I₁, a₁, a₂, a₃⟩ := scalarMultiplication_transport LP ut.point c₀ ξ r rfl
  have h₂ : R.map ξ.hom.base.op r = R.map ((Sₘ).mapIso ξ ≪≫ et).hom.base.op r' := by
    subst hrt
    exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (R.map_comp et.hom.base.op ξ.hom.base.op)) r').symm
  obtain ⟨V₂, I₂, b₁, b₂, b₃⟩ :=
    scalarMultiplication_transport LQ vt.point ((Sₘ).obj c₀) ((Sₘ).mapIso ξ ≪≫ et) r' h₂
  have hsq := mulTransport_square i₁ i₂ nσ nβ ξ et
    (eqToIso (mult(LP, ut.point, r)).productProjection)
    (eqToIso (mult(LP, ut.point, r)).iteratedProjection) (mult(LP, ut.point, r)).cell
    (eqToIso (mult(LP, c₀, R.map ξ.hom.base.op r)).productProjection)
    (eqToIso (mult(LP, c₀, R.map ξ.hom.base.op r)).iteratedProjection)
    (mult(LP, c₀, R.map ξ.hom.base.op r)).cell
    (eqToIso (mult(LQ, vt.point, r')).productProjection)
    (eqToIso (mult(LQ, vt.point, r')).iteratedProjection) (mult(LQ, vt.point, r')).cell
    (eqToIso (mult(LQ, (Sₘ).obj c₀, R.map ξ.hom.base.op r)).productProjection)
    (eqToIso (mult(LQ, (Sₘ).obj c₀, R.map ξ.hom.base.op r)).iteratedProjection)
    (mult(LQ, (Sₘ).obj c₀, R.map ξ.hom.base.op r)).cell
    V₁ I₁ a₁ a₂ a₃ V₂ I₂ b₁ b₂ b₃
    (totalScalarMul_law LP LQ M K hσ hσ' hβ x₀ t₀ hc₀ _ _)
  exact mulLaw i₂ nσ nβ ut ust us vt vst vs' vs τ₀ τt τt' hτt τst τss mt mst ms κ α α' ν hν
    _ _ _ _ _ _ hk (scalarMultiplicationComparisonPasting_exists _ _ _ _ _ hP)
    (scalarMultiplicationComparisonPasting_exists _ _ _ _ _ hQ) et t₁ t₂ hst hs hsq

end HodgeAtoms.Stack
