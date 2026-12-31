module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.mul_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.scalar_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.cell_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_squares
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map ι)

namespace HodgeAtoms.Stack

universe v₀ u₀ w₀ x₀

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

variable {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (M : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ M)
  {S : Type u₀} [Category.{v₀} S]
  {E E' : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{w₀, x₀}} (φ : E ⟶ E')
  {a : E.CoGrothendieck ⥤ (totalStack P).CoGrothendieck}
  {b : E'.CoGrothendieck ⥤ (totalStack Q).CoGrothendieck} [b.Faithful]
  (τ : map φ ⋙ b ≅ a ⋙ tot(M.toStrongTrans))

local notation "𝓑" => coGrothendieckMapIso (totalStackEquivariance LP LQ M K)
local notation "im(" T ", " x ")" => ((φ).app ⟨op T⟩).toFunctor.obj x

/-- The multiplication law of an intertwiner in the fibre over one test object. -/
theorem fiberIntertwiner_mul {T : S} {z zt zst zss : E.obj ⟨op T⟩} (α : zst ⟶ zss)
    {yt yst ys yss : E'.obj ⟨op T⟩} (α' : yst ⟶ yss) (κ : ys ⟶ yss)
    (mt : im(T, zt) ⟶ yt) (mst : im(T, zst) ⟶ yst) (ms : im(T, zss) ⟶ ys)
    (ut : ScalarActionComparisonAt pr(P) act(LP) (a.obj ((ι E T).obj z)) (a.obj ((ι E T).obj zt)))
    (ust : ScalarActionComparisonAt pr(P) act(LP) (a.obj ((ι E T).obj z)) (a.obj ((ι E T).obj zst)))
    (us : ScalarActionComparisonAt pr(P) act(LP) (a.obj ((ι E T).obj zt)) (a.obj ((ι E T).obj zss)))
    (vt : ScalarActionComparisonAt pr(Q) act(LQ) (b.obj ((ι E' T).obj im(T, z)))
      (b.obj ((ι E' T).obj yt)))
    (vst : ScalarActionComparisonAt pr(Q) act(LQ) (b.obj ((ι E' T).obj im(T, z)))
      (b.obj ((ι E' T).obj yst)))
    (vs' : ScalarActionComparisonAt pr(Q) act(LQ) (b.obj ((ι E' T).obj im(T, zt)))
      (b.obj ((ι E' T).obj ys)))
    (vs : ScalarActionComparisonAt pr(Q) act(LQ) (b.obj ((ι E' T).obj yt))
      (b.obj ((ι E' T).obj yss)))
    (hk : ∃ k : vs'.point ⟶ vs.point,
      b.map ((ι E' T).map mt) ≫ vs.projection.hom = vs'.projection.hom ≫ pr(Q).map k ∧
      b.map ((ι E' T).map κ) ≫ vs.action.hom = vs'.action.hom ≫ act(LQ).map k)
    (hPQ : ∃ (r : R.obj (op ut.point.base)) (r' : R.obj (op vt.point.base)),
      (∀ e : scal(M.toStrongTrans).obj ut.point ≅ vt.point,
        pr(Q).map e.hom = tot(M.toStrongTrans).map ut.projection.inv ≫
          τ.inv.app ((ι E T).obj z) ≫ vt.projection.hom →
        R.map e.hom.base.op r' = r) ∧
      scalarMultiplicationComparisonPasting ut ust us (a.map ((ι E T).map α))
        (nativeScalarMultiplicationAt LP ut.point r) ∧
      scalarMultiplicationComparisonPasting vt vst vs (b.map ((ι E' T).map α'))
        (nativeScalarMultiplicationAt LQ vt.point r'))
    (hct : ∃ e : scal(M.toStrongTrans).obj ut.point ≅ vt.point,
      pr(Q).map e.hom = tot(M.toStrongTrans).map ut.projection.inv ≫
        τ.inv.app ((ι E T).obj z) ≫ vt.projection.hom ∧
      b.map ((ι E' T).map mt) ≫ vt.action.hom = τ.hom.app ((ι E T).obj zt) ≫
        tot(M.toStrongTrans).map ut.action.hom ≫ (𝓑).hom.app ut.point ≫ act(LQ).map e.hom)
    (hcst : ∃ e : scal(M.toStrongTrans).obj ust.point ≅ vst.point,
      pr(Q).map e.hom = tot(M.toStrongTrans).map ust.projection.inv ≫
        τ.inv.app ((ι E T).obj z) ≫ vst.projection.hom ∧
      b.map ((ι E' T).map mst) ≫ vst.action.hom = τ.hom.app ((ι E T).obj zst) ≫
        tot(M.toStrongTrans).map ust.action.hom ≫ (𝓑).hom.app ust.point ≫ act(LQ).map e.hom)
    (hcs : ∃ e : scal(M.toStrongTrans).obj us.point ≅ vs'.point,
      pr(Q).map e.hom = tot(M.toStrongTrans).map us.projection.inv ≫
        τ.inv.app ((ι E T).obj zt) ≫ vs'.projection.hom ∧
      b.map ((ι E' T).map ms) ≫ vs'.action.hom = τ.hom.app ((ι E T).obj zss) ≫
        tot(M.toStrongTrans).map us.action.hom ≫ (𝓑).hom.app us.point ≫ act(LQ).map e.hom) :
    mst ≫ α' = (φ.app ⟨op T⟩).toFunctor.map α ≫ ms ≫ κ := by
  have : (ι E' T).Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  refine (ι E' T ⋙ b).map_injective (((ι E' T ⋙ b).map_comp _ _).trans (Eq.trans ?_
    (mapTriple (ι E' T ⋙ b) rfl)))
  obtain ⟨σ, σ', hσ, hσ', i₁, i₂, nσ⟩ := exists_pointFamily (R := R) M.toStrongTrans
  obtain ⟨β, hβ, nβ⟩ := exists_cellFamily _ _ _ _ (totalStackEquivariance LP LQ M K)
  obtain ⟨r, r', hr, hP, hQ⟩ := hPQ
  obtain ⟨et, t₁, t₂⟩ := hct
  obtain ⟨est, st₁, st₂⟩ := hcst
  obtain ⟨es, s₁, s₂⟩ := hcs
  exact scalarIntertwiner_mul LP LQ M K hσ hσ' hβ i₁ i₂ nσ nβ ut ust us vt vst vs' vs
    (τ.inv.app ((ι E T).obj z)) (τ.hom.app ((ι E T).obj zt)) (τ.inv.app ((ι E T).obj zt))
    (τ.inv_hom_id_app _) (τ.hom.app ((ι E T).obj zst)) (τ.hom.app ((ι E T).obj zss)) _ _ _ _ _ _ _
    (fiberComparison_natural φ τ α) hk hP hQ et (hr et t₁)
    (pointFamily_comp M.toStrongTrans hσ _ _ t₁) (comp_cellFamily _ _ _ _ _ hβ _ _ _ t₂)
    ⟨est, pointFamily_comp M.toStrongTrans hσ _ _ st₁, comp_cellFamily _ _ _ _ _ hβ _ _ _ st₂⟩
    ⟨es, pointFamily_comp M.toStrongTrans hσ _ _ s₁, comp_cellFamily _ _ _ _ _ hβ _ _ _ s₂⟩

end HodgeAtoms.Stack
