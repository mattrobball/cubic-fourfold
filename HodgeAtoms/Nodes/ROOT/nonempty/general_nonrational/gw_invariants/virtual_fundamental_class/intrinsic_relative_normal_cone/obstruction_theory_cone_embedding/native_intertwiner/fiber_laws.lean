module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.scalar_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.section_arrows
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
  {S : Type u₀} [Category.{v₀} S]
  {E E' : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{w₀, x₀}} (φ : E ⟶ E')
  {a : E.CoGrothendieck ⥤ (totalStack P).CoGrothendieck}
  {b : E'.CoGrothendieck ⥤ (totalStack Q).CoGrothendieck} [b.Faithful]
  (τ : map φ ⋙ b ≅ a ⋙ tot(M.toStrongTrans))

local notation "𝓑" => coGrothendieckMapIso (totalStackEquivariance LP LQ M K)
local notation "im(" T ", " x ")" => ((φ).app ⟨op T⟩).toFunctor.obj x

/-- The unit law of an intertwiner in the fibre over one test object. -/
theorem fiberIntertwiner_unit {T : S} {z z₁ : E.obj ⟨op T⟩} (α : z ⟶ z₁) {y₁ : E'.obj ⟨op T⟩}
    (m : im(T, z₁) ⟶ y₁) (o : im(T, z) ⟶ y₁)
    (u : ScalarActionComparisonAt pr(P) act(LP) (a.obj ((ι E T).obj z)) (a.obj ((ι E T).obj z₁)))
    (v : ScalarActionComparisonAt pr(Q) act(LQ) (b.obj ((ι E' T).obj im(T, z)))
      (b.obj ((ι E' T).obj y₁)))
    {σ : a.obj ((ι E T).obj z) ⟶ pr(P).obj (sec(P, true).obj (a.obj ((ι E T).obj z)))}
    (hσ : σ = 𝟙 (a.obj ((ι E T).obj z)))
    {σ' : b.obj ((ι E' T).obj im(T, z)) ⟶
      pr(Q).obj (sec(Q, true).obj (b.obj ((ι E' T).obj im(T, z))))}
    (hσ' : σ' = 𝟙 (b.obj ((ι E' T).obj im(T, z))))
    {η : a.obj ((ι E T).obj z) ⟶ act(LP).obj (sec(P, true).obj (a.obj ((ι E T).obj z)))}
    (hη : η = (coGrothendieckMapIso (nativeScalarOne LP)).hom.app (a.obj ((ι E T).obj z)))
    {η' : b.obj ((ι E' T).obj im(T, z)) ⟶
      act(LQ).obj (sec(Q, true).obj (b.obj ((ι E' T).obj im(T, z))))}
    (hη' : η' = (coGrothendieckMapIso (nativeScalarOne LQ)).hom.app (b.obj ((ι E' T).obj im(T, z))))
    (hc : ∃ e : scal(M.toStrongTrans).obj u.point ≅ v.point,
      pr(Q).map e.hom = tot(M.toStrongTrans).map u.projection.inv ≫
        τ.inv.app ((ι E T).obj z) ≫ v.projection.hom ∧
      b.map ((ι E' T).map m) ≫ v.action.hom = τ.hom.app ((ι E T).obj z₁) ≫
        tot(M.toStrongTrans).map u.action.hom ≫ (𝓑).hom.app u.point ≫ act(LQ).map e.hom)
    (hu : ∃ e : u.point ≅ sec(P, true).obj (a.obj ((ι E T).obj z)),
      pr(P).map e.hom = u.projection.inv ≫ σ ∧
      a.map ((ι E T).map α) ≫ u.action.hom ≫ act(LP).map e.hom = η)
    (hv : ∃ e : v.point ≅ sec(Q, true).obj (b.obj ((ι E' T).obj im(T, z))),
      pr(Q).map e.hom = v.projection.inv ≫ σ' ∧
      b.map ((ι E' T).map o) ≫ v.action.hom ≫ act(LQ).map e.hom = η') :
    (φ.app ⟨op T⟩).toFunctor.map α ≫ m = o := by
  obtain ⟨c, hc₀, hc₁⟩ := fiberComparison_iso φ τ z
  rw [← hc₁] at hc
  have : (ι E' T).Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  refine (ι E' T).map_injective (((ι E' T).map_comp _ _).trans ?_)
  exact scalarIntertwiner_unit LP LQ M K b u.projection.inv c v.projection
    (a.map ((ι E T).map α)) u.action.hom _ _ _ v.action.hom (τ.hom.app ((ι E T).obj z₁))
    ((fiberComparison_natural φ τ α).trans
      (congrArg (· ≫ tot(M.toStrongTrans).map (a.map ((ι E T).map α))) hc₀.symm))
    σ hσ σ' hσ' η hη η' hη' hc hu hv

/-- Naturality of an intertwiner between the fibres over two test objects. -/
theorem fiberIntertwiner_natural {T' T : S} (f : T' ⟶ T) {z z₁ : E.obj ⟨op T⟩}
    {z₁' : E.obj ⟨op T'⟩} (ρ : z₁' ⟶ (E.map f.op.toLoc).toFunctor.obj z₁)
    {y₁ : E'.obj ⟨op T⟩} {y₁' : E'.obj ⟨op T'⟩} (κ : y₁' ⟶ (E'.map f.op.toLoc).toFunctor.obj y₁)
    (m : im(T, z₁) ⟶ y₁) (m' : im(T', z₁') ⟶ y₁')
    (u : ScalarActionComparisonAt pr(P) act(LP) (a.obj ((ι E T).obj z)) (a.obj ((ι E T).obj z₁)))
    (u' : ScalarActionComparisonAt pr(P) act(LP)
      (a.obj ((ι E T').obj ((E.map f.op.toLoc).toFunctor.obj z))) (a.obj ((ι E T').obj z₁')))
    (v : ScalarActionComparisonAt pr(Q) act(LQ) (b.obj ((ι E' T).obj im(T, z)))
      (b.obj ((ι E' T).obj y₁)))
    (v' : ScalarActionComparisonAt pr(Q) act(LQ)
      (b.obj ((ι E' T').obj im(T', (E.map f.op.toLoc).toFunctor.obj z)))
      (b.obj ((ι E' T').obj y₁')))
    (hu : ∃ g : u'.point ⟶ u.point,
      pr(P).map g ≫ u.projection.inv = u'.projection.inv ≫
        a.map (⟨f, 𝟙 ((E.map f.op.toLoc).toFunctor.obj z)⟩ :
          (ι E T').obj ((E.map f.op.toLoc).toFunctor.obj z) ⟶ (ι E T).obj z) ∧
      a.map (⟨f, ρ⟩ : (ι E T').obj z₁' ⟶ (ι E T).obj z₁) ≫ u.action.hom =
        u'.action.hom ≫ act(LP).map g)
    (hv : ∃ g : v'.point ⟶ v.point,
      v'.projection.hom ≫ pr(Q).map g =
        b.map (⟨f, (φ.naturality f.op.toLoc).hom.toNatTrans.app z⟩ :
          (ι E' T').obj im(T', (E.map f.op.toLoc).toFunctor.obj z) ⟶ (ι E' T).obj im(T, z)) ≫
          v.projection.hom ∧
      b.map (⟨f, κ⟩ : (ι E' T').obj y₁' ⟶ (ι E' T).obj y₁) ≫ v.action.hom =
        v'.action.hom ≫ act(LQ).map g)
    (hc : ∃ e : scal(M.toStrongTrans).obj u.point ≅ v.point,
      pr(Q).map e.hom = tot(M.toStrongTrans).map u.projection.inv ≫
        τ.inv.app ((ι E T).obj z) ≫ v.projection.hom ∧
      b.map ((ι E' T).map m) ≫ v.action.hom = τ.hom.app ((ι E T).obj z₁) ≫
        tot(M.toStrongTrans).map u.action.hom ≫ (𝓑).hom.app u.point ≫ act(LQ).map e.hom)
    (hc' : ∃ e : scal(M.toStrongTrans).obj u'.point ≅ v'.point,
      pr(Q).map e.hom = tot(M.toStrongTrans).map u'.projection.inv ≫
        τ.inv.app ((ι E T').obj ((E.map f.op.toLoc).toFunctor.obj z)) ≫ v'.projection.hom ∧
      b.map ((ι E' T').map m') ≫ v'.action.hom = τ.hom.app ((ι E T').obj z₁') ≫
        tot(M.toStrongTrans).map u'.action.hom ≫ (𝓑).hom.app u'.point ≫ act(LQ).map e.hom) :
    m' ≫ κ = (φ.app ⟨op T'⟩).toFunctor.map ρ ≫
      (φ.naturality f.op.toLoc).hom.toNatTrans.app z₁ ≫ (E'.map f.op.toLoc).toFunctor.map m := by
  obtain ⟨g, hg₁, hg₂⟩ := hu
  obtain ⟨k, hk₁, hk₂⟩ := hv
  refine (coGrothendieck_fiber_square E' f m' m κ ((φ.app ⟨op T'⟩).toFunctor.map ρ ≫
    (φ.naturality f.op.toLoc).hom.toNatTrans.app z₁) ?_).trans (Category.assoc _ _ _)
  exact scalarIntertwiner_natural LP LQ M K b g k u'.projection.inv u.projection.inv _ hg₁
    u'.action.hom u.action.hom _ hg₂ (τ.inv.app ((ι E T').obj ((E.map f.op.toLoc).toFunctor.obj z)))
    (τ.inv.app ((ι E T).obj z)) _
    (overComparison_inv_natural φ τ f z) v'.projection.hom v.projection.hom hk₁ _ _ _ _
    v'.action.hom v.action.hom hk₂ (τ.hom.app ((ι E T').obj z₁')) (τ.hom.app ((ι E T).obj z₁))
    (overComparison_natural φ τ f ρ)
    hc' hc

end HodgeAtoms.Stack
