module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.scalar_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.composite_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_squares
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map mapCompIso ι)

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
  {E E' F : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{w₀, x₀}} (φ : E ⟶ E')
  {a : E.CoGrothendieck ⥤ (totalStack P).CoGrothendieck}
  {b : E'.CoGrothendieck ⥤ (totalStack Q).CoGrothendieck} [b.Faithful]
  (τ : map φ ⋙ b ≅ a ⋙ tot(M.toStrongTrans))

local notation "𝓑" => coGrothendieckMapIso (totalStackEquivariance LP LQ M K)
local notation "im(" T ", " x ")" => ((φ).app ⟨op T⟩).toFunctor.obj x

local notation "at(" α ", " T ")" => ((α).app ⟨op T⟩).toFunctor
local notation "cell(" σ ", " T ")" => ((σ).hom.as.app ⟨op T⟩).toNatTrans.app
local notation "zero(" L ")" => map (scalarZeroSection L)

/-- The zero law of an intertwiner in the fibre over one test object. -/
theorem fiberIntertwiner_zero
    {πN : E ⟶ F} {πV : E' ⟶ F} {zA : F ⟶ E} {zB : F ⟶ E'} {bc : F.CoGrothendieck ⥤ X.CoGrothendieck}
    (projA : map πN ⋙ bc ≅ a ⋙ map (totalStackProj P))
    (projB : map πV ⋙ bc ≅ b ⋙ map (totalStackProj Q))
    (zeroA : map zA ⋙ a ≅ bc ⋙ zero(LP)) (zeroB : map zB ⋙ b ≅ bc ⋙ zero(LQ))
    (hproj : tot(M.toStrongTrans) ⋙ map (totalStackProj Q) = map (totalStackProj P))
    (θ : map (φ ≫ πV) ⋙ bc ≅ map πN ⋙ bc) (ζ : map (zA ≫ φ) ⋙ b ≅ map zB ⋙ b)
    (hθ : θ = Functor.isoWhiskerRight (mapCompIso φ πV) bc ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (map φ) projB ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ (map (totalStackProj Q)) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft a (eqToIso hproj) ≪≫ projA.symm)
    (hζ : ζ = Functor.isoWhiskerRight (mapCompIso zA φ) b ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (map zA) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight zeroA tot(M.toStrongTrans) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft bc ((mapCompIso (scalarZeroSection LP)
        (totalStackMorphism M.toStrongTrans)).symm ≪≫
          coGrothendieckMapIso (totalStackZeroComparison LP LQ M K).1) ≪≫ zeroB.symm)
    (overX : φ ≫ πV ≅ πN) (zeroMod : zA ≫ φ ≅ zB)
    (hoverX : ∀ x, bc.map (totalModificationComponent overX x).hom = θ.hom.app x)
    (hzeroMod : ∀ x, b.map (totalModificationComponent zeroMod x).hom = ζ.hom.app x)
    {T : S} {z z₁ : E.obj ⟨op T⟩} (α : z₁ ⟶ at(zA, T).obj (at(πN, T).obj z))
    {y₁ : E'.obj ⟨op T⟩} (m : im(T, z₁) ⟶ y₁) (o : y₁ ⟶ at(zB, T).obj (at(πV, T).obj im(T, z)))
    (u : ScalarActionComparisonAt pr(P) act(LP) (a.obj ((ι E T).obj z)) (a.obj ((ι E T).obj z₁)))
    (v : ScalarActionComparisonAt pr(Q) act(LQ) (b.obj ((ι E' T).obj im(T, z)))
      (b.obj ((ι E' T).obj y₁)))
    {σ : a.obj ((ι E T).obj z) ⟶ pr(P).obj (sec(P, false).obj (a.obj ((ι E T).obj z)))}
    (hσ : σ = 𝟙 (a.obj ((ι E T).obj z)))
    {σ' : b.obj ((ι E' T).obj im(T, z)) ⟶
      pr(Q).obj (sec(Q, false).obj (b.obj ((ι E' T).obj im(T, z))))}
    (hσ' : σ' = 𝟙 (b.obj ((ι E' T).obj im(T, z))))
    {η : act(LP).obj (sec(P, false).obj (a.obj ((ι E T).obj z))) ⟶
      zero(LP).obj ((map (totalStackProj P)).obj (a.obj ((ι E T).obj z)))}
    (hη : η = (coGrothendieckMapIso (nativeScalarZero LP)).hom.app (a.obj ((ι E T).obj z)))
    {η' : act(LQ).obj (sec(Q, false).obj (b.obj ((ι E' T).obj im(T, z)))) ⟶
      zero(LQ).obj ((map (totalStackProj Q)).obj (b.obj ((ι E' T).obj im(T, z))))}
    (hη' : η' = (coGrothendieckMapIso (nativeScalarZero LQ)).hom.app (b.obj ((ι E' T).obj im(T, z))))
    (hc : ∃ e : scal(M.toStrongTrans).obj u.point ≅ v.point,
      pr(Q).map e.hom = tot(M.toStrongTrans).map u.projection.inv ≫
        τ.inv.app ((ι E T).obj z) ≫ v.projection.hom ∧
      b.map ((ι E' T).map m) ≫ v.action.hom = τ.hom.app ((ι E T).obj z₁) ≫
        tot(M.toStrongTrans).map u.action.hom ≫ (𝓑).hom.app u.point ≫ act(LQ).map e.hom)
    (hu : ∃ e : u.point ≅ sec(P, false).obj (a.obj ((ι E T).obj z)),
      pr(P).map e.hom = u.projection.inv ≫ σ ∧
      u.action.hom ≫ act(LP).map e.hom ≫ η =
        a.map ((ι E T).map α) ≫ zeroA.hom.app ((map πN).obj ((ι E T).obj z)) ≫
          zero(LP).map (projA.hom.app ((ι E T).obj z)))
    (hv : ∃ e : v.point ≅ sec(Q, false).obj (b.obj ((ι E' T).obj im(T, z))),
      pr(Q).map e.hom = v.projection.inv ≫ σ' ∧
      v.action.hom ≫ act(LQ).map e.hom ≫ η' =
        b.map ((ι E' T).map o) ≫ zeroB.hom.app ((map πV).obj ((ι E' T).obj im(T, z))) ≫
          zero(LQ).map (projB.hom.app ((ι E' T).obj im(T, z)))) :
    at(φ, T).map α ≫ cell(zeroMod, T) (at(πN, T).obj z) =
      m ≫ o ≫ at(zB, T).map (cell(overX, T) z) := by
  obtain ⟨c, hc₀, hc₁⟩ := fiberComparison_iso φ τ z
  rw [← hc₁] at hc
  have hθ' := fiberProjectionCell τ projB hproj projA hθ overX hoverX z c hc₀
  have hl := fiberZeroCell τ zeroA (coGrothendieckMapIso (totalStackZeroComparison LP LQ M K).1)
    zeroB hζ zeroMod hzeroMod (at(πN, T).obj z)
  have hx := fiberZero_natural zeroB (cell(overX, T) z)
  obtain ⟨c₅, hm, h₅⟩ := fiberComponent_mono zeroB (at(πN, T).obj z)
  rw [h₅] at hl hx
  have hT := scalarIntertwiner_zero LP LQ M K b hproj u.projection.inv c v.projection
    ((ι E' T).map (at(φ, T).map α)) ((ι E' T).map (cell(zeroMod, T) (at(πN, T).obj z)))
    ((ι E' T).map m) ((ι E' T).map o) ((ι E' T).map (at(zB, T).map (cell(overX, T) z)))
    c₅ (zeroB.hom.app ((map πV).obj ((ι E' T).obj im(T, z))))
    (bc.map ((ι F T).map (cell(overX, T) z))) hx (projB.hom.app ((ι E' T).obj im(T, z)))
    (projA.app ((ι E T).obj z)) hθ' v.action.hom u.action.hom (a.map ((ι E T).map α))
    (zeroA.hom.app ((map πN).obj ((ι E T).obj z))) (τ.hom.app ((ι E T).obj z₁))
    (τ.hom.app ((ι E T).obj (at(zA, T).obj (at(πN, T).obj z)))) (fiberComparison_natural φ τ α) hl
    σ hσ σ' hσ' η hη η' hη' hc hu hv
  have : (ι E' T).Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  exact (ι E' T).map_injective (((ι E' T).map_comp _ _).trans (hT.trans
    ((congrArg (_ ≫ ·) ((ι E' T).map_comp _ _)).symm.trans ((ι E' T).map_comp _ _).symm)))

end HodgeAtoms.Stack
