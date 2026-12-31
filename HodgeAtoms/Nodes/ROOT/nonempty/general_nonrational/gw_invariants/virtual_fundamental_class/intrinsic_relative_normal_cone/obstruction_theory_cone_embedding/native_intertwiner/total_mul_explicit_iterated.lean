module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_transfer
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.cell_fibre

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

local notation "pt(" E ", " x ", " t ")" =>
  (⟨(x).base, CategoricalPullback.mk (Discrete.mk t, (x).fiber.base) (x).fiber (Iso.refl _)⟩ :
    dom(E))

/-- The iterated law at arbitrary scalar-domain points: the inclusion of the scalar-point
arrow given by the equivariance component at a source point projects to the equivariance
comparison at that point, up to the two projection identifications and the identity
coefficient. The endpoint equalities identify the scalar-domain points with the inclusions of
the scalar points for the equivariance component endpoints. -/
theorem totalScalarMul_explicit_iterated
    {σ : ∀ y : dom(P), pr(Q).obj ((Sₘ).obj y) ⟶ (Tₘ).obj (pr(P).obj y)}
    {β : ∀ y : dom(P), (Tₘ).obj (act(LP).obj y) ⟶ act(LQ).obj ((Sₘ).obj y)}
    (hσ : ∀ y, σ y = 𝟙 ((Tₘ).obj (pr(P).obj y)))
    (hβ : ∀ y, HEq (β y) ((𝓑).hom.app y))
    {c : dom(P)} {s : R.obj (op c.base)} {nP : dom(P)} {nQ : dom(Q)}
    {i : (Sₘ).obj nP ⟶ nQ}
    (hi : HEq i ((ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) c.base).map
      (scalarPointMap ⟨op c.base⟩ s
        (((totalStackEquivariance LP LQ M K).hom.as.app ⟨op c.base⟩).toNatTrans.app c.fiber))))
    (hx : (Sₘ).obj nP = (ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) c.base).obj
      (CategoricalPullback.mk (Discrete.mk s,
        (((nativeScalarAction LP ≫ totalStackMorphism M.toStrongTrans).app
          ⟨op c.base⟩).toFunctor.obj c.fiber).base)
        (((nativeScalarAction LP ≫ totalStackMorphism M.toStrongTrans).app
          ⟨op c.base⟩).toFunctor.obj c.fiber) (Iso.refl _)))
    (hy : nQ = (ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) c.base).obj
      (CategoricalPullback.mk (Discrete.mk s,
        (((scalarDomainMorphism (R := R) M.toStrongTrans ≫ nativeScalarAction LQ).app
          ⟨op c.base⟩).toFunctor.obj c.fiber).base)
        (((scalarDomainMorphism (R := R) M.toStrongTrans ≫ nativeScalarAction LQ).app
          ⟨op c.base⟩).toFunctor.obj c.fiber) (Iso.refl _)))
    {hnP : (act(LP)).obj c = pr(P).obj nP}
    {hnQ : (act(LQ)).obj ((Sₘ).obj c) = pr(Q).obj nQ} :
    pr(Q).map i =
      σ nP ≫ (Tₘ).map (eqToIso hnP).inv ≫ β c ≫ eqToHom hnQ := by
  exact eq_conj_of_heq (Tₘ) rfl hnP hnQ (heq_of_eq (hσ nP))
    ((heq_map_scalarPointMap_equivariance (totalStackEquivariance LP LQ M K) hx hy hi).trans
      (hβ c).symm)

end HodgeAtoms.Stack
