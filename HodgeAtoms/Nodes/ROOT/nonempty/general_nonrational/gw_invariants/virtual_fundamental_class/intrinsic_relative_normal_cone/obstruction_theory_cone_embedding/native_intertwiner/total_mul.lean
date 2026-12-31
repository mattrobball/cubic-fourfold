module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_explicit_iterated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_cell_at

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

/-- The multiplication law of the scalar comparison, on total categories: at the canonical scalar
point of `x` with scalar `t`, the comparison carries the multiplication data of the source to
those of the target. -/
theorem totalScalarMul_law
    {σ : ∀ y : dom(P), pr(Q).obj ((Sₘ).obj y) ⟶ (Tₘ).obj (pr(P).obj y)}
    {σ' : ∀ y : dom(P), (Tₘ).obj (pr(P).obj y) ⟶ pr(Q).obj ((Sₘ).obj y)}
    {β : ∀ y : dom(P), (Tₘ).obj (act(LP).obj y) ⟶ act(LQ).obj ((Sₘ).obj y)}
    (hσ : ∀ y, σ y = 𝟙 ((Tₘ).obj (pr(P).obj y))) (hσ' : ∀ y, σ' y = 𝟙 ((Tₘ).obj (pr(P).obj y)))
    (hβ : ∀ y, HEq (β y) ((𝓑).hom.app y))
    (x : (totalStack P).CoGrothendieck) (t : R.obj (op x.base)) {c : dom(P)}
    (hc : c = pt(P, x, t)) {rc : R.obj (op c.base)}
    (NP : ScalarMultiplicationAt LP c rc) (NQ : ScalarMultiplicationAt LQ ((Sₘ).obj c) rc) :
    ∃ (v : (Sₘ).obj NP.product ⟶ NQ.product) (i : (Sₘ).obj NP.iterated ⟶ NQ.iterated),
      pr(Q).map v = σ NP.product ≫ (Tₘ).map (eqToIso NP.productProjection).inv ≫ σ' c ≫
        (eqToIso NQ.productProjection).hom ∧
      pr(Q).map i = σ NP.iterated ≫ (Tₘ).map (eqToIso NP.iteratedProjection).inv ≫ β c ≫
        (eqToIso NQ.iteratedProjection).hom ∧
      β NP.product ≫ act(LQ).map v ≫ NQ.cell =
        (Tₘ).map NP.cell ≫ β NP.iterated ≫ act(LQ).map i := by
  subst hc
  obtain ⟨i, hi⟩ := exists_heq_hom
    ((ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) x.base).map
      (scalarPointMap ⟨op x.base⟩ rc
        (((totalStackEquivariance LP LQ M K).hom.as.app ⟨op x.base⟩).toNatTrans.app
          (CategoricalPullback.mk (Discrete.mk t, x.fiber.base) x.fiber (Iso.refl _)))))
    (NP.map_iterated LQ M) (NQ.iterated_eq_point LP M)
  have hm : (Sₘ).obj NP.product = NQ.product := (NP.product_eq_map M NQ).symm
  refine ⟨eqToHom hm, i, ?h1, ?h2, ?h3⟩
  all_goals simp only [coGrothendieck_comp_eq_category, eqToIso.hom, eqToIso.inv]
  case h1 =>
    have hobj : ∀ y : dom(P), pr(Q).obj ((Sₘ).obj y) = (Tₘ).obj (pr(P).obj y) := fun _ => rfl
    have h₁ : σ NP.product = eqToHom (hobj NP.product) :=
      eq_eqToHom_of_heq_id _ (hobj _) (heq_of_eq (hσ _))
    have h₂ : ∀ y, σ' y = eqToHom (hobj y).symm := fun y =>
      eq_eqToHom_of_heq_id _ rfl (heq_of_eq (hσ' y))
    rw [h₁, h₂]
    simp [eqToHom_map]
  case h2 =>
    have H := totalScalarMul_explicit_iterated LP LQ M K hσ hβ hi (NP.map_iterated LQ M)
      (NQ.iterated_eq_point LP M) (hnP := NP.iteratedProjection) (hnQ := NQ.iteratedProjection)
    simp only [coGrothendieck_comp_eq_category, eqToIso.hom, eqToIso.inv] at H
    exact H
  case h3 =>
    have H := totalScalarMul_cell_at LP LQ M K hβ x.base x.fiber t rc NP NQ (eqToHom_heq_id_dom _ _ hm) hi
    simp only [coGrothendieck_comp_eq_category] at H
    exact H

end HodgeAtoms.Stack
