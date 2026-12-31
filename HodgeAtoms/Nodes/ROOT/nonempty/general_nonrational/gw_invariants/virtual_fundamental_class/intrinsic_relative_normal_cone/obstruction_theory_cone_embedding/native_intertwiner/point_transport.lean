module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_point_iso
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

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

/-- The multiplication data at two isomorphic scalar points correspond, for any scalar equal to the
restricted one. -/
theorem scalarMultiplication_transport (d₁ d₂ : dom(P)) (e : d₂ ≅ d₁) (r : R.obj (op d₁.base))
    {r₂ : R.obj (op d₂.base)} (h : r₂ = R.map e.hom.base.op r) :
    ∃ (v : (mult(LP, d₂, r₂)).product ≅ (mult(LP, d₁, r)).product)
      (i : (mult(LP, d₂, r₂)).iterated ≅ (mult(LP, d₁, r)).iterated),
      pr(P).map e.hom ≫ eqToHom (mult(LP, d₁, r)).productProjection =
          eqToHom (mult(LP, d₂, r₂)).productProjection ≫ pr(P).map v.hom ∧
        act(LP).map e.hom ≫ eqToHom (mult(LP, d₁, r)).iteratedProjection =
          eqToHom (mult(LP, d₂, r₂)).iteratedProjection ≫ pr(P).map i.hom ∧
        act(LP).map v.hom ≫ (mult(LP, d₁, r)).cell =
          (mult(LP, d₂, r₂)).cell ≫ act(LP).map i.hom := by
  subst h
  exact HodgeAtoms.exists_nativeScalarMultiplication_transport LP d₁ d₂ e r

set_option backward.isDefEq.respectTransparency false in
/-- Every scalar point is identified with the canonical point carrying its scalar and its acted-on
object. -/
theorem exists_canonicalPoint_iso (p : dom(P)) :
    ∃ (x : (totalStack P).CoGrothendieck) (t : R.obj (op x.base)) (c : dom(P)),
      c = ⟨x.base, CategoricalPullback.mk (Discrete.mk t, x.fiber.base) x.fiber (Iso.refl _)⟩ ∧
      Nonempty (c ≅ p) := by
  obtain ⟨U, y⟩ := p
  obtain ⟨ξ, -⟩ := HodgeAtoms.exists_scalarPoint_iso (R := R) (totalStackProj P)
    (CategoricalPullback.mk (Discrete.mk y.fst.1.as, y.snd.base) y.snd (Iso.refl _)) y
    (𝟙 (⟨U, y.snd⟩ : (totalStack P).CoGrothendieck))
    (inferInstanceAs (IsIso (𝟙 U)))
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso _)
    y.fst.1.as rfl (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (R.map_id (op U))) _).symm
  exact ⟨⟨U, y.snd⟩, y.fst.1.as, _, rfl, ⟨ξ⟩⟩

end HodgeAtoms.Stack
