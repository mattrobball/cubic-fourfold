module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_projection_heq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.transport_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

/-! The native scalar multiplication data at two isomorphic inner action points correspond. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms

universe vc uc w

variable {C : Type uc} [Category.{vc} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "NativeDomain" => 
  TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
    (totalStackProj P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)

set_option hygiene false in
set_option quotPrecheck false in
local notation "MUL" => Pseudofunctor.CoGrothendieck.map
  (scalarMultiply (R := R) (P := P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ITER" => Pseudofunctor.CoGrothendieck.map (scalarIterate (nativeScalarAction L))

set_option hygiene false in
set_option quotPrecheck false in
local notation "NAT(" d ", " r ")" => nativeScalarMultiplicationAt L d r

set_option hygiene false in
set_option quotPrecheck false in
local notation "triple(" d ", " r ")" =>
  (⟨(d).base, ⟨(Discrete.mk r, ((d).fiber.snd).base), (d).fiber, Iso.refl _⟩⟩ :
    (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P) ≫ totalStackProj P)).CoGrothendieck)

section sealed

attribute [local irreducible] CategoryTheory.Pseudofunctor.CoGrothendieck.map

/-- The transport of the native multiplication data from abstract product, iterated and cell
data at two action points. -/
theorem nativeScalarMultiplication_transport_of_data
    (d₁ d₂ : (NativeDomain).CoGrothendieck) (e : d₂ ≅ d₁)
    (r : R.obj (op d₁.base))
    (t : triple(d₂, R.map e.hom.base.op r) ≅ triple(d₁, r))
    (θ : MUL ⋙ ACT ≅ ITER ⋙ ACT)
    (N₁ : ScalarMultiplicationAt L d₁ r)
    (N₂ : ScalarMultiplicationAt L d₂ (R.map e.hom.base.op r))
    (hmul : HEq ((SND).map ((MUL).map t.hom)) ((SND).map e.hom))
    (hiter : HEq ((SND).map ((ITER).map t.hom)) ((ACT).map e.hom))
    (hc₁ : HEq N₁.cell (θ.hom.app triple(d₁, r)))
    (hc₂ : HEq N₂.cell (θ.hom.app triple(d₂, R.map e.hom.base.op r))) :
    ∃ (V : N₂.product ≅ N₁.product) (I : N₂.iterated ≅ N₁.iterated),
      (SND).map e.hom ≫ eqToHom N₁.productProjection =
          eqToHom N₂.productProjection ≫ (SND).map V.hom ∧
        (ACT).map e.hom ≫ eqToHom N₁.iteratedProjection =
          eqToHom N₂.iteratedProjection ≫ (SND).map I.hom ∧
        (ACT).map V.hom ≫ N₁.cell = N₂.cell ≫ (ACT).map I.hom :=
  exists_transported_multiplication_data (SND) (ACT) (MUL) (ITER) θ t e.hom
    N₁.product_eq N₂.product_eq N₁.iterated_eq N₂.iterated_eq
    N₁.productProjection N₂.productProjection N₁.iteratedProjection N₂.iteratedProjection
    hmul hiter N₁.cell N₂.cell hc₁ hc₂

/-- The native multiplication data at isomorphic inner action points are isomorphic,
compatibly with both projections and the multiplication cell. -/
theorem exists_nativeScalarMultiplication_transport
    (d₁ d₂ : (NativeDomain).CoGrothendieck) (e : d₂ ≅ d₁) (r : R.obj (op d₁.base)) :
    ∃ (V : (NAT(d₂, R.map e.hom.base.op r)).product ≅ (NAT(d₁, r)).product)
      (I : (NAT(d₂, R.map e.hom.base.op r)).iterated ≅ (NAT(d₁, r)).iterated),
      (SND).map e.hom ≫ eqToHom (NAT(d₁, r)).productProjection =
          eqToHom (NAT(d₂, R.map e.hom.base.op r)).productProjection ≫ (SND).map V.hom ∧
        (ACT).map e.hom ≫ eqToHom (NAT(d₁, r)).iteratedProjection =
          eqToHom (NAT(d₂, R.map e.hom.base.op r)).iteratedProjection ≫ (SND).map I.hom ∧
        (ACT).map V.hom ≫ (NAT(d₁, r)).cell =
          (NAT(d₂, R.map e.hom.base.op r)).cell ≫ (ACT).map I.hom := by
  obtain ⟨t, ht⟩ := exists_scalarTriple_iso_snd d₁ d₂ e r
  obtain ⟨θ, hθ⟩ := exists_nativeScalarMul_comparison L
  have hmul := multiply_triple_heq d₁ d₂ r (R.map e.hom.base.op r)
    t.hom e.hom ht
  have hiter := iterate_triple_heq (nativeScalarAction L) d₁ d₂ r
    (R.map e.hom.base.op r) t.hom e.hom ht
  have hc₁ : HEq (NAT(d₁, r)).cell (θ.hom.app (triple(d₁, r))) :=
    (NAT(d₁, r)).cell_eq.trans (hθ d₁ r).symm
  have hc₂ : HEq (NAT(d₂, R.map e.hom.base.op r)).cell
      (θ.hom.app (triple(d₂, R.map e.hom.base.op r))) :=
    (NAT(d₂, R.map e.hom.base.op r)).cell_eq.trans
      (hθ d₂ (R.map e.hom.base.op r)).symm
  exact nativeScalarMultiplication_transport_of_data L d₁ d₂ e r t θ
    (NAT(d₁, r)) (NAT(d₂, R.map e.hom.base.op r)) hmul hiter hc₁ hc₂

end sealed

end HodgeAtoms
