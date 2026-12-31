module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.PicardGroup

public section

open scoped TensorProduct
open CategoryTheory

namespace HodgeAtoms

universe u

/-- The top Ext group and its Koszul-family target are annihilated by the sequence ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_torsion"]
theorem weaklyRegularTopExtTorsion
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (F : KoszulTopExtFamily f) :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (P : Type u) [AddCommGroup P] [Module B P] [Module A P]
      [IsScalarTower A B P] [Module.Invertible B P],
      Module.IsTorsionBySet A (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) I ∧
        (let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
         letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
         Module.IsTorsionBySet A (HB ⊗[A] L) I) := by
  intro I B L _ _ _ P _ _ _ _ _
  let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
  letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
  have hHB (z : HB) (a : I) : (a : A) • z = 0 := by
    change Ideal.Quotient.mk I (a : A) • z = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr a.property, zero_smul]
  have hTarget : Module.IsTorsionBySet A (HB ⊗[A] L) I := by
    intro z a
    induction z using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | tmul x y =>
        show ((a : A) • x) ⊗ₜ[A] y = 0
        rw [hHB x a, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  refine ⟨?_, hTarget⟩
  intro z a
  apply (F.toFun L P).injective
  rw [map_smul, map_zero]
  exact hTarget (x := (F.toFun L P) z) (a := a)

end HodgeAtoms
