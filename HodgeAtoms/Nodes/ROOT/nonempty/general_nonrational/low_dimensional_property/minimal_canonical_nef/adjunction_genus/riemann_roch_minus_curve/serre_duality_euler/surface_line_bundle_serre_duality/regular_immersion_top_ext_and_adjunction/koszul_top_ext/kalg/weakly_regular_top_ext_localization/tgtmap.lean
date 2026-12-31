module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.phiunique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.omegaunique

public section

open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Two target maps to the localized Hom-tensor target that agree on pure tensors
with the same localized functionals are equal. The localized functional on the
module factor is pinned by its values on generators
(`weaklyRegularTopExtLocalizedFamily_phiUnique`), and the localized functional
on the top exterior factor by its value on the basis exterior product
(`weaklyRegularTopExtLocalizedFamily_omegaUnique`). -/
theorem weaklyRegularTopExtLocalizedFamily_targetMapEqual
    {A Ag B : Type u} [CommRing A] [CommRing Ag] [CommRing B] [Algebra A Ag]
    {c : ℕ} {Ig : Ideal Ag}
    (P : Type u) [AddCommGroup P] [Module B P]
    (Pg : Type u) [AddCommGroup Pg] [Module Ag Pg]
    (Cot : Type u) [AddCommGroup Cot] [Module B Cot] [Module A Cot]
    (Cotg : Type u) [AddCommGroup Cotg] [Module (Ag ⧸ Ig) Cotg] [Module A Cotg]
    (L : Type u) [AddCommGroup L] [Module A L]
    (Lg : Type u) [AddCommGroup Lg] [Module Ag Lg] [Module A Lg]
    [Module A ((P →ₗ[B] B) ⊗[B] ((⋀[B]^c Cot) →ₗ[B] B))]
    [Module A (((P →ₗ[B] B) ⊗[B] ((⋀[B]^c Cot) →ₗ[B] B)) ⊗[A] L)]
    (qB : B →+* (Ag ⧸ Ig)) (cot : Cot →ₗ[A] Cotg)
    (lmk : L → Lg)
    (bgLoc : Module.Basis (Fin c) (Ag ⧸ Ig) Cotg)
    (m0 : Fin c → Cot) (hcot : ∀ i, cot (m0 i) = bgLoc i)
    (hP : Module.IsTorsionBySet Ag Pg Ig) :
    letI : Module (Ag ⧸ Ig) Pg := Module.IsTorsionBySet.module hP
    ∀ [Module Ag ((Pg →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig)) ⊗[Ag ⧸ Ig]
        ((⋀[Ag ⧸ Ig]^c Cotg) →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig)))]
      [Module A (((Pg →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig)) ⊗[Ag ⧸ Ig]
        ((⋀[Ag ⧸ Ig]^c Cotg) →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig))) ⊗[Ag] Lg)]
      (hmk : P → Pg), (∀ z : Pg, ∃ (q : P) (a : Ag), z = a • hmk q) →
      ∀ (tmF tmG : (((P →ₗ[B] B) ⊗[B] ((⋀[B]^c Cot) →ₗ[B] B)) ⊗[A] L) →ₗ[A]
          (((Pg →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig)) ⊗[Ag ⧸ Ig]
            ((⋀[Ag ⧸ Ig]^c Cotg) →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig))) ⊗[Ag] Lg)),
        (∀ (φ : P →ₗ[B] B) (ω : (⋀[B]^c Cot) →ₗ[B] B) (l : L),
          ∃ (φg : Pg →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig))
            (ωg : (⋀[Ag ⧸ Ig]^c Cotg) →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig)),
            (∀ p : P, φg (hmk p) = qB (φ p)) ∧
            (∀ m : Fin c → Cot,
              ωg (exteriorPower.ιMulti (Ag ⧸ Ig) c (fun i => cot (m i))) =
                qB (ω (exteriorPower.ιMulti B c m))) ∧
            tmF ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) = (φg ⊗ₜ[Ag ⧸ Ig] ωg) ⊗ₜ[Ag] lmk l) →
        (∀ (φ : P →ₗ[B] B) (ω : (⋀[B]^c Cot) →ₗ[B] B) (l : L),
          ∃ (φg : Pg →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig))
            (ωg : (⋀[Ag ⧸ Ig]^c Cotg) →ₗ[Ag ⧸ Ig] (Ag ⧸ Ig)),
            (∀ p : P, φg (hmk p) = qB (φ p)) ∧
            (∀ m : Fin c → Cot,
              ωg (exteriorPower.ιMulti (Ag ⧸ Ig) c (fun i => cot (m i))) =
                qB (ω (exteriorPower.ιMulti B c m))) ∧
            tmG ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) = (φg ⊗ₜ[Ag ⧸ Ig] ωg) ⊗ₜ[Ag] lmk l) →
        tmF = tmG := by
  intro _ _ hmk hgen tmF tmG hpureF hpureG
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul hb l =>
    induction hb using TensorProduct.inductionOn with
    | tmul φ ω =>
      obtain ⟨φgF, ωgF, hφF, hωF, htmF⟩ := hpureF φ ω l
      obtain ⟨φgG, ωgG, hφG, hωG, htmG⟩ := hpureG φ ω l
      have hφeq : φgF = φgG := by
        have hspan : Submodule.span Ag (Set.range hmk) = ⊤ := by
          refine le_antisymm le_top ?_
          intro z _
          obtain ⟨q, a, hz⟩ := hgen z
          rw [hz]
          exact Submodule.smul_mem _ a (Submodule.subset_span ⟨q, rfl⟩)
        apply weaklyRegularTopExtLocalizedFamily_phiUnique hP hmk hspan φgF φgG
        intro q
        rw [hφF q, hφG q]
      have hωeq : ωgF = ωgG := by
        apply weaklyRegularTopExtLocalizedFamily_omegaUnique bgLoc ωgF ωgG
        have hF := hωF m0
        have hG := hωG m0
        have hfam : (fun i => cot (m0 i)) = (bgLoc : Fin c → Cotg) := funext hcot
        rw [hfam] at hF hG
        rw [hF, hG]
      rw [htmF, htmG, hφeq, hωeq]
    | add x y ihx ihy =>
      rw [TensorProduct.add_tmul, map_add, map_add, ihx, ihy]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

end HodgeAtoms
