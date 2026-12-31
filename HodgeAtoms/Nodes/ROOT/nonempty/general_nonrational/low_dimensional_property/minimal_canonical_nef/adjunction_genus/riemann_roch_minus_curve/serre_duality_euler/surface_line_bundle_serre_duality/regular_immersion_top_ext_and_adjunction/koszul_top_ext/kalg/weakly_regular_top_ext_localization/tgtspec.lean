module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.tgtmap

public section

open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Two target maps at a localization (`g`, module `P`) whose pure-tensor
behaviour is pinned by the same localized functionals (in the concrete
localized presentation) are equal: this is
`weaklyRegularTopExtLocalizedFamily_targetMapEqual` specialized to the
localized presentation, split out so downstream assembly does not unfold the
spec's let-bound structures. -/
theorem weaklyRegularTopExtLocalizedFamily_targetEqOfSpec
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A) (g : A)
    (L : Type u) [AddCommGroup L] [Module A L]
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P] :
    let S := Submonoid.powers g
    let Ag := Localization S
    let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
    let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
    let Bg := Ag ⧸ Ig
    let Lg := Shrink.{u} (LocalizedModule S L)
    let Pg := Shrink.{u} (LocalizedModule S P)
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let hle : I ≤ Ig.comap (algebraMap A Ag) := by
      have hIg : Ig = I.map (algebraMap A Ag) := by
        simp only [Ig, I, fg, Ideal.map_ofList, List.map_ofFn]
        rfl
      rw [hIg]
      exact Ideal.le_comap_map
    let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
    let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
      Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
    let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
    letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
    let Target := HB ⊗[A] L
    ∀ (hP : Module.IsTorsionBySet Ag Pg Ig),
      letI : Module Bg Pg := Module.IsTorsionBySet.module hP
      let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
      letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
      let Targetg := HBg ⊗[Ag] Lg
      letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
      ∀ (tmF tmG : Target →ₗ[A] Targetg)
        (hmk : P → Pg), (∀ z : Pg, ∃ (q : P) (a : Ag), z = a • hmk q) →
        ∀ (bgLoc : Module.Basis (Fin c) Bg Ig.Cotangent),
          (∀ i, bgLoc i = Ig.toCotangent ⟨fg i, by
            apply Ideal.subset_span
            change fg i ∈ List.ofFn fg
            rw [List.mem_ofFn']
            exact ⟨i, rfl⟩⟩) →
          (∀ (φ : P →ₗ[B] B) (ω : (⋀[B]^c I.Cotangent) →ₗ[B] B) (l : L),
            ∃ (φg : Pg →ₗ[Bg] Bg) (ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg),
              (∀ p : P, φg (hmk p) = qB (φ p)) ∧
              (∀ m : Fin c → I.Cotangent,
                ωg (exteriorPower.ιMulti Bg c (fun i => cot (m i))) =
                  qB (ω (exteriorPower.ιMulti B c m))) ∧
              tmF ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) =
                (φg ⊗ₜ[Bg] ωg) ⊗ₜ[Ag]
                  ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                    (LocalizedModule.mk l (1 : S)))) →
          (∀ (φ : P →ₗ[B] B) (ω : (⋀[B]^c I.Cotangent) →ₗ[B] B) (l : L),
            ∃ (φg : Pg →ₗ[Bg] Bg) (ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg),
              (∀ p : P, φg (hmk p) = qB (φ p)) ∧
              (∀ m : Fin c → I.Cotangent,
                ωg (exteriorPower.ιMulti Bg c (fun i => cot (m i))) =
                  qB (ω (exteriorPower.ιMulti B c m))) ∧
              tmG ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) =
                (φg ⊗ₜ[Bg] ωg) ⊗ₜ[Ag]
                  ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                    (LocalizedModule.mk l (1 : S)))) →
          tmF = tmG := by
  refine fun hP tmF tmG hmk hgen bgLoc hbgLoc hpureF hpureG => ?_
  refine @weaklyRegularTopExtLocalizedFamily_targetMapEqual _ _ _ _ _ _ _ _ _ _ _ _ _ 
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bgLoc
    (fun i => Ideal.toCotangent (Ideal.ofList (List.ofFn f)) ⟨f i, by
      apply Ideal.subset_span
      change f i ∈ List.ofFn f
      rw [List.mem_ofFn']
      exact ⟨i, rfl⟩⟩) ?_ hP
    (Module.compHom _ (Ideal.Quotient.mk _)) (Module.compHom _ (algebraMap A _)) _
    hgen _ _ hpureF hpureG
  · intro i
    rw [hbgLoc i]
    exact Ideal.mapCotangent_toCotangent _ _ _ _ _

end HodgeAtoms
