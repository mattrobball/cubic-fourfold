module

public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild7

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The associated sheaf of the total-degree graded polynomial ring is the structure sheaf
on its projective spectrum, with the canonical identification on every positive-degree
standard open. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child5"]
theorem quotientSheafPushforwardAlpha :
    let Rtilde := associatedGradedModuleSheafOnProj 𝒜ℤ
    let OP := SheafOfModules.unit (Proj 𝒜).ringCatSheaf
    ∃ (α : Rtilde ⟶ OP),
      IsIso α ∧
      ∀ (f : R) (d : ℕ) (hd : 0 < d) (hf : f ∈ 𝒜 d),
        (∀ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
          ∃ s : Rtilde.val.obj (op (Proj.basicOpen 𝒜 f)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                s.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) s =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm)) ∧
        (∀ t : Rtilde.val.obj (op (Proj.basicOpen 𝒜 f)),
          ∃ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                t.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) t =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm)) := by
  classical
  dsimp only
  obtain ⟨α, hα, hαChart⟩ := quotientSheafPushforwardAlphaForward
  refine ⟨α, hα, ?_⟩
  intro f d hd hf
  constructor
  · intro k m hm
    exact hαChart f d hd hf k m hm
  · intro t
    let U := Proj.basicOpen 𝒜 f
    let iso := Proj.basicOpenIsoAway 𝒜 f hf hd
    let z := iso.inv (α.val.app (op U) t)
    obtain ⟨k, m, hm, hz⟩ := Away.mk_surjective 𝒜 hf z
    have hden : ∀ y : U, f ^ k ∉ y.1.asHomogeneousIdeal := by
      intro y
      by_contra hpow
      exact y.2 (y.1.isPrime.mem_of_pow_mem _ hpow)
    obtain ⟨s, hs, hαs⟩ := hαChart f d hd hf k m hm
    have hmap : iso.hom (Away.mk 𝒜 hf k m hm) = α.val.app (op U) t := by
      rw [hz]
      exact iso.inv_hom_id_apply _
    have hinj : Function.Injective (α.val.app (op U)) := by
      change Function.Injective (α.app U)
      letI : IsIso α := hα
      let τ := (Scheme.Modules.toPresheaf (Proj 𝒜)).map α
      have hτ : IsIso τ := Functor.map_isIso _ α
      rw [NatTrans.isIso_iff_isIso_app] at hτ
      have hτU : IsIso (τ.app (op U)) := hτ (op U)
      have hbij := (ConcreteCategory.isIso_iff_bijective _).mp hτU
      change Function.Injective (τ.app (op U))
      exact hbij.1
    have hst : s = t := hinj (hαs.trans hmap)
    have hs' : ∀ y : U, ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
        t.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩ := by
      intro y
      obtain ⟨hden, heq⟩ := hs y
      exact ⟨hden, by simpa [hst] using heq⟩
    refine ⟨k, m, hm, hs', ?_⟩
    simpa [U, iso, ← hst] using hαs

end HodgeAtoms
