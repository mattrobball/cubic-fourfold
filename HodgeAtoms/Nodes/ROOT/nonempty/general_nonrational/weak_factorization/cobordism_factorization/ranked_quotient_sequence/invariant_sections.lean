module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

/-- The invariant sections of a module along a group action are the sections
of a quasi-coherent subsheaf of the pushforward: for a module `M` on `X`
with an isomorphism between its pullbacks along the action map `a` and the
projection map `q` from `P` to `X`, with `π ∘ a = π ∘ q`, there is a
quasi-coherent module `N` on `Y` and a monomorphism `N → π_* M` whose
sections over an open `W` are exactly the invariant sections. -/
theorem invariantSections_exists {P X Y : Scheme} {π : X ⟶ Y} {a q : P ⟶ X}
    [QuasiCompact π] [QuasiSeparated π] [QuasiCompact q] [QuasiSeparated q]
    (hπ : a ≫ π = q ≫ π)
    (M : X.Modules) [M.IsQuasicoherent]
    (ψ : (pullback a).obj M ≅ (pullback q).obj M) :
    ∃ (N : Y.Modules) (_ : N.IsQuasicoherent)
      (incl : N ⟶ (Scheme.Modules.pushforward π).obj M),
      Mono incl ∧ ∀ (W : Y.Opens) (s : Γ(M, π ⁻¹ᵁ W)),
        (∃ t : Γ(N, W), incl.app W t = s) ↔
          ψ.hom.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
              (a.pullbackSectionsLE M (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
                (le_of_eq (by
                  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ])) s) =
            q.pullbackSections M (π ⁻¹ᵁ W) s := by
  classical
  let Z : P.Modules := (pullback q).obj M
  let ηq : M ⟶ (Scheme.Modules.pushforward q).obj Z :=
    (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M
  let ηaψ : M ⟶ (Scheme.Modules.pushforward a).obj Z :=
    (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M ≫
      (Scheme.Modules.pushforward a).map ψ.hom
  let e : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward a).obj Z) ≅
      (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward q).obj Z) :=
    (Scheme.Modules.pushforwardCongr hπ).app Z
  let f : (Scheme.Modules.pushforward π).obj M ⟶
      (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward q).obj Z) :=
    (Scheme.Modules.pushforward π).map ηq
  let g : (Scheme.Modules.pushforward π).obj M ⟶
      (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pushforward q).obj Z) :=
    (Scheme.Modules.pushforward π).map ηaψ ≫ e.hom
  refine ⟨Limits.kernel (f - g), inferInstance, Limits.kernel.ι _, inferInstance, ?_⟩
  intro W s
  have hker : (∃ t : Γ(Limits.kernel (f - g), W),
      (Limits.kernel.ι (f - g)).app W t = s) ↔ f.app W s = g.app W s := by
    constructor
    · rintro ⟨t, rfl⟩
      have hcond := Limits.kernel.condition (f - g)
      have h := congr($(hcond).app W t)
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app,
        Scheme.Modules.Hom.sub_app, LinearMap.comp_apply, LinearMap.zero_apply,
        LinearMap.sub_apply] at h
      exact sub_eq_zero.mp h
    · intro hs
      have stem : (f - g).app W s = 0 := by
        simp only [Scheme.Modules.Hom.sub_app, LinearMap.sub_apply]
        exact sub_eq_zero.mpr hs
      haveI : Limits.PreservesLimit (Limits.parallelPair (f - g) 0)
          (Scheme.Modules.sectionsFunctor W) := inferInstance
      let iso := Limits.PreservesKernel.iso (Scheme.Modules.sectionsFunctor W) (f - g)
      let t0' : ↥(LinearMap.ker (((Scheme.Modules.sectionsFunctor W).map (f - g)).hom)) :=
        ⟨s, stem⟩
      refine ⟨iso.inv.hom ((ModuleCat.kernelIsoKer _).inv.hom t0'), ?_⟩
      have h1 := congr($(Limits.PreservesKernel.iso_inv_ι
        (Scheme.Modules.sectionsFunctor W) (f - g))
        ((ModuleCat.kernelIsoKer _).inv.hom t0'))
      simp only [LinearMap.comp_apply] at h1
      rw [ModuleCat.kernelIsoKer_inv_kernel_ι_apply] at h1
      exact h1
  rw [hker]
  have hf : f.app W s = q.pullbackSections M (π ⁻¹ᵁ W) s := by
    rw [Scheme.Hom.pullbackSections_apply]
    rfl
  have hg : g.app W s = ψ.hom.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      (a.pullbackSectionsLE M (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
        (le_of_eq (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ])) s) := by
    have step1 : ((Scheme.Modules.pushforward π).map ηaψ).app W s =
        ψ.hom.app (a ⁻¹ᵁ (π ⁻¹ᵁ W)) (a.pullbackSections M (π ⁻¹ᵁ W) s) := by
      rw [Scheme.Hom.pullbackSections_apply]
      rfl
    exact (show g.app W s = ((Scheme.Modules.pushforwardCongr hπ).hom.app Z).app W
        (((Scheme.Modules.pushforward π).map ηaψ).app W s) from rfl).trans (by
      rw [step1, Scheme.Modules.pushforwardCongr_hom_app_app,
        Scheme.Hom.pullbackSectionsLE_apply]
      exact (PresheafOfModules.naturality_apply ψ.hom.val
        (homOfLE (le_of_eq (congrArg (fun f : P ⟶ Y => f ⁻¹ᵁ W) hπ.symm))).op
        (a.pullbackSections M (π ⁻¹ᵁ W) s)).symm)
  rw [hf, hg]
  exact eq_comm

end HodgeAtoms
