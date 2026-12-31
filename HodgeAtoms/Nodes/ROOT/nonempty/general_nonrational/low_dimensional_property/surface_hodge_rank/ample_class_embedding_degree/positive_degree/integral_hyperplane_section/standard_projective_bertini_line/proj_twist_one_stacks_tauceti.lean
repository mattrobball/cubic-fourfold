module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwist
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import TauCeti.RingTheory.Localization.Module

public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace HodgeAtoms

universe u

/-- The shifted regular module and the homogeneous fractions give isomorphic hyperplane
sheaves. The equivalence on fibres is localization of the regular module. -/
@[blueprint "proj_twist_one_stacks_tauceti"]
theorem projTwistOne_stacks_tauCeti
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    Nonempty ((Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf 𝒜 1 : (AlgebraicGeometry.Proj 𝒜).Modules) ≅
      AlgebraicGeometry.Proj.twistingSheaf 𝒜 1) := by
  let M : (AlgebraicGeometry.Proj 𝒜).Modules := Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf 𝒜 1
  let L := AlgebraicGeometry.Proj.twistingSheaf 𝒜 1
  let e (x : ProjectiveSpectrum 𝒜) :=
    LocalizedModule.equivLocalization x.asHomogeneousIdeal.toIdeal.primeCompl
  have hshift (a : A) (i j : ℕ) (h : (j : ℤ) = i + 1) :
      a ∈ Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading 𝒜 1 (i : ℤ) ↔ a ∈ 𝒜 j := by
    rw [Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading_apply, ← h, Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading_natCast, Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_homogeneousSubmodule]
  let f (V : (AlgebraicGeometry.Proj 𝒜).Opens) : Γ(M, V) →+ Γ(L, V) :=
    { toFun := fun a => ⟨fun x => e x.val (a.val x), by
        intro x
        obtain ⟨W, hx, j, i, r, s, hr, hs, h, hw⟩ := a.property x
        refine ⟨W, hx, j, i, i + 1, by omega, ⟨r, (hshift r i (i+1) (by omega)).mp hr⟩,
          ⟨s, hs⟩, h, fun y => ?_⟩
        exact (congrArg (e y.val) (hw y)).trans (LocalizedModule.equivLocalization_mk _ _ _)⟩
      map_zero' := by
        apply Subtype.ext
        exact funext fun x => (e x.val).map_zero
      map_add' := fun a b => by
        apply Subtype.ext
        exact funext fun x => (e x.val).map_add (a.val x) (b.val x) }
  let g (V : (AlgebraicGeometry.Proj 𝒜).Opens) : Γ(L, V) →+ Γ(M, V) :=
    { toFun := fun a => ⟨fun x => (e x.val).symm (a.val x), by
        intro x
        obtain ⟨W, hx, j, i, k, hk, r, s, h, hw⟩ := a.property x
        refine ⟨W, hx, j, i, r.val, s.val, (hshift r.val i k hk).mpr r.property, s.property,
          h, fun y => ?_⟩
        exact (congrArg (e y.val).symm (hw y)).trans
          (LocalizedModule.equivLocalization_symm_mk _ _ _)⟩
      map_zero' := by
        apply Subtype.ext
        exact funext fun x => (e x.val).symm.map_zero
      map_add' := fun a b => by
        apply Subtype.ext
        exact funext fun x => (e x.val).symm.map_add (a.val x) (b.val x) }
  let φ : M ⟶ L := Scheme.Modules.homMk f (by
    intro V r a
    apply Subtype.ext
    exact funext fun x => (e x.val).map_smul (r.val x).val (a.val x))
    (fun _ _ _ _ => rfl)
  let ψ : L ⟶ M := Scheme.Modules.homMk g (by
    intro V r a
    apply Subtype.ext
    exact funext fun x => (e x.val).symm.map_smul (r.val x).val (a.val x))
    (fun _ _ _ _ => rfl)
  refine ⟨Scheme.Modules.isoMk φ ψ ?_ ?_⟩
  · intro V a
    apply Subtype.ext
    exact funext fun x => (e x.val).symm_apply_apply (a.val x)
  · intro V a
    apply Subtype.ext
    exact funext fun x => (e x.val).apply_symm_apply (a.val x)

end HodgeAtoms
