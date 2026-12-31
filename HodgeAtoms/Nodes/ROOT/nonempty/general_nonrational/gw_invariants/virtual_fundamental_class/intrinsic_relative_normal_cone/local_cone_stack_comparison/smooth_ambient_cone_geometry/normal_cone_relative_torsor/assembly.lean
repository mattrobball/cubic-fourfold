module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Oka.AlgebraicGeometry.Modules.QuasicoherentSections
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

/-- On a scheme, if a predicate cuts out a basis of opens and a composable pair
`f : F1 ⟶ F2`, `g : F2 ⟶ F3` with `f ≫ g = 0` is surjective over every good open and
every section killed by `g` over a good open lifts along `f`, then `g` is an epimorphism,
the induced map `F1 ⟶ ker g` is an epimorphism, and `g` is the cokernel of `f`. -/
theorem epi_and_cokernel_of_local_on_basis
    {X : Scheme.{u}} {F1 F2 F3 : X.Modules} (f : F1 ⟶ F2) (g : F2 ⟶ F3)
    (hfg : f ≫ g = 0) (Good : X.Opens → Prop)
    (hbasis : ∀ (W : X.Opens) (x : X), x ∈ W → ∃ V : X.Opens,
      V ≤ W ∧ x ∈ V ∧ Good V)
    (hsurj : ∀ (V : X.Opens), Good V →
      Function.Surjective (fun s : Γ(F2, V) => g.app V s))
    (hker : ∀ (V : X.Opens), Good V → ∀ y : Γ(F2, V), g.app V y = 0 →
      ∃ s : Γ(F1, V), f.app V s = y) :
    Epi g ∧ Epi (kernel.lift g f hfg) ∧
      Nonempty (IsColimit (CokernelCofork.ofπ g hfg)) := by
  have hg : Epi g := by
    refine AlgebraicGeometry.Scheme.Modules.epi_of_forall_exists g ?_
    intro W t x hx
    obtain ⟨V, hVW, hxV, hgood⟩ := hbasis W x hx
    obtain ⟨s, hs⟩ := hsurj V hgood (TopCat.Presheaf.restrictOpen t V hVW)
    exact ⟨V, hVW, hxV, s, hs⟩
  let K := kernel g
  let κ := kernel.ι g
  let l := kernel.lift g f hfg
  have hl : Epi l := by
    refine AlgebraicGeometry.Scheme.Modules.epi_of_forall_exists l ?_
    intro W t x hx
    obtain ⟨V, hVW, hxV, hgood⟩ := hbasis W x hx
    set y : Γ(F2, V) := κ.app V (TopCat.Presheaf.restrictOpen t V hVW) with hy
    have hy_zero : g.app V y = 0 := by
      have h0 : (κ ≫ g).app V (TopCat.Presheaf.restrictOpen t V hVW) = 0 := by
        rw [kernel.condition]
        simp
      simpa [hy, Scheme.Modules.Hom.comp_app_apply] using h0
    obtain ⟨s, hs⟩ := hker V hgood y hy_zero
    have hκl : κ.app V (l.app V s) = f.app V s := by
      have hcomp : l ≫ κ = f := kernel.lift_ι g f hfg
      have := congrArg (fun φ : F1 ⟶ F2 => φ.app V s) hcomp
      simpa [Scheme.Modules.Hom.comp_app_apply] using this
    have hκeq : κ.app V (l.app V s) =
        κ.app V (TopCat.Presheaf.restrictOpen t V hVW) :=
      hκl.trans (hs.trans hy)
    have hlinj : Function.Injective (fun z : Γ(K, V) => κ.app V z) :=
      Stacks.AlgebraicGeometry.Modules.injective_app_of_mono κ V
    have hls : l.app V s = TopCat.Presheaf.restrictOpen t V hVW := hlinj hκeq
    exact ⟨V, hVW, hxV, s, hls⟩
  let S : ShortComplex X.Modules := { f := f, g := g, zero := hfg }
  have hlS : Epi (kernel.lift S.g S.f S.zero) := by
    simpa [S] using hl
  have hExact : S.Exact := (ShortComplex.exact_iff_epi_kernel_lift S).2 hlS
  have hgS : Epi S.g := by
    simpa [S] using hg
  have : Epi S.g := hgS
  have hcolim : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    ShortComplex.Exact.gIsCokernel hExact
  refine ⟨hg, hl, ?_⟩
  exact ⟨by simpa [S] using hcolim⟩

/-- For a closed immersion `i' : U' ⟶ P'` and a morphism `q : P' ⟶ P`, around any point
of an open subset `W` of `U'` there are affine opens `V ⊆ P` and `Q ⊆ P'` with
`Q ⊆ q⁻¹(V)` and `i'⁻¹(Q) ⊆ W` containing the point. -/
theorem exists_affineOpens_le_preimage
    {U' P P' : Scheme.{u}} (i' : U' ⟶ P') [IsClosedImmersion i'] (q : P' ⟶ P)
    (W : U'.Opens) (x : U') (hx : x ∈ W) :
    ∃ (V : P.affineOpens) (Q : P'.affineOpens),
      Q.1 ≤ q ⁻¹ᵁ V.1 ∧ x ∈ i' ⁻¹ᵁ Q.1 ∧ i' ⁻¹ᵁ Q.1 ≤ W := by
  have hce : Topology.IsClosedEmbedding (i' : U' → P') :=
    IsClosedImmersion.isClosedEmbedding i'
  have hemb : Topology.IsEmbedding (i' : U' → P') := hce.isEmbedding
  have hind : Topology.IsInducing (i' : U' → P') := hemb.isInducing
  obtain ⟨Wset, hWopen, hWpre⟩ := hind.isOpen_iff.mp W.2
  let W' : P'.Opens := ⟨Wset, hWopen⟩
  have hW'pre : i' ⁻¹ᵁ W' = W := by
    apply TopologicalSpace.Opens.ext
    change i' ⁻¹' Wset = (W : Set U')
    exact hWpre
  have hi'x : i' x ∈ W' := by
    change x ∈ (i' ⁻¹ᵁ W' : Set U')
    rw [hW'pre]
    exact hx
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hqV, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open
      (show q (i' x) ∈ (⊤ : P.Opens) from trivial) (⊤ : P.Opens).2
  have hi'mem : i' x ∈ (q ⁻¹ᵁ V ⊓ W' : P'.Opens) := ⟨hqV, hi'x⟩
  obtain ⟨_, ⟨Q, hQaff, rfl⟩, hi'Q, hQle⟩ :=
    P'.isBasis_affineOpens.exists_subset_of_mem_open hi'mem
      (q ⁻¹ᵁ V ⊓ W').2
  refine ⟨⟨V, hVaff⟩, ⟨Q, hQaff⟩, ?_, ?_, ?_⟩
  · exact hQle.trans inf_le_left
  · change i' x ∈ (Q : Set P')
    exact hi'Q
  · rw [← hW'pre]
    exact i'.preimage_mono (hQle.trans inf_le_right)

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
