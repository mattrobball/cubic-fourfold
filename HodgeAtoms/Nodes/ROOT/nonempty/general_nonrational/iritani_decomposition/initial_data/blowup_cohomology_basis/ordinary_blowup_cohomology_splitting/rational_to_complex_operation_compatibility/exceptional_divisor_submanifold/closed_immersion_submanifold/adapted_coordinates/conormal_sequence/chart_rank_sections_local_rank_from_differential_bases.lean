module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.RingTheory.LocalRing.Module

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

@[expose] public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "chart_rank_sections_local_rank_from_differential_bases"]
theorem chart_rank_sections_local_rank_from_differential_bases
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [Smooth pY] [Smooth pW]
    [QuasiCompact pY] [LocallyOfFiniteType pY]
    [QuasiCompact pW] [LocallyOfFiniteType pW]
    [IsClosedImmersion i]
    (n c : ℕ)
    (hY : TauCeti.IsPureDimensional (n + c) Y)
    (hW : TauCeti.IsPureDimensional n W)
    (j : Y.affineOpens)
    (hdiff : ∀ (p : PrimeSpectrum Γ(W, i ⁻¹ᵁ (j : Y.Opens))),
      Nonempty (Module.Basis (Fin (n + c)) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          Γ((Scheme.Modules.pullback i).obj
            (letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩; Y.relativeDifferentials ℂ),
            i ⁻¹ᵁ (j : Y.Opens)))) ∧
      Nonempty (Module.Basis (Fin n) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          Γ((letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩; W.relativeDifferentials ℂ),
            i ⁻¹ᵁ (j : Y.Opens))))) :
    ∀ (p : PrimeSpectrum Γ(W, i ⁻¹ᵁ (j : Y.Opens))),
      Nonempty (Module.Basis (Fin c) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
          Γ(i.conormal.obj, i ⁻¹ᵁ (j : Y.Opens)))) := by
  intro p
  letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩
  letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩
  letI : Smooth (Y ↘ Spec (CommRingCat.of ℂ)) := by
    change Smooth pY
    infer_instance
  letI : Smooth (W ↘ Spec (CommRingCat.of ℂ)) := by
    change Smooth pW
    infer_instance
  let ΩY : Y.Modules := Y.relativeDifferentials ℂ
  let ΩW : W.Modules := W.relativeDifferentials ℂ
  let F : W.Modules := (Scheme.Modules.pullback i).obj ΩY
  let V : W.Opens := i ⁻¹ᵁ (j : Y.Opens)
  let R := Γ(W, V)
  let M := Γ(i.conormal.obj, V)
  let N := Γ(F, V)
  let P := Γ(ΩW, V)
  let f₀ := conormalToPullbackDifferentialsMap W Y pY i
  let f : M →ₗ[R] N :=
    { toFun := fun x ↦ (f₀.app V).hom x
      map_add' := (f₀.app V).hom.map_add
      map_smul' := by
        intro a x
        exact Scheme.Modules.Hom.app_smul f₀ a x }
  let g₀ := (letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩;
    letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩;
    letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
    TauCeti.AlgebraicGeometry.cotangentMap ℂ i)
  let g : N →ₗ[R] P :=
    { toFun := fun x ↦ (g₀.app V).hom x
      map_add' := (g₀.app V).hom.map_add
      map_smul' := by
        intro a x
        exact Scheme.Modules.Hom.app_smul g₀ a x }
  have hseq := HodgeAtoms.conormal_sequence_chart_exactness W Y pY pW i hcomp j
  have hf : Function.Injective f := hseq.1
  have hgSurj : Function.Surjective g := hseq.2.2
  have hrange : LinearMap.ker g = LinearMap.range f := (LinearMap.exact_iff).mp hseq.2.1
  obtain ⟨hbN, hbP⟩ := hdiff p
  obtain ⟨bN⟩ := hbN
  obtain ⟨bP⟩ := hbP
  -- Localize the conormal sequence at the prime `p`.
  set S : Submonoid R := p.asIdeal.primeCompl with hSdef
  let fL : LocalizedModule S M →ₗ[R] LocalizedModule S N :=
    IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
      (LocalizedModule.mkLinearMap S N) f
  let gL : LocalizedModule S N →ₗ[R] LocalizedModule S P :=
    IsLocalizedModule.map S (LocalizedModule.mkLinearMap S N)
      (LocalizedModule.mkLinearMap S P) g
  have hfLinj : Function.Injective fL :=
    IsLocalizedModule.map_injective S (LocalizedModule.mkLinearMap S M)
      (LocalizedModule.mkLinearMap S N) f hf
  have hgLSurj : Function.Surjective gL :=
    IsLocalizedModule.map_surjective S (LocalizedModule.mkLinearMap S N)
      (LocalizedModule.mkLinearMap S P) g hgSurj
  -- Step 1: exactness survives localization (elementwise).
  have hmapN : ∀ (n : N) (t : ↥S), gL (IsLocalizedModule.mk'
      (LocalizedModule.mkLinearMap S N) n t) =
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S P) (g n) t :=
    fun n t => IsLocalizedModule.map_mk' ..
  have hmapM : ∀ (m : M) (t : ↥S), fL (IsLocalizedModule.mk'
      (LocalizedModule.mkLinearMap S M) m t) =
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S N) (f m) t :=
    fun m t => IsLocalizedModule.map_mk' ..
  have hexactL : ∀ z : LocalizedModule S N,
      gL z = 0 → ∃ m : LocalizedModule S M, fL m = z := by
    intro z hz
    obtain ⟨⟨n, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S
      (LocalizedModule.mkLinearMap S N) z
    have hz' : gL (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S N) n t) = 0 := hz
    rw [hmapN n t] at hz'
    rw [IsLocalizedModule.mk'_eq_zero' (LocalizedModule.mkLinearMap S P) t] at hz'
    obtain ⟨r, hr⟩ := hz'
    have hgn : g (r • n) = 0 := (map_smul g (r : R) n).trans hr
    have hmem : r • n ∈ LinearMap.range f := by
      rw [← hrange]
      exact LinearMap.mem_ker.mpr hgn
    obtain ⟨m, hm⟩ := LinearMap.mem_range.mp hmem
    refine ⟨LocalizedModule.mk m (r * t), ?_⟩
    show fL (LocalizedModule.mk m (r * t))
        = IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S N) n t
    rw [IsLocalizedModule.mk_eq_mk', hmapM m (r * t), hm,
      IsLocalizedModule.mk'_eq_mk'_iff]
    refine ⟨1, ?_⟩
    simp only [one_smul, mul_smul]
    exact smul_comm (r : R) (t : R) n
  -- Step 2: the localized maps are maps of modules over the local ring.
  set A := Localization.AtPrime p.asIdeal with hAdef
  have hfLsmul : ∀ (a : A) (x : LocalizedModule S M), fL (a • x) = a • fL x := by
    intro a x
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective S a
    obtain ⟨⟨m, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S
      (LocalizedModule.mkLinearMap S M) x
    show fL (IsLocalization.mk' A r u • IsLocalizedModule.mk'
          (LocalizedModule.mkLinearMap S M) m t)
        = IsLocalization.mk' A r u • fL
          (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S M) m t)
    rw [IsLocalizedModule.mk'_smul_mk' A (LocalizedModule.mkLinearMap S M) r m u t,
      hmapM (r • m) (u * t), hmapM m t,
      IsLocalizedModule.mk'_smul_mk' A (LocalizedModule.mkLinearMap S N) r (f m) u t,
      map_smul f (r : R) m]
  have hgLsmul : ∀ (a : A) (x : LocalizedModule S N), gL (a • x) = a • gL x := by
    intro a x
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective S a
    obtain ⟨⟨n, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S
      (LocalizedModule.mkLinearMap S N) x
    show gL (IsLocalization.mk' A r u • IsLocalizedModule.mk'
          (LocalizedModule.mkLinearMap S N) n t)
        = IsLocalization.mk' A r u • gL
          (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S N) n t)
    rw [IsLocalizedModule.mk'_smul_mk' A (LocalizedModule.mkLinearMap S N) r n u t,
      hmapN (r • n) (u * t), hmapN n t,
      IsLocalizedModule.mk'_smul_mk' A (LocalizedModule.mkLinearMap S P) r (g n) u t,
      map_smul g (r : R) n]
  let fLA : LocalizedModule S M →ₗ[A] LocalizedModule S N :=
    { toFun := fun x ↦ fL x
      map_add' := fL.map_add
      map_smul' := hfLsmul }
  let gLA : LocalizedModule S N →ₗ[A] LocalizedModule S P :=
    { toFun := fun x ↦ gL x
      map_add' := gL.map_add
      map_smul' := hgLsmul }
  -- Step 3: the localized surjection splits against the free module of rank `n`.
  have hex : ∀ i : Fin n, ∃ y : LocalizedModule S N, gL y = bP i :=
    fun i => hgLSurj (bP i)
  choose x hx using hex
  have hsbP : ∀ i : Fin n, gLA (bP.constr A x (bP i)) = bP i := by
    intro i
    rw [bP.constr_basis]
    exact hx i
  obtain ⟨s, hs⟩ : ∃ s : LocalizedModule S P →ₗ[A] LocalizedModule S N,
      gLA.comp s = LinearMap.id := by
    refine ⟨bP.constr A x, ?_⟩
    ext v
    rw [← bP.sum_repr v]
    simp only [LinearMap.comp_apply, map_sum, LinearMap.map_smul, hsbP,
      LinearMap.id_apply]
  have hgLAs : ∀ v : LocalizedModule S P, gLA (s v) = v := by
    intro v
    have := DFunLike.congr_fun hs v
    simpa using this
  have hsInj : Function.Injective s := by
    intro v w hvw
    have := hgLAs v
    rw [← this, ← hgLAs w, hvw]
  -- Step 4: the kernel of `gLA` is complemented by the range of `s`, and the kernel is the
  -- range of `fLA`; this realizes the conormal sections as a direct summand.
  have hgLAfLA : ∀ m : LocalizedModule S M, gLA (fLA m) = 0 := by
    intro m
    obtain ⟨⟨m₀, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S
      (LocalizedModule.mkLinearMap S M) m
    have hgf : g (f m₀) = 0 := by
      have h2 : f m₀ ∈ LinearMap.range f := LinearMap.mem_range_self f m₀
      rw [← hrange] at h2
      exact LinearMap.mem_ker.mp h2
    show gL (fL (IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S M) m₀ t)) = 0
    rw [hmapM m₀ t, hmapN (f m₀) t, IsLocalizedModule.mk'_eq_zero t]
    simp [hgf]
  have hexactLA : ∀ z : LocalizedModule S N,
      gLA z = 0 ↔ ∃ m : LocalizedModule S M, fLA m = z := by
    intro z
    constructor
    · intro hz
      exact (hexactL z) hz
    · rintro ⟨m, rfl⟩
      exact hgLAfLA m
  -- Step 5: the conormal sections form a finite projective, hence free, module over the
  -- local ring `A`.
  have hNfin : Module.Finite A (LocalizedModule S N) :=
    ⟨Submodule.fg_def.mpr ⟨Set.range fun i => bN i, Set.finite_range fun i => bN i,
      bN.span_eq⟩⟩
  have hPfin : Module.Finite A (LocalizedModule S P) :=
    ⟨Submodule.fg_def.mpr ⟨Set.range fun i => bP i, Set.finite_range fun i => bP i,
      bP.span_eq⟩⟩
  -- the kernel of `gLA` is an equiv copy of `M`
  let fK : LocalizedModule S M →ₗ[A] ↥(LinearMap.ker gLA) :=
    fLA.codRestrict (LinearMap.ker gLA) (fun z => LinearMap.mem_ker.mpr (hgLAfLA z))
  have hfKbij : Function.Bijective fK := by
    constructor
    · intro x y hxy
      exact hfLinj (Subtype.ext_iff.mp hxy)
    · intro u
      obtain ⟨m, hm⟩ := (hexactLA _).mp u.2
      exact ⟨m, Subtype.ext hm⟩
  set π : LocalizedModule S N →ₗ[A] LocalizedModule S N :=
    LinearMap.id - (s.comp gLA) with hπdef
  have hπker : ∀ z : LocalizedModule S N, π z ∈ LinearMap.ker gLA := by
    intro z
    refine LinearMap.mem_ker.mpr ?_
    have h1 : π z = z - s (gLA z) := by simp [hπdef]
    rw [h1, map_sub, hgLAs]
    simp
  have hπinv : ∀ z : LocalizedModule S M, π (fLA z) = fLA z := by
    intro z
    have h1 : π (fLA z) = fLA z - s (gLA (fLA z)) := by simp [hπdef]
    rw [h1, hgLAfLA]
    simp
  let ρ : LocalizedModule S N →ₗ[A] LocalizedModule S M :=
    (LinearEquiv.ofBijective fK hfKbij).symm.toLinearMap ∘ₗ
      (π.codRestrict (LinearMap.ker gLA) hπker)
  have hρsurj : Function.Surjective ρ := by
    intro m
    refine ⟨fLA m, ?_⟩
    have hsub : (⟨π (fLA m), hπker (fLA m)⟩ : ↥(LinearMap.ker gLA)) = fK m :=
      Subtype.ext (hπinv m)
    show (LinearEquiv.ofBijective fK hfKbij).symm ⟨π (fLA m), hπker (fLA m)⟩ = m
    rw [hsub]
    exact (LinearEquiv.ofBijective fK hfKbij).symm_apply_apply m
  have hρcomp : ρ.comp fLA = LinearMap.id := by
    ext m
    have hsub : (⟨π (fLA m), hπker (fLA m)⟩ : ↥(LinearMap.ker gLA)) = fK m :=
      Subtype.ext (hπinv m)
    show (LinearEquiv.ofBijective fK hfKbij).symm ⟨π (fLA m), hπker (fLA m)⟩ = m
    rw [hsub]
    exact (LinearEquiv.ofBijective fK hfKbij).symm_apply_apply m
  have hMSfin : Module.Finite A (LocalizedModule S M) := Module.Finite.of_surjective ρ hρsurj
  haveI hNfreeI : Module.Free A (LocalizedModule S N) := ⟨Fin (n + c), bN⟩
  have hMSproj : Module.Projective A (LocalizedModule S M) :=
    Module.Projective.of_split fLA ρ hρcomp
  have hMSfree : Module.Free A (LocalizedModule S M) :=
    Module.free_of_projective_of_isLocalRing
  haveI hMSfreeI : Module.Free A (LocalizedModule S M) := hMSfree
  -- Step 6: its rank over `A` is `c`.
  have hrankN : Module.finrank A (LocalizedModule S N) = n + c := by
    rw [Module.finrank_eq_card_basis bN]
    simp
  have hrankP : Module.finrank A (LocalizedModule S P) = n := by
    rw [Module.finrank_eq_card_basis bP]
    simp
  have hKfin : Module.Finite A ↥(LinearMap.ker gLA) :=
    Module.Finite.of_surjective fK hfKbij.2
  have hRfin : Module.Finite A ↥(LinearMap.range s) := by
    refine Module.Finite.of_surjective (s.codRestrict (LinearMap.range s)
      (fun v => LinearMap.mem_range_self s v)) ?_
    intro u
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp u.2
    exact ⟨v, Subtype.ext hv⟩
  haveI hPfreeI : Module.Free A (LocalizedModule S P) := ⟨Fin n, bP⟩
  have hRfree : Module.Free A ↥(LinearMap.range s) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective s hsInj)
  have hKfree : Module.Free A ↥(LinearMap.ker gLA) :=
    Module.Free.of_equiv (LinearEquiv.ofBijective fK hfKbij)
  -- the splitting iso, as a map on the product of the two summands
  let θmap : ↥(LinearMap.ker gLA) × ↥(LinearMap.range s) →ₗ[A] LocalizedModule S N :=
    (Submodule.subtype (LinearMap.ker gLA)).comp (LinearMap.fst _ _ _) +
      (Submodule.subtype (LinearMap.range s)).comp (LinearMap.snd _ _ _)
  have hθbij : Function.Bijective θmap := by
    constructor
    · rintro ⟨u, v⟩ ⟨u', v'⟩ h
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.2
      obtain ⟨w', hw'⟩ := LinearMap.mem_range.mp v'.2
      have hraw : (u : LocalizedModule S N) + (v : LocalizedModule S N)
          = (u' : LocalizedModule S N) + (v' : LocalizedModule S N) := h
      have h1 : gLA ((u : LocalizedModule S N) + (v : LocalizedModule S N))
          = gLA ((u' : LocalizedModule S N) + (v' : LocalizedModule S N)) := by rw [hraw]
      rw [map_add, map_add] at h1
      have huv : gLA (v : LocalizedModule S N) = w := by
        rw [← hw]; exact hgLAs w
      have huv' : gLA (v' : LocalizedModule S N) = w' := by
        rw [← hw']; exact hgLAs w'
      rw [LinearMap.mem_ker.mp u.2, LinearMap.mem_ker.mp u'.2, huv, huv',
        zero_add, zero_add] at h1
      have hv'v : (v : LocalizedModule S N) = (v' : LocalizedModule S N) := by
        rw [← hw, ← hw', h1]
      have hu : (u : LocalizedModule S N) = (u' : LocalizedModule S N) := by
        rw [hv'v] at hraw
        exact add_right_cancel hraw
      exact Prod.ext (Subtype.ext hu) (Subtype.ext hv'v)
    · intro z
      refine ⟨(⟨π z, hπker z⟩, ⟨s (gLA z), LinearMap.mem_range_self s (gLA z)⟩), ?_⟩
      show ((π z : LocalizedModule S N) + (s (gLA z) : LocalizedModule S N)) = z
      have h1 : π z = z - s (gLA z) := by simp [hπdef]
      rw [h1]
      simp
  let θ := LinearEquiv.ofBijective θmap hθbij
  have hKrank : Module.finrank A ↥(LinearMap.ker gLA) = Module.finrank A (LocalizedModule S M) :=
    (LinearEquiv.ofBijective fK hfKbij).finrank_eq.symm
  have hRrank : Module.finrank A ↥(LinearMap.range s) = Module.finrank A (LocalizedModule S P) :=
    (LinearEquiv.ofInjective s hsInj).finrank_eq.symm
  have hsplit : Module.finrank A (LocalizedModule S N)
      = Module.finrank A ↥(LinearMap.ker gLA) + Module.finrank A ↥(LinearMap.range s) := by
    have h1 : Module.finrank A (LocalizedModule S N)
        = Module.finrank A (↥(LinearMap.ker gLA) × ↥(LinearMap.range s)) := θ.symm.finrank_eq
    rw [h1, Module.finrank_prod]
  have hrank : Module.finrank A (LocalizedModule S M) = c := by
    have hkey : n + c = Module.finrank A (LocalizedModule S M) + n := by
      have hk := hsplit
      rw [hKrank, hRrank] at hk
      rw [hrankN, hrankP] at hk
      exact hk
    omega
  -- Conclusion: a basis indexed by `Fin c`.
  exact ⟨Module.finBasisOfFinrankEq A (LocalizedModule S M) hrank⟩

end HodgeAtoms
