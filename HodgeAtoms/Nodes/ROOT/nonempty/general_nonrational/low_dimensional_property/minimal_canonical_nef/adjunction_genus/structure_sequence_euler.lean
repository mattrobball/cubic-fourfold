module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler.surface_coherent_euler_additive
import Oka.AlgebraicGeometry.Modules.Coherent
import Oka.AlgebraicGeometry.Modules.CoherentPushforward
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Mathlib.Algebra.Order.Ring.Star

/-!
# Euler characteristic of the structure sequence of a curve on a surface

Let `S` be a smooth connected projective surface over `ℂ` and `i : C ⟶ S` an integral curve on
`S`, as in `curve_intersection_number`: `C` is integral of topological Krull dimension one.
Let `I_C = i.ker ⊆ 𝒪_S`. Since `S` is smooth, `C` is an effective Cartier divisor, so `I_C` is an
invertible sheaf on `S`, written `𝒪_S(-C) = i.ker.toModules`, and `𝒪_S(C)` is its dual
`(ihom 𝒪_S(-C)).obj 𝒪_S` (the underlying module of the existing invertible-sheaf packaging of an
effective Cartier ideal). For a coherent sheaf `F` on `S` put
`χ(S, F) = Σ_q (-1)^q dim_ℂ H^q(S, F)`, and for a coherent sheaf `G` on `C` put
`χ(C, G) = Σ_q (-1)^q dim_ℂ H^q(C, G)`. These are Tau Ceti's
`Scheme.Modules.eulerCharBelow ℂ _ _ 3`: cohomology is finite-dimensional in every degree and
vanishes for degrees `> 2`, so the truncation at `3` is the full Euler characteristic.
The exact sequence `0 → 𝒪_S(-C) → 𝒪_S → i_* 𝒪_C → 0` gives
`χ(C, 𝒪_C) = χ(S, 𝒪_S) - χ(S, 𝒪_S(-C))`. Cohomology of `i_* 𝒪_C` agrees with cohomology of `𝒪_C`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler"]
theorem structure_sequence_euler
    (S : Scheme.{0}) (p : S ⟶ Spec (.of ℂ))
    [IsProjective p] [SmoothOfRelativeDimension 2 p] [ConnectedSpace S] [AlgebraicGeometry.IsIntegral S]
    (C : Scheme.{0}) [AlgebraicGeometry.IsIntegral C] (i : C ⟶ S) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1) :
    letI : S.Over (Spec (.of ℂ)) := ⟨p⟩
    letI : C.Over (Spec (.of ℂ)) := ⟨i ≫ p⟩
    let I : S.IdealSheafData := i.ker
    let OS : S.Modules := SheafOfModules.unit S.ringCatSheaf
    let Ominus : S.Modules := I.toModules
    let inclusion : Ominus ⟶ OS :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
    let OCpush : S.Modules := (Scheme.Modules.pushforward i).obj OC
    let restr : OS ⟶ OCpush :=
      SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
    let Oplus : S.Modules := (ihom Ominus).obj OS
    I.IsEffectiveCartierIdeal ∧
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S Ominus ∧
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S Oplus ∧
      (SheafOfModules.IsCoherent OS) ∧
      (SheafOfModules.IsCoherent Ominus) ∧
      (SheafOfModules.IsCoherent OCpush) ∧
      (SheafOfModules.IsCoherent OC) ∧
      (∀ F : S.Modules, (SheafOfModules.IsCoherent F) →
        ∀ q : ℕ,
          FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) ∧
            (2 < q → ∀ z : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q, z = 0)) ∧
      (∀ G : C.Modules, (SheafOfModules.IsCoherent G) →
        ∀ q : ℕ,
          FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q) ∧
            (2 < q → ∀ z : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q, z = 0)) ∧
      (∃ hcomp : inclusion ≫ restr = 0, (ShortComplex.mk inclusion restr hcomp).ShortExact) ∧
      Scheme.Modules.eulerCharBelow ℂ S OCpush 3 =
        Scheme.Modules.eulerCharBelow ℂ C OC 3 ∧
      Scheme.Modules.eulerCharBelow ℂ C OC 3 =
        Scheme.Modules.eulerCharBelow ℂ S OS 3 -
          Scheme.Modules.eulerCharBelow ℂ S Ominus 3 := by
  classical
  let : AlgebraicGeometry.IsIntegral (Over.mk p).left := ‹AlgebraicGeometry.IsIntegral S›
  let : IsProjective (Over.mk p).hom := ‹IsProjective p›
  let : SmoothOfRelativeDimension 2 (Over.mk p).hom := ‹SmoothOfRelativeDimension 2 p›
  let instS : S.Over (Spec (.of ℂ)) := ⟨p⟩
  let instC : C.Over (Spec (.of ℂ)) := ⟨i ≫ p⟩
  intro I OS Ominus inclusion OC OCpush restr Oplus
  have hCart : I.IsEffectiveCartierIdeal :=
    HodgeAtoms.integral_curve_cartier (Over.mk p) C i hC
  have hInvMinus : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S Ominus :=
    «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible»
      I hCart
  have hInvPlus : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S Oplus :=
    SheafOfModules.IsInvertible.dual (R := S.sheaf) Ominus
  have hSm : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  have hNoethS : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have hNoethC : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
  have hOS : SheafOfModules.IsCoherent OS := Scheme.isCoherent_unit S
  have hOC : SheafOfModules.IsCoherent OC := Scheme.isCoherent_unit C
  have hpushCoh : ∀ G : C.Modules, (SheafOfModules.IsCoherent G) →
      (SheafOfModules.IsCoherent ((Scheme.Modules.pushforward i).obj G)) := fun G hG =>
    isCoherent_pushforward_of_isClosedImmersion (i := i) (F := G) (hF := hG)
  have hOCpush : SheafOfModules.IsCoherent OCpush := hpushCoh OC hOC
  let V : SmoothProjectiveComplexVariety := ⟨S, p⟩
  have hSurf := surface_coherent_euler_additive V
  have hS : ∀ F : S.Modules, (SheafOfModules.IsCoherent F) →
      ∀ q : ℕ,
        FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) ∧
          (2 < q → ∀ z : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q, z = 0) := by
    intro F hF q
    obtain ⟨h1, h2⟩ := hSurf.1 F hF
    exact ⟨h1 q, fun hq z => (h2 q hq).elim z 0⟩
  have hIsOver : i.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hCC : ∀ G : C.Modules, (SheafOfModules.IsCoherent G) →
      ∀ q : ℕ,
        FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q) ∧
          (2 < q → ∀ z : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q, z = 0) := by
    intro G hG q
    obtain ⟨h1, h2⟩ := hS _ (hpushCoh G hG) q
    let e := Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i ℂ G q
    refine ⟨Module.Finite.equiv e, fun hq z => ?_⟩
    rw [← e.apply_symm_apply z, h2 hq (e.symm z), map_zero]
  have hmem (U : S.Opens) (s : Γ(S, U)) :
      I.IsLocallyMem U s ↔ i.app U s = 0 := by
    rw [← i.mem_ker_sections_iff]
    exact ⟨fun hs => I.mem_sections_of_forall_affineOpens (fun V j => hs V j.le),
      fun hs V hVU => I.map_mem_ideal hs V (homOfLE hVU)⟩
  have hcomp : inclusion ≫ restr = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun t => ?_
    exact (hmem U t.val).mp t.property
  have hmono : Mono inclusion :=
    (Scheme.Modules.toPresheafOfModules S).mono_of_mono_map
      (inferInstanceAs (Mono I.toSubmodule.ι))
  have hker : IsLimit (KernelFork.ofι inclusion hcomp) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun φ hφ => ⟨I.toSubmodule.lift φ.val (fun U s => ?_)⟩)
      (fun φ hφ => ?_) (fun φ hφ m hm => (cancel_mono inclusion).mp ?_)
    · exact (hmem U.unop (φ.val.app U s)).mpr
        (ConcreteCategory.congr_hom (congrArg (fun η => η.val.app U) hφ) s)
    · exact SheafOfModules.Hom.ext (I.toSubmodule.lift_ι φ.val _)
    · exact hm.trans (SheafOfModules.Hom.ext (I.toSubmodule.lift_ι φ.val _)).symm
  have hSE : (ShortComplex.mk inclusion restr hcomp).ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel _ hker
    mono_f := hmono
    epi_g := Scheme.Modules.Hom.epi_of_surjective_on_affineOpens restr fun U hU =>
      i.app_surjective U hU }
  have hOminus : SheafOfModules.IsCoherent Ominus := by
    let e : kernel restr ≅ Ominus := (kernelIsKernel restr).conePointUniqueUpToIso hker
    exact (SheafOfModules.isCoherent _).prop_of_iso e (SheafOfModules.IsCoherent.kernel restr)
  have hpush : Scheme.Modules.eulerCharBelow ℂ S OCpush 3 =
      Scheme.Modules.eulerCharBelow ℂ C OC 3 :=
    Scheme.Hom.eulerCharBelow_pushforward i ℂ OC 3
  have hadd := Scheme.Modules.eulerCharBelow_eq_add ℂ hSE 3
    (fun q _ _ => (hS Ominus hOminus q).1) (fun q _ => (hS OS hOS q).1)
    ⟨fun a b => by rw [(hS Ominus hOminus 3).2 (by norm_num) a,
      (hS Ominus hOminus 3).2 (by norm_num) b]⟩
  refine ⟨hCart, hInvMinus, hInvPlus, hOS, hOminus, hOCpush, hOC, hS, hCC, ⟨hcomp, hSE⟩, hpush, ?_⟩
  change Scheme.Modules.eulerCharBelow ℂ S OS 3 =
    Scheme.Modules.eulerCharBelow ℂ S Ominus 3 + Scheme.Modules.eulerCharBelow ℂ S OCpush 3 at hadd
  omega

end HodgeAtoms
