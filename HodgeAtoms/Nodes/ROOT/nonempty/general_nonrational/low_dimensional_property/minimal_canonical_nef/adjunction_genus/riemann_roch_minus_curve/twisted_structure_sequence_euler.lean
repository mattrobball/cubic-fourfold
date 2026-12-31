module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.integral_curve_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler.surface_coherent_euler_additive
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Locality
import Oka.AlgebraicGeometry.Modules.Coherent
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# The Euler characteristic of the twisted structure sequence of a curve on a surface

Let `S` be a smooth connected projective surface over `ℂ` (structure morphism `p`) and
`i : C ⟶ S` an integral curve on `S` (an integral closed subscheme of topological Krull
dimension one). Then:

* `O_S(-C)` is the ideal sheaf `i.ker.toModules` of `C`;
* `O_S(C)` is its dual `Hom(O_S(-C), O_S)`, the internal Hom of `𝒪_S`-modules;
* `ω_S = Ω²_{S/ℂ} = ∧² Ω_{S/ℂ}` is the determinant sheaf `HodgeAtoms.determinantSheaf S 2` of the
  sheaf of relative Kähler differentials `kahler_differentials S p`;
* `L = ω_S ⊗ O_S(C)` and `L|_C = i^* L` (module pullback along `i`);
* `χ(S, F) = Σ_j (-1)^j dim_ℂ H^j(S, F)` is Tau Ceti's `Scheme.Modules.eulerCharBelow ℂ S F 3`,
  the alternating sum over the degrees `j ≤ 2`; coherent cohomology on the projective scheme
  `S` (of dimension two) and on `C` (of dimension one) is finite-dimensional and vanishes above
  degree two, so this truncated sum is the full Euler characteristic.

The conclusion is `χ(C, L|_C) = χ(S, L) - χ(S, ω_S)` (Reid, *Chapters on algebraic surfaces*,
§3.6), from the exact sequence `0 → ω_S → L → i_*(L|_C) → 0`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler"]
theorem twisted_structure_sequence_euler
    (S : Scheme.{0}) (p : S ⟶ Spec (.of ℂ))
    [IsProjective p] [SmoothOfRelativeDimension 2 p] [ConnectedSpace S]
    (C : Scheme.{0}) [AlgebraicGeometry.IsIntegral C] (i : C ⟶ S) [IsClosedImmersion i]
    (hC : topologicalKrullDim C = 1) :
    letI : S.Over (Spec (.of ℂ)) := ⟨p⟩
    letI : C.Over (Spec (.of ℂ)) := ⟨i ≫ p⟩
    let OS : S.Modules := SheafOfModules.unit S.ringCatSheaf
    let O_S_C : S.Modules := (ihom i.ker.toModules).obj OS
    let ωS : S.Modules :=
      (SheafOfModules.exteriorPower S.sheaf 2).obj (S.relativeDifferentials ℂ)
    let L : S.Modules := ωS ⊗ O_S_C
    let LC : C.Modules := (Scheme.Modules.pullback i).obj L
    Scheme.Modules.eulerCharBelow ℂ C LC 3 =
      Scheme.Modules.eulerCharBelow ℂ S L 3 - Scheme.Modules.eulerCharBelow ℂ S ωS 3 := by
  classical
  let instS : S.Over (Spec (.of ℂ)) := ⟨p⟩
  let instC : C.Over (Spec (.of ℂ)) := ⟨i ≫ p⟩
  intro OS O_S_C ωS L LC
  have hSm : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  have hNoethS : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  have hRegS : ∀ x : S, IsRegularLocalRing (S.presheaf.stalk x) := fun x =>
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth p x
  have hIntS : AlgebraicGeometry.IsIntegral S :=
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk S
  have : SmoothOfRelativeDimension 2 (S ↘ Spec (.of ℂ)) := ‹SmoothOfRelativeDimension 2 p›
  let : AlgebraicGeometry.IsIntegral (Over.mk p).left := hIntS
  let : IsProjective (Over.mk p).hom := ‹IsProjective p›
  let : SmoothOfRelativeDimension 2 (Over.mk p).hom := ‹SmoothOfRelativeDimension 2 p›
  let I : S.IdealSheafData := i.ker
  let Ominus : S.Modules := I.toModules
  have hCart : I.IsEffectiveCartierIdeal :=
    HodgeAtoms.integral_curve_cartier (Over.mk p) C i hC
  have hInvMinus : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S Ominus :=
    «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible»
      I hCart
  have hInvPlus : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S O_S_C :=
    SheafOfModules.IsInvertible.dual (R := S.sheaf) Ominus
  let Ω2 : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank S 2 :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials ℂ S 2
  let ωInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant S 2).obj Ω2
  have hωEq : ωInv.obj = ωS := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  have hInvω : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S ωS := hωEq ▸ ωInv.property
  let ωInv' : TauCeti.AlgebraicGeometry.InvertibleSheaf S := ⟨ωS, hInvω⟩
  let OplusInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S := ⟨O_S_C, hInvPlus⟩
  have hInvL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S L :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S).prop_of_iso
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso ωInv' OplusInv)
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct ωInv' OplusInv).property
  have hCohOfInv : ∀ (M : S.Modules),
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S M → SheafOfModules.IsCoherent M := by
    intro M hM
    let : TauCeti.SheafOfModules.IsInvertible (R := S.ringCatSheaf) M := hM
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
    have hunit : SheafOfModules.IsCoherent OS := Scheme.isCoherent_unit S
    have hover (k : t.I) :
        SheafOfModules.IsCoherent.{0, 0, 0} (R := S.ringCatSheaf.over (t.X k)) (M.over (t.X k)) := by
      have hu := SheafOfModules.IsCoherent.over OS (t.X k)
      exact (SheafOfModules.isCoherent.{0, 0, 0} (S.ringCatSheaf.over (t.X k))).prop_of_iso
        ((TauCeti.SheafOfModules.freePUnitIsoUnit (S.ringCatSheaf.over (t.X k))).symm ≪≫ t.iso k) hu
    exact SheafOfModules.IsCoherent.of_coversTop M t.X t.coversTop
  let LInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S := ⟨L, hInvL⟩
  let Lflf : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree S).obj LInv
  have hLflfObj : Lflf.obj = L := ObjectProperty.ιOfLE_obj_obj _ _
  have : L.IsLocallyFree := Scheme.Modules.isLocallyFree_of_isInvertible L
  have : L.IsFiniteType := TauCeti.AlgebraicGeometry.SheafOfModules.isFiniteType_of_isInvertible
  let inclusion : Ominus ⟶ OS :=
    Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
  let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let OCpush : S.Modules := (Scheme.Modules.pushforward i).obj OC
  let restr : OS ⟶ OCpush :=
    SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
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
  have hker : Limits.IsLimit (Limits.KernelFork.ofι inclusion hcomp) := by
    refine Limits.KernelFork.IsLimit.ofι _ _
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
  have hSE_L : ((ShortComplex.mk inclusion restr hcomp).map (tensorLeft L)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft L hSE
  let OminusInv : TauCeti.AlgebraicGeometry.InvertibleSheaf S := ⟨Ominus, hInvMinus⟩
  let e₁ : L ⊗ Ominus ≅ ωS :=
    (α_ ωS O_S_C Ominus) ≪≫
      whiskerLeftIso ωS (β_ O_S_C Ominus ≪≫
        eqToIso (congrArg (Ominus ⊗ ·)
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj OminusInv)).symm ≪≫
        TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIso OminusInv) ≪≫
      ρ_ ωS
  let e₂ : L ⊗ OS ≅ L :=
    eqToIso (congrArg (L ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq S.sheaf).symm) ≪≫ ρ_ L
  let e₃ : L ⊗ OCpush ≅ (Scheme.Modules.pushforward i).obj LC :=
    eqToIso (by
        rw [hLflfObj]
        exact congrArg (fun F => L ⊗ (Scheme.Modules.pushforward i).obj F)
          (TauCeti.SheafOfModules.tensorUnit_eq C.sheaf).symm) ≪≫
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.tensorPushforwardUnitIso i Lflf ≪≫
      (Scheme.Modules.pushforward i).mapIso
        (eqToIso (by
          rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj, hLflfObj]))
  have hCoh₁ : SheafOfModules.IsCoherent (L ⊗ Ominus) := by
    have := hCohOfInv ωS hInvω
    exact SheafOfModules.IsCoherent.of_iso e₁.symm
  have hCoh₂ : SheafOfModules.IsCoherent (L ⊗ OS) := by
    have := hCohOfInv L hInvL
    exact SheafOfModules.IsCoherent.of_iso e₂.symm
  let V : SmoothProjectiveComplexVariety := ⟨S, p⟩
  have hSurf := surface_coherent_euler_additive V
  have h₁ := hSurf.1 (L ⊗ Ominus) hCoh₁
  have h₂ := hSurf.1 (L ⊗ OS) hCoh₂
  have hadd := Scheme.Modules.eulerCharBelow_eq_add ℂ hSE_L 3
    (fun q _ _ => h₁.1 q) (fun q _ => h₂.1 q) (h₁.2 3 (by norm_num))
  have hIsOver : i.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hpush : Scheme.Modules.eulerCharBelow ℂ S ((Scheme.Modules.pushforward i).obj LC) 3 =
      Scheme.Modules.eulerCharBelow ℂ C LC 3 :=
    Scheme.Hom.eulerCharBelow_pushforward i ℂ LC 3
  change Scheme.Modules.eulerCharBelow ℂ S (L ⊗ OS) 3 =
    Scheme.Modules.eulerCharBelow ℂ S (L ⊗ Ominus) 3 +
      Scheme.Modules.eulerCharBelow ℂ S (L ⊗ OCpush) 3 at hadd
  rw [Scheme.Modules.eulerCharBelow_congr ℂ e₂ 3,
      Scheme.Modules.eulerCharBelow_congr ℂ e₁ 3,
      Scheme.Modules.eulerCharBelow_congr ℂ e₃ 3, hpush] at hadd
  omega

end HodgeAtoms
