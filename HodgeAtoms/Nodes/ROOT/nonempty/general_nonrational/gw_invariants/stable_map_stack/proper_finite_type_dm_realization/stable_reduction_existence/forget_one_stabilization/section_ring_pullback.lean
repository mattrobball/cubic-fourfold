module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartRatioPullback
public import StacksFrontier.AlgebraicGeometry.Constructions.GradedSectionRingMap
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.SectionRing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_base_change

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum
open MonoidalCategory
open Stacks.GradedSections Stacks.TensorPowers
open Stacks.AlgebraicGeometry.ProjChartFromRatios Stacks.AlgebraicGeometry.ProjChartRatioPullback
open Stacks.AlgebraicGeometry.GradedSectionRingMap
open scoped TensorProduct

universe u

namespace HodgeAtoms

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- Pullback of sections of the powers of a line bundle gives an additive and multiplicative map of
section rings. -/
theorem exists_addMonoidHom_sectionRing_pullback {X Y : Scheme.{u}} (g : Y ⟶ X) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback g).obj L)] :
    ∃ Φ : sectionRing L →+ sectionRing ((Scheme.Modules.pullback g).obj L),
      (∀ (m : ℕ) (x : Γ(natTensorPow L m, ⊤)),
        Φ (DirectSum.of (powSections L) m (secOf L x)) =
          DirectSum.of (powSections ((Scheme.Modules.pullback g).obj L)) m
            (secOf ((Scheme.Modules.pullback g).obj L) (pullSection g L m x))) ∧
      ∀ a b, Φ (a * b) = Φ a * Φ b := by
  let L' := (Scheme.Modules.pullback g).obj L
  let ps : ∀ m, Γ(natTensorPow L m, ⊤) →+ Γ(natTensorPow L' m, ⊤) := fun m =>
    AddMonoidHom.mk' (pullSection g L m) fun a b => by
      unfold pullSection
      rw [map_add, map_add]
  let φ : ∀ m, powSections L m →+ powSections L' m := fun m =>
    ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y
        (natTensorPow L' m)).symm.toAddMonoidHom.comp (ps m)).comp
      (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X (natTensorPow L m)).toAddMonoidHom
  let Φ : sectionRing L →+ sectionRing L' :=
    DirectSum.toAddMonoid fun m => (DirectSum.of (powSections L') m).comp (φ m)
  have hgs : ∀ m (x : Γ(natTensorPow L m, ⊤)),
      Stacks.SectionProduct.globalSection X (natTensorPow L m) (secOf L x) = x := fun m x =>
    AddEquiv.apply_symm_apply _ _
  have hgs' : ∀ m (x : Γ(natTensorPow L' m, ⊤)),
      Stacks.SectionProduct.globalSection Y (natTensorPow L' m) (secOf L' x) = x := fun m x =>
    AddEquiv.apply_symm_apply _ _
  have hsg : ∀ m (s : powSections L m),
      secOf L (Stacks.SectionProduct.globalSection X (natTensorPow L m) s) = s := fun m s =>
    AddEquiv.symm_apply_apply _ _
  have hof : ∀ m (s : powSections L m), Φ (DirectSum.of (powSections L) m s) =
      DirectSum.of (powSections L') m
        (secOf L' (pullSection g L m
          (Stacks.SectionProduct.globalSection X (natTensorPow L m) s))) := fun m s => by
    exact DirectSum.toAddMonoid_of _ m s
  refine ⟨Φ, fun m x => ?_, fun a b => ?_⟩
  · rw [hof, hgs]
  have hmul : ∀ (m n : ℕ) (s : powSections L m) (t : powSections L n),
      Φ (DirectSum.of (powSections L) m s * DirectSum.of (powSections L) n t) =
        Φ (DirectSum.of (powSections L) m s) * Φ (DirectSum.of (powSections L) n t) := by
    intro m n s t
    rw [Stacks.SectionProduct.of_mul_of, hof, hof, hof, Stacks.SectionProduct.of_mul_of]
    congr 1
    rw [← mulSections_globalSection, Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections]
    have h := mulSections_globalSection L'
      (secOf L' (pullSection g L m
        (Stacks.SectionProduct.globalSection X (natTensorPow L m) s)))
      (secOf L' (pullSection g L n
        (Stacks.SectionProduct.globalSection X (natTensorPow L n) t)))
    rw [hgs', hgs'] at h
    rw [h]
    exact AddEquiv.symm_apply_apply _ _
  induction a using DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  | of m s =>
    induction b using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
    | of n t => exact hmul m n s t

/-- A function times a homogeneous element of the section ring is the homogeneous element of the
scaled global section. -/
theorem degreeZeroHom_mul_of_secOf {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (r : Γ(X, ⊤)) (m : ℕ) (x : Γ(natTensorPow L m, ⊤)) :
    degreeZeroHom L r * DirectSum.of (powSections L) m (secOf L x) =
      DirectSum.of (powSections L) m (secOf L (r • x)) := by
  rw [Stacks.AlgebraicGeometry.GenusOne.degreeZeroHom_mul_of]
  congr 1
  apply (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X (natTensorPow L m)).injective
  refine (Stacks.AlgebraicGeometry.GenusOne.globalSection_unitScalarEquiv_symm_comp L r
    (secOf L x)).trans ?_
  refine (congrArg (r • ·) (AddEquiv.apply_symm_apply _ x)).trans ?_
  exact (AddEquiv.apply_symm_apply _ (r • x)).symm

/-- If the direct images of all powers of a line bundle commute with base change to `K`, then the
section ring of the pulled-back bundle is the base change of the section ring. -/
theorem exists_algEquiv_sectionRing_baseChange {C : Scheme.{u}} {R K : Type u} [CommRing R]
    [CommRing K] [Algebra R K] (π : C ⟶ Spec (.of R)) [QuasiCompact π] [QuasiSeparated π]
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    [Stacks.Ample.IsInvertibleModule
      (pullback π (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      ((Scheme.Modules.pullback
        (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj L)]
    [∀ m, (natTensorPow L m).IsQuasicoherent]
    (h : ∀ m, IsIso ((Scheme.Modules.pushforwardBaseChange (CommSq.mk (pullback.condition (f := π)
      (g := Spec.map (CommRingCat.ofHom (algebraMap R K)))))).app (natTensorPow L m))) :
    letI : Algebra R (sectionRing L) :=
      ((degreeZeroHom L).comp ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom).toAlgebra
    letI : Algebra K (sectionRing ((Scheme.Modules.pullback
        (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj L)) :=
      ((degreeZeroHom _).comp ((Scheme.ΓSpecIso (.of K)).inv ≫
        (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap R K)))).appTop).hom).toAlgebra
    ∃ e : K ⊗[R] sectionRing L ≃ₐ[K] sectionRing ((Scheme.Modules.pullback
        (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj L),
      ∀ (m : ℕ) (x : Γ(natTensorPow L m, ⊤)),
        e (1 ⊗ₜ DirectSum.of (powSections L) m (secOf L x)) =
          DirectSum.of _ m (secOf _ (pullSection
            (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap R K)))) L m x)) := by
  set s := Spec.map (CommRingCat.ofHom (algebraMap R K)) with hs
  set g := pullback.fst π s with hg
  set L' := (Scheme.Modules.pullback g).obj L with hL'
  set ρ : R →+* Γ(C, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom with hρ
  set ρ' : K →+* Γ(pullback π s, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd π s).appTop).hom with hρ'
  letI : Algebra R (sectionRing L) := ((degreeZeroHom L).comp ρ).toAlgebra
  letI : Algebra K (sectionRing L') := ((degreeZeroHom L').comp ρ').toAlgebra
  have halg : ∀ c : R, algebraMap R (sectionRing L) c = degreeZeroHom L (ρ c) := fun _ => rfl
  have halg' : ∀ a : K, algebraMap K (sectionRing L') a = degreeZeroHom L' (ρ' a) := fun _ => rfl
  obtain ⟨Φ, hΦ, hΦmul⟩ := exists_addMonoidHom_sectionRing_pullback g L
  letI modR : ∀ m, Module R Γ(natTensorPow L m, ⊤) := fun m => Module.compHom _ ρ
  letI modK : ∀ m, Module K Γ((Scheme.Modules.pullback g).obj (natTensorPow L m), ⊤) :=
    fun m => Module.compHom _ ρ'
  have hbc : ∀ m, ∃ em : K ⊗[R] Γ(natTensorPow L m, ⊤) ≃ₗ[K]
      Γ((Scheme.Modules.pullback g).obj (natTensorPow L m), ⊤),
      ∀ (a : K) (x : Γ(natTensorPow L m, ⊤)), em (a ⊗ₜ x) =
        a • (show Γ((Scheme.Modules.pullback g).obj (natTensorPow L m), ⊤) from
          g.pullbackSections (natTensorPow L m) ⊤ x) := fun m =>
    exists_linearEquiv_sections_baseChange π (natTensorPow L m) (h m)
  choose em hem using hbc
  -- the pullback of a section, through the comparison of powers
  have hps : ∀ m (x : Γ(natTensorPow L m, ⊤)), pullSection g L m x =
      (pullbackNatTensorPowIso g L m).inv.app ⊤
        (show Γ((Scheme.Modules.pullback g).obj (natTensorPow L m), ⊤) from
          g.pullbackSections (natTensorPow L m) ⊤ x) := by
    intro m x
    unfold pullSection
    congr 1
    rw [Scheme.Hom.pullbackSections_apply]
    exact congrArg (fun k => k ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (natTensorPow L m)).app ⊤) x))
      (((Scheme.Modules.pullback g).obj (natTensorPow L m)).presheaf.map_id (op ⊤))
  have hinv : ∀ m (c : Γ(pullback π s, ⊤))
      (w : Γ((Scheme.Modules.pullback g).obj (natTensorPow L m), ⊤)),
      (pullbackNatTensorPowIso g L m).inv.app ⊤ (c • w) =
        c • (pullbackNatTensorPowIso g L m).inv.app ⊤ w := fun m c w =>
    Scheme.Modules.Hom.app_smul _ c w
  have hΦsmul : ∀ (c : R) m (x : Γ(natTensorPow L m, ⊤)),
      Φ (algebraMap R (sectionRing L) c * DirectSum.of (powSections L) m (secOf L x)) =
        algebraMap K (sectionRing L') (algebraMap R K c) *
          Φ (DirectSum.of (powSections L) m (secOf L x)) := by
    intro c m x
    rw [halg, halg', degreeZeroHom_mul_of_secOf, hΦ, hΦ, degreeZeroHom_mul_of_secOf]
    congr 2
    rw [hps, hps]
    refine Eq.trans ?_ (hinv m _ _)
    congr 1
    have h1 : em m ((1 : K) ⊗ₜ[R] (c • x)) = em m (algebraMap R K c ⊗ₜ[R] x) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [hem, hem, one_smul] at h1
    exact h1
  have hΦalg : ∀ (c : R) (y : sectionRing L), Φ (algebraMap R (sectionRing L) c * y) =
      algebraMap K (sectionRing L') (algebraMap R K c) * Φ y := by
    intro c y
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | of m t =>
      have ht : secOf L (Stacks.SectionProduct.globalSection C (natTensorPow L m) t) = t :=
        AddEquiv.symm_apply_apply _ _
      rw [← ht]
      exact hΦsmul c m _
  -- the comparison map `a ⊗ y ↦ a * Φ y`
  let f₀ : K →+ sectionRing L →+ sectionRing L' :=
    AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (algebraMap K (sectionRing L') a)).comp Φ)
      fun a b => by
        ext y
        simp [add_mul]
  let F : K ⊗[R] sectionRing L →+ sectionRing L' :=
    TensorProduct.liftAddHom f₀ fun c a y => by
      show algebraMap K (sectionRing L') (c • a) * Φ y =
        algebraMap K (sectionRing L') a * Φ (c • y)
      rw [Algebra.smul_def c a, Algebra.smul_def c y, hΦalg, map_mul]
      ring
  have hF : ∀ (a : K) (y : sectionRing L), F (a ⊗ₜ y) = algebraMap K (sectionRing L') a * Φ y :=
    fun _ _ => rfl
  -- the degree `m` pieces, linearly over `R`
  let lin : ∀ m, Γ(natTensorPow L m, ⊤) →ₗ[R] sectionRing L := fun m =>
    { toFun := fun x => DirectSum.of (powSections L) m (secOf L x)
      map_add' := fun x y => by
        have : secOf L (x + y) = secOf L x + secOf L y := map_add
          (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv C (natTensorPow L m)).symm x y
        rw [this, map_add]
      map_smul' := fun c x => by
        show DirectSum.of (powSections L) m (secOf L (ρ c • x)) =
          c • DirectSum.of (powSections L) m (secOf L x)
        rw [Algebra.smul_def, halg, degreeZeroHom_mul_of_secOf] }
  have hFlin : ∀ (m : ℕ) (z : K ⊗[R] Γ(natTensorPow L m, ⊤)), F ((lin m).baseChange K z) =
      DirectSum.of (powSections L') m
        (secOf L' ((pullbackNatTensorPowIso g L m).inv.app ⊤ (em m z))) := by
    intro m z
    have hadd : ∀ u v : Γ(natTensorPow L' m, ⊤),
        DirectSum.of (powSections L') m (secOf L' (u + v)) =
          DirectSum.of (powSections L') m (secOf L' u) +
            DirectSum.of (powSections L') m (secOf L' v) := fun u v => by
      have : secOf L' (u + v) = secOf L' u + secOf L' v := map_add
        (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv _ (natTensorPow L' m)).symm u v
      rw [this, map_add]
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, hadd]
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, hF, hem]
      change algebraMap K (sectionRing L') a * Φ (DirectSum.of (powSections L) m (secOf L x)) = _
      rw [hΦ, halg', degreeZeroHom_mul_of_secOf, hps]
      congr 2
      exact (hinv m _ _).symm
  let θ : sectionRing L' →+ K ⊗[R] sectionRing L :=
    DirectSum.toAddMonoid fun m =>
      ((lin m).baseChange K).toAddMonoidHom.comp <|
        (em m).symm.toAddEquiv.toAddMonoidHom.comp <|
          ((pullbackNatTensorPowIso g L m).hom.app ⊤).hom.comp
            (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv _
              (natTensorPow L' m)).toAddMonoidHom
  have hθof : ∀ (m : ℕ) (w : Γ(natTensorPow L' m, ⊤)),
      θ (DirectSum.of (powSections L') m (secOf L' w)) =
        (lin m).baseChange K ((em m).symm ((pullbackNatTensorPowIso g L m).hom.app ⊤ w)) := by
    intro m w
    refine (DirectSum.toAddMonoid_of _ m _).trans ?_
    refine congrArg (fun v => (lin m).baseChange K ((em m).symm
      ((pullbackNatTensorPowIso g L m).hom.app ⊤ v))) ?_
    exact AddEquiv.apply_symm_apply _ w
  have hhi : ∀ (m : ℕ) (v : Γ((Scheme.Modules.pullback g).obj (natTensorPow L m), ⊤)),
      (pullbackNatTensorPowIso g L m).hom.app ⊤
        ((pullbackNatTensorPowIso g L m).inv.app ⊤ v) = v := fun m v =>
    congrArg (fun k => (Scheme.Modules.Hom.app k ⊤) v) (pullbackNatTensorPowIso g L m).inv_hom_id
  have hih : ∀ (m : ℕ) (w : Γ(natTensorPow L' m, ⊤)),
      (pullbackNatTensorPowIso g L m).inv.app ⊤
        ((pullbackNatTensorPowIso g L m).hom.app ⊤ w) = w := fun m w =>
    congrArg (fun k => (Scheme.Modules.Hom.app k ⊤) w) (pullbackNatTensorPowIso g L m).hom_inv_id
  have hleft : ∀ z, θ (F z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul a y =>
      induction y using DirectSum.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
      | of m t =>
        have ht : secOf L (Stacks.SectionProduct.globalSection C (natTensorPow L m) t) = t :=
          AddEquiv.symm_apply_apply _ _
        rw [← ht]
        generalize Stacks.SectionProduct.globalSection C (natTensorPow L m) t = x
        have h2 : a ⊗ₜ[R] DirectSum.of (powSections L) m (secOf L x) =
            (lin m).baseChange K (a ⊗ₜ[R] x) := rfl
        rw [h2, hFlin, hθof, hhi, LinearEquiv.symm_apply_apply]
  have hsurj : Function.Surjective F := by
    intro w
    change w ∈ F.range
    induction w using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add u v hu hv => exact add_mem hu hv
    | of m t =>
      have ht : secOf L' (Stacks.SectionProduct.globalSection _ (natTensorPow L' m) t) = t :=
        AddEquiv.symm_apply_apply _ _
      rw [← ht]
      generalize Stacks.SectionProduct.globalSection _ (natTensorPow L' m) t = w
      refine ⟨(lin m).baseChange K ((em m).symm ((pullbackNatTensorPowIso g L m).hom.app ⊤ w)), ?_⟩
      rw [hFlin, LinearEquiv.apply_symm_apply, hih]
  have h1 : Φ 1 = 1 := by
    have hfix : ∀ z, Φ 1 * F z = F z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, mul_add, hu, hv]
      | tmul a y => rw [hF, mul_left_comm, ← hΦmul, one_mul]
    obtain ⟨z, hz⟩ := hsurj 1
    have := hfix z
    rwa [hz, mul_one] at this
  have hF1 : F 1 = 1 := by
    rw [Algebra.TensorProduct.one_def, hF, map_one, h1, one_mul]
  have hFmul : ∀ z z', F (z * z') = F z * F z' := by
    intro z z'
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [add_mul, map_add, map_add, hu, hv, add_mul]
    | tmul a y =>
      induction z' using TensorProduct.inductionOn with
      | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv, mul_add]
      | tmul a' y' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hF, hF, hF, map_mul, hΦmul]
        ring
  let e₀ : K ⊗[R] sectionRing L ≃+* sectionRing L' :=
    { AddEquiv.ofBijective F ⟨Function.LeftInverse.injective hleft, hsurj⟩ with
      map_mul' := hFmul }
  have hcomm : ∀ a : K, e₀ (algebraMap K (K ⊗[R] sectionRing L) a) =
      algebraMap K (sectionRing L') a := by
    intro a
    change F (a ⊗ₜ[R] 1) = _
    rw [hF, h1, mul_one]
  refine ⟨AlgEquiv.ofRingEquiv e₀ hcomm, fun m x => ?_⟩
  change F (1 ⊗ₜ[R] DirectSum.of (powSections L) m (secOf L x)) = _
  rw [hF, map_one, one_mul, hΦ]

end HodgeAtoms
