module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveSpace
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».sheaf_pullback_local_predicate
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

theorem schemeDifferentialPair_overSpec_iso_relativeDifferentials
    {R : Type u} [CommRing R] (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of R))
    [Y.Over (Spec (CommRingCat.of R))] (hq : q = Y ↘ Spec (CommRingCat.of R)) :
    ∃ e : (HodgeAtoms.schemeDifferentialPair q).1 ≅ Y.relativeDifferentials R,
      ∀ (U : (Opens Y)ᵒᵖ) (s : Γ(Y, U.unop)),
        e.hom.val.app U ((HodgeAtoms.schemeDifferentialPair q).2.d (X := U) s) =
          (Y.universalDerivation R).d (X := U) s := by
  subst hq
  let η := Y.universalDerivation R
  set α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (Y ↘ Spec (CommRingCat.of R)).base).homEquiv
      (Spec (CommRingCat.of R)).sheaf Y.sheaf).symm ⟨(Y ↘ Spec (CommRingCat.of R)).c⟩ with hα
  have hvanish : ∀ (T : (Opens Y)ᵒᵖ)
      (s : ((TopCat.Sheaf.pullback CommRingCat.{u} (Y ↘ Spec (CommRingCat.of R)).base).obj
        (Spec (CommRingCat.of R)).sheaf).obj.obj T),
      η.d (X := T) (α.hom.app T s) = 0 := by
    let PP : ∀ (T₀ : (Opens Y)ᵒᵖ), Y.sheaf.obj.obj T₀ → Prop :=
      fun T₀ a => η.d (X := T₀) a = 0
    have hloc : ∀ {ι : Type u} (U : ι → Opens Y) (s₀ : Y.sheaf.obj.obj (op (iSup U))),
        (∀ i, PP (op (U i)) (Y.sheaf.obj.map (Opens.leISup U i).op s₀)) → PP (op (iSup U)) s₀ := by
      intro ι U s₀ hs
      let Fs : TopCat.Sheaf AddCommGrpCat.{u} Y :=
        ⟨(Y.relativeDifferentials R).val.presheaf, (Y.relativeDifferentials R).isSheaf⟩
      refine Fs.eq_of_locally_eq U _ 0 (fun i => ?_)
      change (Y.relativeDifferentials R).val.map (Opens.leISup U i).op (η.d s₀) =
        (Y.relativeDifferentials R).val.map (Opens.leISup U i).op 0
      rw [map_zero]
      exact (η.d_map (Opens.leISup U i).op s₀).symm.trans (hs i)
    let cTop : (Spec (CommRingCat.of R)).sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat.{u} (Y ↘ Spec (CommRingCat.of R)).base).obj Y.sheaf :=
      ⟨(Y ↘ Spec (CommRingCat.of R)).c⟩
    let z : ((Scheme.Modules.pushforward (Y ↘ Spec (CommRingCat.of R))).obj
        (Y.relativeDifferentials R)).Derivation R :=
      { d := 0
        d_mul := by intros; simp
        d_map := by intros; exact (map_zero _).symm
        d_app := by intros; simp }
    have hpush0 : TauCeti.AlgebraicGeometry.pushforwardDerivation R (Y ↘ Spec (CommRingCat.of R)) η = z := by
      apply TauCeti.AlgebraicGeometry.Scheme.Modules.Derivation.Spec_ext (R := R)
        (A := CommRingCat.of R)
      intro a
      have h1 := (TauCeti.AlgebraicGeometry.pushforwardDerivation R (Y ↘ Spec (CommRingCat.of R)) η).d_app
        (X := op ⊤) a
      rw [TauCeti.AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_Spec_app_apply] at h1
      simpa [z] using h1
    have hh : ∀ (T₀ : (Opens (Spec (CommRingCat.of R)))ᵒᵖ)
        (g : (Spec (CommRingCat.of R)).sheaf.obj.obj T₀),
        PP (op ((Opens.map (Y ↘ Spec (CommRingCat.of R)).base).obj T₀.unop)) (cTop.hom.app T₀ g) := by
      intro T₀ g
      have h := congrArg (fun d => d.d (X := T₀) g) hpush0
      have h' : (TauCeti.AlgebraicGeometry.pushforwardDerivation R (Y ↘ Spec (CommRingCat.of R)) η).d
          (X := T₀) g =
          η.d (X := op ((Y ↘ Spec (CommRingCat.of R)) ⁻¹ᵁ T₀.unop))
            ((Y ↘ Spec (CommRingCat.of R)).app T₀.unop g) :=
        TauCeti.AlgebraicGeometry.pushforwardDerivation_d R (Y ↘ Spec (CommRingCat.of R)) η T₀.unop g
      rw [h'] at h
      exact h
    exact HodgeAtoms.spec_kTrick_proj Y.sheaf PP (fun _ => map_zero _)
      (fun T₀ => PresheafOfModulesOfCommRing.Derivation.d_one η T₀)
      (fun _ _ _ ha hb => by simp only [PP] at *; rw [map_add, ha, hb, add_zero])
      (fun _ _ ha => by simp only [PP] at *; rw [map_neg, ha, neg_zero])
      (fun _ _ _ ha hb => by simp only [PP] at *; rw [η.d_mul, ha, hb, smul_zero, smul_zero, add_zero])
      (fun i _ ha => by simp only [PP] at *; change η.d (Y.presheaf.map i _) = 0; rw [η.d_map, ha]; exact map_zero _)
      hloc (f := (Y ↘ Spec (CommRingCat.of R)).base) (F := (Spec (CommRingCat.of R)).sheaf) (h := cTop) hh
  let ηAsα : PresheafOfModulesOfCommRing.Derivation' (Y.relativeDifferentials R).val α.hom :=
    { d := η.d, d_mul := η.d_mul, d_map := η.d_map, d_app := fun s => hvanish _ s }
  let g : (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1 ⟶
      Y.relativeDifferentials R :=
    (Equiv.ofBijective _ (HodgeAtoms.sheafDifferentialPair_universal α
      (Y.relativeDifferentials R))).symm ηAsα
  have hunit : ∀ (x : Γ(Spec (CommRingCat.of R), ⊤)),
      α.hom.app (op ((Y ↘ Spec (CommRingCat.of R)) ⁻¹ᵁ ⊤))
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
          (Y ↘ Spec (CommRingCat.of R)).base).unit.app
          (Spec (CommRingCat.of R)).sheaf |>.hom.app (op ⊤) x) =
        (Y ↘ Spec (CommRingCat.of R)).app ⊤ x := by
    intro x
    have hhom := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
        (Y ↘ Spec (CommRingCat.of R)).base).homEquiv_unit
      (X := (Spec (CommRingCat.of R)).sheaf) (Y := Y.sheaf) α
    rw [hα, Equiv.apply_symm_apply] at hhom
    exact (congrArg (fun f => f.hom.app (op ⊤) x) hhom).symm
  have hun : ∀ (x : Γ(Spec (CommRingCat.of R), ⊤)),
      (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d
        ((Y ↘ Spec (CommRingCat.of R)).app ⊤ x) = 0 := by
    intro x
    rw [← hunit x]
    exact (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d_app _
  let dOf : (show Y.Modules from
      (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1).Derivation R :=
    { d := (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d
      d_mul := (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d_mul
      d_map := (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d_map
      d_app := by
        intro T r
        rw [Scheme.baseRingToStructurePresheaf_app]
        erw [(HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d_map]
        show (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1.val.map
            (Opens.leTop T.unop).op
            ((HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d
              (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections R Y r)) = 0
        rw [AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply]
        have hx : (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.d
            ((Y ↘ Spec (CommRingCat.of R)).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = 0 :=
          hun ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
        rw [hx]
        exact map_zero _ }
  let f : Y.relativeDifferentials R ⟶
      (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1 :=
    (Scheme.relativeDifferentialsHomEquiv R Y (show Y.Modules from
      (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1)).symm dOf
  have eq1 : η.postcomp f.val = dOf := by
    rw [← Scheme.relativeDifferentialsHomEquiv_apply R Y f]
    exact Equiv.apply_symm_apply _ dOf
  have eq2 : (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.postcomp g.val =
      ηAsα :=
    Equiv.ofBijective_apply_symm_apply _ (HodgeAtoms.sheafDifferentialPair_universal α
      (Y.relativeDifferentials R)) ηAsα
  have hgf : g ≫ f = 𝟙 _ := by
    apply (HodgeAtoms.sheafDifferentialPair_universal α (show Y.Modules from
      (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1)).injective
    show (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.postcomp ((g ≫ f).val) =
      (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).2.postcomp
        (((𝟙 (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1) :
          (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1 ⟶
          (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1).val)
    have hv : (g ≫ f).val = g.val ≫ f.val := rfl
    rw [hv, PresheafOfModulesOfCommRing.Derivation.postcomp_comp, eq2]
    ext U b
    exact PresheafOfModulesOfCommRing.Derivation.congr_d eq1 b
  have hfg : f ≫ g = 𝟙 _ := by
    apply Scheme.relativeDifferentials_hom_ext R Y
    intro U b
    change g.val.app U (f.val.app U (η.d b)) = η.d b
    have h1 := PresheafOfModulesOfCommRing.Derivation.congr_d eq1 b
    have h2 := PresheafOfModulesOfCommRing.Derivation.congr_d eq2 b
    change f.val.app U (η.d b) = (HodgeAtoms.schemeDifferentialPair _).2.d b at h1
    change g.val.app U ((HodgeAtoms.schemeDifferentialPair _).2.d b) = η.d b at h2
    rw [h1, h2]
  exact ⟨{ hom := g, inv := f, hom_inv_id := hgf, inv_hom_id := hfg },
    fun U s => PresheafOfModulesOfCommRing.Derivation.congr_d eq2 s⟩

private def projSwapSuccPerm {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin n) :=
  ((finSuccAboveEquiv 0).trans ((Equiv.swap 0 i).subtypeEquiv fun j => by
    simp [Equiv.swap_apply_eq_iff])).trans (finSuccAboveEquiv i).symm

private theorem succAbove_projSwapSuccPerm {n : ℕ} (i : Fin (n + 1)) (m : Fin n) :
    i.succAbove (projSwapSuccPerm i m) = Equiv.swap 0 i m.succ := by
  change (finSuccAboveEquiv i (projSwapSuccPerm i m)).val = _
  simp [projSwapSuccPerm, finSuccAboveEquiv_apply]

private theorem sign_projSwapSuccPerm {n : ℕ} (i : Fin (n + 1)) :
    (if i = 0 then (1 : ℤ) else -1) * (Equiv.Perm.sign (projSwapSuccPerm i) : ℤ) =
      (-1 : ℤ) ^ (i : ℕ) := by
  induction i using Fin.induction with
  | zero =>
    have h1 : projSwapSuccPerm (0 : Fin (n + 1)) = 1 := by
      apply Equiv.ext
      intro m
      apply Fin.succAbove_right_injective (p := (0 : Fin (n + 1)))
      rw [succAbove_projSwapSuccPerm]
      simp
    simp [h1]
  | succ k ih =>
    by_cases hk : k.val = 0
    · have h1 : projSwapSuccPerm k.succ = 1 := by
        apply Equiv.ext
        intro m
        apply Fin.succAbove_right_injective (p := k.succ)
        rw [succAbove_projSwapSuccPerm]
        simp only [Equiv.Perm.coe_one, id_eq]
        by_cases hm : m.val = 0
        · have hms : m.succ = k.succ := Fin.ext (by simp [hm, hk])
          rw [hms, Equiv.swap_apply_right]
          have hlt : m.castSucc < k.succ := by
            show m.val < k.val + 1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          exact Fin.ext (by simp [hm])
        · have hm0 : m.succ ≠ 0 := Fin.succ_ne_zero m
          have hm1 : m.succ ≠ k.succ := fun h => hm (by have := congrArg Fin.val h; simp at this; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hm0 hm1]
          have hge : k.succ ≤ m.castSucc := by
            show k.val + 1 ≤ m.val; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hks : k.succ ≠ 0 := Fin.succ_ne_zero k
      rw [h1, map_one, ite_eq_right hks]
      simp [hk]
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val + 1 = k.val :=
        ⟨⟨k.val - 1, by omega⟩, by dsimp; omega⟩
      have hjk : j ≠ k := fun h => by omega
      have hmul : projSwapSuccPerm k.succ = projSwapSuccPerm k.castSucc * Equiv.swap j k := by
        apply Equiv.ext
        intro m
        apply Fin.succAbove_right_injective (p := k.succ)
        rw [succAbove_projSwapSuccPerm]
        by_cases hmj : m = j
        · rw [hmj, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          have hkm : (projSwapSuccPerm k.castSucc k).val = k.val := by
            have h1 := succAbove_projSwapSuccPerm k.castSucc k
            have hne0 : k.succ ≠ 0 := Fin.succ_ne_zero k
            have hnek : k.succ ≠ k.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hnek] at h1
            have hge : ¬ (projSwapSuccPerm k.castSucc k).castSucc < k.castSucc := by
              intro hlt
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h1
              have hval := congrArg Fin.val h1
              simp only [Fin.val_castSucc, Fin.val_succ] at hval
              have hltv : (projSwapSuccPerm k.castSucc k).val < k.val := hlt
              omega
            rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hge)] at h1
            exact congrArg Fin.val (Fin.succ_injective n h1)
          have hlt : (projSwapSuccPerm k.castSucc k).castSucc < k.succ := by
            show (projSwapSuccPerm k.castSucc k).val < k.val + 1
            omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
          have hneks : j.succ ≠ k.succ := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_succ] at hval
            omega
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hneks]
          exact Fin.ext (by simp [hkm, hj])
        · by_cases hmk : m = k
          · rw [hmk, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
            have h0 : (projSwapSuccPerm k.castSucc j).val = 0 := by
              have h1 := succAbove_projSwapSuccPerm k.castSucc j
              have hjeq : j.succ = k.castSucc := Fin.ext (by simp [hj])
              rw [hjeq, Equiv.swap_apply_right] at h1
              by_cases hlt : (projSwapSuccPerm k.castSucc j).castSucc < k.castSucc
              · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h1
                exact congrArg Fin.val h1
              · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)] at h1
                exact absurd h1 (Fin.succ_ne_zero _)
            have h0lt : (projSwapSuccPerm k.castSucc j).castSucc < k.succ := by
              show (projSwapSuccPerm k.castSucc j).val < k.val + 1; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ h0lt]
            exact Fin.ext (by simp [h0])
          · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmj hmk]
            have hms : m.succ ≠ k.succ := fun h => hmk (Fin.succ_injective n h)
            have hms0 : m.succ ≠ 0 := Fin.succ_ne_zero m
            have hmsc : m.succ ≠ k.castSucc := fun h => by
              have hval := congrArg Fin.val h
              simp only [Fin.val_succ, Fin.val_castSucc] at hval
              exact hmj (Fin.ext (by omega))
            rw [Equiv.swap_apply_of_ne_of_ne hms0 hms]
            have h1 := succAbove_projSwapSuccPerm k.castSucc m
            rw [Equiv.swap_apply_of_ne_of_ne hms0 hmsc] at h1
            by_cases hlt : (projSwapSuccPerm k.castSucc m).castSucc < k.castSucc
            · have hlt' : (projSwapSuccPerm k.castSucc m).castSucc < k.succ :=
                lt_trans hlt Fin.castSucc_lt_succ
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h1
              exact h1.symm
            · have hge : k.castSucc ≤ (projSwapSuccPerm k.castSucc m).castSucc := le_of_not_gt hlt
              rw [Fin.succAbove_of_le_castSucc _ _ hge] at h1
              have hne : (projSwapSuccPerm k.castSucc m) ≠ k := by
                intro heq
                rw [heq] at h1
                exact hmk (Fin.succ_injective n h1.symm)
              have hge' : k.succ ≤ (projSwapSuccPerm k.castSucc m).castSucc := by
                show k.val + 1 ≤ (projSwapSuccPerm k.castSucc m).val
                have hle : k.val ≤ (projSwapSuccPerm k.castSucc m).val := hge
                have hne' : (projSwapSuccPerm k.castSucc m).val ≠ k.val :=
                  fun h => hne (Fin.ext h)
                omega
              rw [Fin.succAbove_of_le_castSucc _ _ hge']
              exact h1.symm
      have hkc : k.castSucc ≠ 0 := fun h => hk (congrArg Fin.val h)
      have hks : k.succ ≠ 0 := Fin.succ_ne_zero k
      rw [hmul, map_mul, Equiv.Perm.sign_swap hjk]
      simp only [ite_eq_right hks, Units.val_neg, mul_neg, mul_one]
      simp only [ite_eq_right hkc, Fin.val_castSucc] at ih
      have ih' : (Equiv.Perm.sign (projSwapSuccPerm k.castSucc) : ℤ) =
          -((-1 : ℤ) ^ (k : ℕ)) := by linarith
      rw [ih']
      simp [pow_succ]

/-- The top differential isomorphism with the projective twist, normalized on the
ordered standard affine coordinates. -/
@[blueprint "projective_space_differential_twist"]
theorem projectiveSpaceDifferentialTwist
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let A := homogeneousSubmodule R M
    let P := Proj A
    let S := Spec (CommRingCat.of R)
    let p := projToSpec R M
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let ω := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom
    let sheafify := PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)
    let Ω := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj ω
    let d := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
      (sheafify.unit.app ω)
    let W := (SheafOfModules.exteriorPower P.sheaf n).obj Ω
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let x (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b (ULift.up i))
    let hx (i : Fin (n + 1)) : x i ∈ A 1 := ι_mem_homogeneousSubmodule R M _
    ∃! e : W ≅ T, ∀ i : Fin (n + 1),
      let U := Proj.basicOpen A (x i)
      let y (j : Fin n) : Γ(P, U) :=
        (Proj.awayToSection A (x i))
          (HomogeneousLocalization.Away.mk A (hx i) 1 (x (i.succAbove j)) (by simpa using hx _))
      let V := PresheafOfModulesOfCommRing.obj (R := P.presheaf) Ω.val (op U)
      let v := ModuleCat.exteriorPower.mk (M := V) (n := n) (fun j : Fin n => d.d (y j))
      let unit := (PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower n).obj Ω.val)
      let wedge := (SheafOfModules.exteriorPowerIso n Ω).inv.val.app (op U)
        (unit.app (op U) v)
      let generator := Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
        (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
        SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx i))
        U (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])
      e.hom.val.app (op U) wedge = (-1 : ℤ) ^ (i : ℕ) • generator := by
  intro A P S p α ω sheafify Ω d W T x hx
  let b' : Module.Basis (Fin (n + 1)) R M :=
    b.reindex (Equiv.ulift : ULift.{u} (Fin (n + 1)) ≃ Fin (n + 1))
  have hb' : ∀ i : Fin (n + 1), b' i = b (ULift.up i) := fun i => b.reindex_apply _ i
  let U (i : Fin (n + 1)) := Proj.basicOpen A (x i)
  have hCover : (⨆ i, U i) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M _ ((funext hb') ▸ b'.span_eq)
  obtain ⟨eΩ, heΩ⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials (R := R) P p rfl
  let eW : W ≅ (SheafOfModules.exteriorPower P.sheaf n).obj (P.relativeDifferentials R) :=
    (SheafOfModules.exteriorPower P.sheaf n).mapIso eΩ
  let e₀ : W ≅ T := eW ≪≫ b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf
  have hgen : ∀ i : Fin (n + 1),
      Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
        (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
        SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx i))
        (U i) (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)]) =
      Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) (U i) le_rfl := by
    intro i
    apply Proj.twistingSheaf.ext
    intro pt
    have h0 : (-1 + -(n : ℤ)).toNat = 0 := by omega
    simp [Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.const, h0]
  have he₀ : ∀ i : Fin (n + 1),
      let y (j : Fin n) : Γ(P, U i) :=
        (Proj.awayToSection A (x i))
          (HomogeneousLocalization.Away.mk A (hx i) 1 (x (i.succAbove j)) (by simpa using hx _))
      let V := PresheafOfModulesOfCommRing.obj (R := P.presheaf) Ω.val (op (U i))
      let v := ModuleCat.exteriorPower.mk (M := V) (n := n) (fun j : Fin n => d.d (y j))
      let unit := (PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower n).obj Ω.val)
      let wedge := (SheafOfModules.exteriorPowerIso n Ω).inv.val.app (op (U i))
        (unit.app (op (U i)) v)
      let generator := Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
        (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
        SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx i))
        (U i) (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])
      e₀.hom.val.app (op (U i)) wedge = (-1 : ℤ) ^ (i : ℕ) • generator := by
    intro i y V v unit wedge generator
    have hUeq : U i = Proj.basicOpen A (SymmetricAlgebra.ι R M (b' i)) := by
      simp only [U, x, hb' i]
    have hinv := b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf_inv_app_chartGenerator
      i (V := U i) hUeq.le
    have hgen_eq :
        Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) (U i) le_rfl =
        Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (SymmetricAlgebra.ι R M (b' i))
          (ι_mem_homogeneousSubmodule R M (b' i)) (U i) hUeq.le := by
      apply Proj.twistingSheaf.ext
      intro pt
      simp [Proj.twistingSheaf.chartGenerator_apply, x, hb' i]
    have hperm :
        (Scheme.relativeDifferentials R P).exteriorPowerMk (R := P.sheaf) (op (U i))
          (fun m ↦ (P.universalDerivation R).d (P.presheaf.map (homOfLE hUeq.le).op
            (Proj.awayToSection A (SymmetricAlgebra.ι R M (b' i))
              (TauCeti.SymmetricAlgebra.awayLinearMap R (b' i) (b' (Equiv.swap 0 i m.succ)))))) =
        (Equiv.Perm.sign (projSwapSuccPerm i) : ℤ) •
          (Scheme.relativeDifferentials R P).exteriorPowerMk (R := P.sheaf) (op (U i))
            (fun j : Fin n ↦ (P.universalDerivation R).d (y j)) := by
      have hfun : (fun m : Fin n ↦ (P.universalDerivation R).d (P.presheaf.map (homOfLE hUeq.le).op
            (Proj.awayToSection A (SymmetricAlgebra.ι R M (b' i))
              (TauCeti.SymmetricAlgebra.awayLinearMap R (b' i) (b' (Equiv.swap 0 i m.succ)))))) =
          (fun j : Fin n ↦ (P.universalDerivation R).d (y j)) ∘ projSwapSuccPerm i := by
        funext m
        simp only [Function.comp_apply, y, succAbove_projSwapSuccPerm,
          TauCeti.SymmetricAlgebra.awayLinearMap_apply]
        congr 1
        apply Proj.ext
        funext pt
        apply HomogeneousLocalization.val_injective
        erw [Proj.val_awayToSection_mk_apply, Proj.val_awayToSection_mk_apply]
        simp [x, hb']
      rw [hfun]
      have h1 : (Scheme.relativeDifferentials R P).exteriorPowerAlternatingMap
            (R := P.sheaf) n (op (U i))
            ((fun j : Fin n ↦ (P.universalDerivation R).d (y j)) ∘ projSwapSuccPerm i) =
          (Equiv.Perm.sign (projSwapSuccPerm i) : ℤ) •
            (Scheme.relativeDifferentials R P).exteriorPowerAlternatingMap
              (R := P.sheaf) n (op (U i))
              (fun j : Fin n ↦ (P.universalDerivation R).d (y j)) := by
        simpa only [Units.smul_def] using
          ((Scheme.relativeDifferentials R P).exteriorPowerAlternatingMap
            (R := P.sheaf) n (op (U i))).map_perm
            (fun j : Fin n ↦ (P.universalDerivation R).d (y j)) (projSwapSuccPerm i)
      exact (SheafOfModules.exteriorPowerAlternatingMap_apply
        (R := P.sheaf) (Scheme.relativeDifferentials R P) n (op (U i)) _).symm.trans
        (h1.trans (congrArg ((Equiv.Perm.sign (projSwapSuccPerm i) : ℤ) • ·)
          (SheafOfModules.exteriorPowerAlternatingMap_apply
            (R := P.sheaf) (Scheme.relativeDifferentials R P) n (op (U i)) _)))
    have heW_wedge : eW.hom.val.app (op (U i)) wedge =
        (Scheme.relativeDifferentials R P).exteriorPowerMk (R := P.sheaf) (op (U i))
          (fun j : Fin n ↦ (P.universalDerivation R).d (y j)) := by
      have hwedge : wedge =
          (show SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf P.sheaf) from Ω).exteriorPowerMk
            (R := P.sheaf) (op (U i)) (fun j => d.d (y j)) :=
        (SheafOfModules.exteriorPowerMk_def (R := P.sheaf) Ω (op (U i)) _).symm
      rw [hwedge]
      exact (SheafOfModules.exteriorPower_map_val_app_mk (R := P.sheaf) n eΩ.hom
        (op (U i)) (fun j => d.d (y j))).trans
        (congrArg _ (funext fun j => heΩ (op (U i)) (y j)))
    have hinv_T : b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.inv.val.app (op (U i))
        generator = (-1 : ℤ) ^ (i : ℕ) • (eW.hom.val.app (op (U i)) wedge) := by
      dsimp only [generator]
      rw [hgen i, hgen_eq, heW_wedge]
      change (b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf).inv.app (U i) _ = _
      rw [hinv, hperm, smul_smul, sign_projSwapSuccPerm i]
    have happ := congrArg
      (b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.hom.val.app (op (U i))) hinv_T
    have hhom_inv :
        b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.hom.val.app (op (U i))
          (b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.inv.val.app (op (U i)) generator) =
        generator := by
      change (b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.inv ≫
        b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.hom).val.app (op (U i)) generator = _
      rw [b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.inv_hom_id]
      rfl
    rw [hhom_inv, map_zsmul] at happ
    change b'.exteriorPowerRelativeDifferentialsIsoTwistingSheaf.hom.val.app (op (U i))
        (eW.hom.val.app (op (U i)) wedge) = ((-1 : ℤ) ^ (i : ℕ)) • generator
    rcases Nat.even_or_odd (i : ℕ) with hi | hi
    · rw [hi.neg_one_pow, one_zsmul] at happ ⊢
      exact happ.symm
    · rw [hi.neg_one_pow, neg_one_zsmul] at happ ⊢
      exact neg_eq_iff_eq_neg.mp happ.symm
  refine ⟨e₀, he₀, ?_⟩
  intro e' he'
  apply Iso.ext
  have hφ : e₀.inv ≫ e'.hom = 𝟙 T := by
    apply (SheafOfModules.fullyFaithfulForget _).map_injective
    apply PresheafOfModules.hom_ext
    intro V_op
    ext s
    apply Proj.twistingSheaf.ext
    intro pt
    have hmem : pt.1 ∈ (⨆ i, U i : P.Opens) := by rw [hCover]; trivial
    rw [Opens.mem_iSup] at hmem
    obtain ⟨i, hi⟩ := hmem
    let W_i := V_op.unop ⊓ U i
    have hptW : pt.1 ∈ W_i := ⟨pt.2, hi⟩
    have hval_res : ∀ t : Γ(T, V_op.unop),
        t.val pt = (T.val.map (homOfLE inf_le_left : W_i ⟶ V_op.unop).op t).val ⟨pt.1, hptW⟩ :=
      fun _ => rfl
    change ((e₀.inv ≫ e'.hom).val.app V_op s).val pt = s.val pt
    rw [hval_res ((e₀.inv ≫ e'.hom).val.app V_op s), hval_res s]
    refine congrArg (fun t : Γ(T, W_i) => t.val ⟨pt.1, hptW⟩) ?_
    have hnat : T.val.map (homOfLE inf_le_left : W_i ⟶ V_op.unop).op
          ((e₀.inv ≫ e'.hom).val.app V_op s) =
        (e₀.inv ≫ e'.hom).val.app (op W_i)
          (T.val.map (homOfLE inf_le_left : W_i ⟶ V_op.unop).op s) :=
      (ConcreteCategory.congr_hom
        ((e₀.inv ≫ e'.hom).val.naturality (homOfLE inf_le_left : W_i ⟶ V_op.unop).op) s).symm
    rw [hnat]
    obtain ⟨a, ha⟩ := (Proj.twistingSheaf.chartSectionsLinearEquiv (-((n : ℤ) + 1)) (x i) (hx i)
      W_i inf_le_right).surjective (T.val.map (homOfLE inf_le_left : W_i ⟶ V_op.unop).op s)
    rw [← ha, Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
    refine (map_smul ((e₀.inv ≫ e'.hom).val.app (op W_i)).hom a
      (Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) W_i inf_le_right)).trans ?_
    congr 1
    have hres : Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) W_i inf_le_right =
        T.val.map (homOfLE inf_le_right : W_i ⟶ U i).op
          (Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) (U i) le_rfl) := by
      apply Proj.twistingSheaf.ext
      intro q
      change (Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) W_i inf_le_right).val q =
        (Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) (U i) le_rfl).val
          ⟨q.1, q.2.2⟩
      erw [Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.chartGenerator_apply]
    rw [hres]
    have hnat2 : (e₀.inv ≫ e'.hom).val.app (op W_i)
          (T.val.map (homOfLE inf_le_right : W_i ⟶ U i).op
            (Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) (U i) le_rfl)) =
        T.val.map (homOfLE inf_le_right : W_i ⟶ U i).op
          ((e₀.inv ≫ e'.hom).val.app (op (U i))
            (Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (x i) (hx i) (U i) le_rfl)) :=
      ConcreteCategory.congr_hom
        ((e₀.inv ≫ e'.hom).val.naturality (homOfLE inf_le_right : W_i ⟶ U i).op) _
    refine hnat2.trans ?_
    congr 1
    rw [← hgen i]
    have h1 := he₀ i
    have h2 := he' i
    dsimp only at h1 h2
    have h3 : (e₀.inv ≫ e'.hom).val.app (op (U i)) (((-1 : ℤ) ^ (i : ℕ)) •
        Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
          (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
          SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx i))
          (U i) (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])) =
        ((-1 : ℤ) ^ (i : ℕ)) •
        Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
          (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
          SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx i))
          (U i) (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)]) := by
      conv_lhs => rw [← h1]
      change e'.hom.val.app (op (U i)) ((e₀.hom ≫ e₀.inv).val.app (op (U i)) _) = _
      rw [e₀.hom_inv_id]
      exact h2
    rcases Nat.even_or_odd (i : ℕ) with hi | hi
    · rw [hi.neg_one_pow, one_zsmul] at h3
      exact h3
    · rw [hi.neg_one_pow, neg_one_zsmul] at h3
      exact neg_inj.mp ((((e₀.inv ≫ e'.hom).val.app (op (U i))).hom.map_neg _).symm.trans h3)
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ e'.hom) e₀.hom_inv_id.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (e₀.hom ≫ ·) hφ).trans (Category.comp_id _))))

end HodgeAtoms
