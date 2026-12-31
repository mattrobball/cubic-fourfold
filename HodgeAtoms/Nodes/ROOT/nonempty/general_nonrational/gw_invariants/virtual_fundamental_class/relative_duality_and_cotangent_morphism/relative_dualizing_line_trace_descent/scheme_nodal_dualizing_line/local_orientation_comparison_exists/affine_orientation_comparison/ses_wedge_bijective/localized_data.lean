module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Determinant.ConstantRank
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.RingTheory.Localization.BaseChange
public section
open Module TensorProduct exteriorPower
namespace HodgeAtoms
/-- Localizing a split short exact sequence of finite projective modules at a maximal ideal gives
finite bases for the two end terms and preserves the split exact sequence. -/
@[blueprint "ses_wedge_bijective_localized_data"]
theorem sesWedgeLocalizedData
    {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    [Module.Finite R U] [Module.Projective R U]
    [Module.Finite R W] [Module.Projective R W]
    {a b : ℕ} (ha : ∀ p, Module.rankAtStalk (R := R) U p = a)
    (hb : ∀ p, Module.rankAtStalk (R := R) W p = b)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (s : W →ₗ[R] V)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hs : g.comp s = LinearMap.id)
    (P : Ideal R) [P.IsMaximal] :
    ∃ bU : Module.Basis (Fin a) (Localization.AtPrime P) (LocalizedModule P.primeCompl U),
    ∃ bW : Module.Basis (Fin b) (Localization.AtPrime P) (LocalizedModule P.primeCompl W),
      Function.Injective (LocalizedModule.map P.primeCompl f) ∧
      Function.Exact (LocalizedModule.map P.primeCompl f) (LocalizedModule.map P.primeCompl g) ∧
      (LocalizedModule.map P.primeCompl g).comp (LocalizedModule.map P.primeCompl s) =
        LinearMap.id := by
  let A := Localization.AtPrime P
  let eU : A ⊗[R] U ≃ₗ[A] LocalizedModule P.primeCompl U :=
    (IsLocalizedModule.isBaseChange P.primeCompl A (LocalizedModule.mkLinearMap P.primeCompl U)).equiv
  let eW : A ⊗[R] W ≃ₗ[A] LocalizedModule P.primeCompl W :=
    (IsLocalizedModule.isBaseChange P.primeCompl A (LocalizedModule.mkLinearMap P.primeCompl W)).equiv
  have : Module.Free A (A ⊗[R] U) := Module.free_of_flat_of_isLocalRing
  have : Module.Free A (A ⊗[R] W) := Module.free_of_flat_of_isLocalRing
  have hfinU : Module.finrank A (A ⊗[R] U) = a :=
    TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq (funext ha)
  have hfinW : Module.finrank A (A ⊗[R] W) = b :=
    TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq (funext hb)
  let bU0 : Module.Basis (Fin a) A (A ⊗[R] U) :=
    (Module.Free.chooseBasis A (A ⊗[R] U)).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hfinU]))
  let bW0 : Module.Basis (Fin b) A (A ⊗[R] W) :=
    (Module.Free.chooseBasis A (A ⊗[R] W)).reindex
      (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hfinW]))
  -- Build a retraction r : V →ₗ[R] U from the splitting s
  have hgs : ∀ w : W, g (s w) = w := fun w => by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hs w
  have hsplit : ∀ v : V, ∃ u : U, f u = v - s (g v) := fun v =>
    (hfg (v - s (g v))).mp (by simp [hgs])
  let r : V →ₗ[R] U :=
    { toFun := fun v => (hsplit v).choose
      map_add' := fun v₁ v₂ => hf (by
        rw [(hsplit (v₁ + v₂)).choose_spec, map_add f, (hsplit v₁).choose_spec,
          (hsplit v₂).choose_spec, map_add g, map_add s]
        abel)
      map_smul' := fun c v => hf (by
        rw [RingHom.id_apply, (hsplit (c • v)).choose_spec, map_smul f, (hsplit v).choose_spec,
          map_smul g, map_smul s, smul_sub]) }
  have hrf : ∀ u : U, r (f u) = u := fun u => hf (by
    change f (hsplit (f u)).choose = f u
    rw [(hsplit (f u)).choose_spec]
    have hgfu : g (f u) = 0 := (hfg (f u)).mpr ⟨u, rfl⟩
    simp [hgfu])
  have hfr : ∀ v : V, f (r v) + s (g v) = v := fun v => by
    change f (hsplit v).choose + s (g v) = v
    rw [(hsplit v).choose_spec, sub_add_cancel]
  have hgf : ∀ u : U, g (f u) = 0 := fun u => (hfg (f u)).mpr ⟨u, rfl⟩
  refine ⟨bU0.map eU, bW0.map eW, ?_, ?_, ?_⟩
  · intro x₁ x₂ h
    have h1 := congrArg (LocalizedModule.map P.primeCompl r) h
    have hrf_loc : ∀ x : LocalizedModule P.primeCompl U,
        LocalizedModule.map P.primeCompl r (LocalizedModule.map P.primeCompl f x) = x := by
      intro x
      induction x using LocalizedModule.induction_on with
      | h u t => simp [LocalizedModule.map_mk, hrf u]
    rwa [hrf_loc, hrf_loc] at h1
  · intro x
    constructor
    · intro hx
      refine ⟨LocalizedModule.map P.primeCompl r x, ?_⟩
      have hdecomp : LocalizedModule.map P.primeCompl f (LocalizedModule.map P.primeCompl r x) +
          LocalizedModule.map P.primeCompl s (LocalizedModule.map P.primeCompl g x) = x := by
        induction x using LocalizedModule.induction_on with
        | h v t =>
          simp only [LocalizedModule.map_mk, LocalizedModule.mk_add_mk]
          rw [← smul_add, hfr v, LocalizedModule.mk_cancel_common_left]
      rw [hx, map_zero, add_zero] at hdecomp
      exact hdecomp
    · rintro ⟨y, rfl⟩
      induction y using LocalizedModule.induction_on with
      | h u t => simp [LocalizedModule.map_mk, hgf u]
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using LocalizedModule.induction_on with
    | h w t => simp [LocalizedModule.map_mk, hgs w]
end HodgeAtoms
