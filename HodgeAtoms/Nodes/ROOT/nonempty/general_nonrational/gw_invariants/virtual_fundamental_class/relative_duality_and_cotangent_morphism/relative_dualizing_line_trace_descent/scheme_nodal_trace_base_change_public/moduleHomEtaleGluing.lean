module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.ZariskiTransitionExists
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.ZariskiEssSurj
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.Zariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.etaleCoverHelpers

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr)
open Pseudofunctor.LocallyDiscreteOpToCat (pullHom pullHom_pullHom)
open Stacks.AlgebraicGeometry (modulePullbackPseudofunctor)

namespace HodgeAtoms

universe u

/-- Two maps of pullbacks with the same restriction have the same pullback. -/
theorem pullback_map_eq_of_pullHom_eq {S X Y : Scheme.{u}} {M N : S.Modules} (q : X ⟶ S) (d : Y ⟶ X)
    (y : Y ⟶ S) (h : d ≫ q = y) (σ σ' : (pullback q).obj M ⟶ (pullback q).obj N)
    (e : pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q) (f₂ := q) σ d y y h h =
      pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q) (f₂ := q) σ' d y y h h) :
    (pullback d).map σ = (pullback d).map σ' := by
  rw [Stacks.Descent.pullHom_eq', Stacks.Descent.pullHom_eq'] at e
  exact (cancel_mono _).1 ((cancel_epi _).1 e)

/-- Restricting a map of pullbacks twice is restricting it once along the composite. -/
theorem pullHom_restrict_restrict {S X Y Z : Scheme.{u}} {M N : S.Modules} (q : X ⟶ S) (d : Y ⟶ X)
    (y : Y ⟶ S) (h : d ≫ q = y) (e : Z ⟶ Y) (z : Z ⟶ S) (h' : e ≫ y = z) (k : Z ⟶ X) (hk : e ≫ d = k)
    (hz : k ≫ q = z) (σ : (pullback q).obj M ⟶ (pullback q).obj N) :
    pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := y) (f₂ := y)
        (pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q) (f₂ := q) σ d y y h h)
        e z z h' h' =
      pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q) (f₂ := q) σ k z z hz hz := by
  subst hk
  exact pullHom_pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q) (f₂ := q)
    σ d y y e z z h h h' h'

/-- Maps between the pullbacks of two quasi-coherent modules, given on a class of flat maps from
affine schemes and compatible with restriction, come from one map on the base. -/
theorem exists_hom_of_etale_charts {S : Scheme.{u}} (M N : S.Modules) (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) (P : ∀ {R : CommRingCat.{u}}, (Spec R ⟶ S) → Prop)
    (hP : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S), P q → P (r ≫ q))
    {I : Type u} {R : I → CommRingCat.{u}} (q : ∀ i, Spec (R i) ⟶ S) (het : ∀ i, Etale (q i))
    (hs : ∀ y : S, ∃ (i : I) (v : Spec (R i)), q i v = y) (hq : ∀ i, P (q i))
    (σ : ∀ {R : CommRingCat.{u}} (q : Spec R ⟶ S) [Flat q], P q →
      ((pullback q).obj M ⟶ (pullback q).obj N))
    (hσ : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S) [Flat r] [Flat q]
      (h : P q), (pullback r).map (σ q h) ≫ (pullbackComp r q).hom.app N =
        (pullbackComp r q).hom.app M ≫ σ (r ≫ q) (hP r q h)) :
    ∃ m : M ⟶ N, ∀ i, letI : Flat (q i) := (Etale.iff_flat_and_formallyUnramified.mp (het i)).1
      (pullback (q i)).map m = σ (q i) (hq i) := by
  have hfl : ∀ i, Flat (q i) := fun i => (Etale.iff_flat_and_formallyUnramified.mp (het i)).1
  have key : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S) [Flat r] [Flat q]
      (h : P q) (y : Spec R' ⟶ S) [Flat y] (hy : r ≫ q = y) (hPy : P y),
      pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q) (f₂ := q)
        (σ q h) r y y hy hy = σ y hPy := by
    intro R R' r q _ _ h y _ hy hPy
    subst hy
    rw [Stacks.Descent.pullHom_eq]
    refine (cancel_epi ((pullbackComp r q).hom.app M)).1 ?_
    rw [← hσ r q h]
    exact Iso.hom_inv_id_app_assoc (pullbackComp r q) M _
  obtain ⟨m, hm⟩ := Stacks.AlgebraicGeometry.QuasicoherentDescentData.exists_map_eq_of_pullHom_compatible
    (⟨ULift.{u + 1} I, fun i => Spec (R i.down), fun i => q i.down⟩ : PreZeroHypercover S)
    (etaleCover_mem_fpqcPrecoverage q het hs) M N hM hN (fun i => σ (q i.down) (hq i.down)) (by
      rintro Y y ⟨i₁⟩ ⟨i₂⟩ d₁ d₂ hd₁ hd₂
      dsimp only at d₁ d₂ hd₁ hd₂ ⊢
      let W := Limits.pullback (q i₁) (q i₂)
      let p₁ : W ⟶ Spec (R i₁) := Limits.pullback.fst (q i₁) (q i₂)
      let p₂ : W ⟶ Spec (R i₂) := Limits.pullback.snd (q i₁) (q i₂)
      let w : W ⟶ S := p₁ ≫ q i₁
      have hw : p₂ ≫ q i₂ = w := Limits.pullback.condition.symm
      let e : Y ⟶ W := Limits.pullback.lift d₁ d₂ (hd₁.trans hd₂.symm)
      have he₁ : e ≫ p₁ = d₁ := Limits.pullback.lift_fst _ _ _
      have he₂ : e ≫ p₂ = d₂ := Limits.pullback.lift_snd _ _ _
      have hf₁ : Flat p₁ := inferInstance
      have hf₂ : Flat p₂ := inferInstance
      have hW : pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q i₁) (f₂ := q i₁)
            (σ (q i₁) (hq i₁)) p₁ w w rfl rfl =
          pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N) (f₁ := q i₂) (f₂ := q i₂)
            (σ (q i₂) (hq i₂)) p₂ w w hw hw := by
        have hA : ∀ {T : CommRingCat.{u}} (a : Spec T ⟶ W) [IsOpenImmersion a],
            (pullback a).map (pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N)
                (f₁ := q i₁) (f₂ := q i₁) (σ (q i₁) (hq i₁)) p₁ w w rfl rfl) =
              (pullback a).map (pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N)
                (f₁ := q i₂) (f₂ := q i₂) (σ (q i₂) (hq i₂)) p₂ w w hw hw) := by
          intro T a _
          refine pullback_map_eq_of_pullHom_eq w a (a ≫ w) rfl _ _ ?_
          have hPa : P (a ≫ w) := by
            have h := hP (a ≫ p₁) (q i₁) (hq i₁)
            rwa [Category.assoc] at h
          have e₁ : (a ≫ p₁) ≫ q i₁ = a ≫ w := Category.assoc _ _ _
          have e₂ : (a ≫ p₂) ≫ q i₂ = a ≫ w := by rw [Category.assoc, hw]
          exact (pullHom_restrict_restrict (q i₁) p₁ w rfl a (a ≫ w) rfl (a ≫ p₁) rfl e₁ _).trans
            ((key (a ≫ p₁) (q i₁) (hq i₁) (a ≫ w) e₁ hPa).trans
              ((key (a ≫ p₂) (q i₂) (hq i₂) (a ≫ w) e₂ hPa).symm.trans
                (pullHom_restrict_restrict (q i₂) p₂ w hw a (a ≫ w) rfl (a ≫ p₂) rfl e₂ _).symm))
        exact Stacks.Descent.hom_ext_of_pullback_map_eq W.affineCover.f
          W.affineCover.iSup_opensRange fun j =>
            have h : IsOpenImmersion (W.affineCover.f j) := inferInstance
            @hA _ (W.affineCover.f j) h
      have hy : e ≫ w = y := by rw [← hd₁, ← he₁, Category.assoc]
      exact (pullHom_restrict_restrict (q i₁) p₁ w rfl e y hy d₁ he₁ hd₁ _).symm.trans
        ((congrArg (fun z => pullHom (F := modulePullbackPseudofunctor) (M₁ := M) (M₂ := N)
          (f₁ := w) (f₂ := w) z e y y hy hy) hW).trans
          (pullHom_restrict_restrict (q i₂) p₂ w hw e y hy d₂ he₂ hd₂ _)))
  exact ⟨m, fun i => hm (ULift.up i)⟩

end HodgeAtoms
