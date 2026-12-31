module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Localization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Algebra.Module.LocalizedModule.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry

/-- Step 2: the principal-neighborhood finite free rank data, together with a finite locally
free structure, transfers to the rank of that structure at every point. Finite presentation is
not needed here. -/
@[blueprint "quasicoherent_affine_rank_transfer"]
theorem quasicoherent_affine_rank_transfer
    (Y : Scheme)
    [∀ V : Y.Opens, HasWeakSheafify ((Opens.grothendieckTopology Y).over V) AddCommGrpCat]
    [∀ V : Y.Opens, ((Opens.grothendieckTopology Y).over V).WEqualsLocallyBijective AddCommGrpCat]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type*} (U : ι → Y.affineOpens)
    (hcover : (⨆ i, (U i : Y.Opens)) = ⊤) (d : ℕ)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y) (hE : E.obj = M)
    (hlocal : ∀ i (p : PrimeSpectrum Γ(Y, (U i : Y.Opens))),
      ∃ r : Γ(Y, (U i : Y.Opens)), r ∉ p.asIdeal ∧
        Module.Finite (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.Free (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.finrank (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) = d) :
    ∀ x : Y, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x = d := by
  intro x
  -- Choose a member of the affine cover containing `x`.
  -- Choose a member of the affine cover containing `x`.
  have hxmem : x ∈ (⨆ i, (U i : Y.Opens)) := by
    rw [hcover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hxmem
  have hUaff : IsAffineOpen (U i : Y.Opens) := (U i).property
  -- The prime of `Γ(Y, U i)` corresponding to `x`, and the affine chart over it.
  have hpx : ∃ p : PrimeSpectrum Γ(Y, (U i : Y.Opens)),
      hUaff.fromSpec p = x := ⟨_, hUaff.fromSpec_primeIdealOf ⟨x, hi⟩⟩
  obtain ⟨p, hpx⟩ := hpx
  -- The rank transfers along the affine chart.
  have h1 : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x
      = ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback hUaff.fromSpec).obj E).rank p :=
    (congrArg (fun y : Y => TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E y) hpx).symm.trans
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply hUaff.fromSpec E p).symm
  -- The rank on the affine chart is the rank at stalks of the affine section module.
  have h2 : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback hUaff.fromSpec).obj E).rank p
      = Module.rankAtStalk Γ(M, (U i : Y.Opens)) p :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback hUaff.fromSpec).obj E) p).trans
      (by
        -- The global sections of the pullback identify with `Γ(M, U i)` over `Γ(Y, U i)`.
        have he : Module.rankAtStalk (moduleSpecΓFunctor.obj
            (((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback hUaff.fromSpec).obj E).obj)) p
            = Module.rankAtStalk Γ(M, (U i : Y.Opens)) p := by
          rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj, hE]
          let e₁ := moduleSpecΓFunctor.mapIso
            ((Scheme.Modules.restrictFunctorIsoPullback hUaff.fromSpec).app M).symm
          have hbj : Function.Bijective e₁.hom.hom :=
            ConcreteCategory.bijective_of_isIso e₁.hom
          rw [Module.rankAtStalk_eq_of_equiv
            (LinearEquiv.trans (LinearEquiv.ofBijective e₁.hom.hom hbj)
              (Scheme.Modules.fromSpecSectionsEquiv M hUaff).symm)]
        exact he)
  -- The hypothesis computes that rank at stalks.
  have h3 : Module.rankAtStalk Γ(M, (U i : Y.Opens)) p = d := by
    obtain ⟨a, ha, -, hfree, hd⟩ := hlocal i p
    -- `a` is invertible at `p`, so the away-localization sits under the stalk at `p`.
    have hp' : Submonoid.powers a ≤ p.asIdeal.primeCompl := by
      simpa [Submonoid.powers_le, Ideal.primeCompl] using ha
    have := hfree
    let Rₚ := Localization.AtPrime p.asIdeal
    let Mₚ := LocalizedModule p.asIdeal.primeCompl Γ(M, (U i : Y.Opens))
    -- the algebra and module structures for the composed localization
    let : Algebra (Localization (Submonoid.powers a)) Rₚ :=
      IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers a)
        p.asIdeal.primeCompl hp'
    have hst0 : IsScalarTower Γ(Y, (U i : Y.Opens)) (Localization (Submonoid.powers a)) Rₚ :=
      IsLocalization.localization_isScalarTower_of_submonoid_le ..
    let : Module (Localization (Submonoid.powers a)) Mₚ := Module.compHom Mₚ (algebraMap _ Rₚ)
    have hst1 : IsScalarTower Γ(Y, (U i : Y.Opens)) (Localization (Submonoid.powers a)) Mₚ :=
      ⟨fun r r' m ↦ show algebraMap _ Rₚ (r • r') • m = _ by
        simp [Rₚ, Mₚ, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_smul]; rfl⟩
    have hst2 : IsScalarTower (Localization (Submonoid.powers a)) Rₚ Mₚ :=
      ⟨fun r r' m ↦ show _ = algebraMap _ Rₚ r • r' • m by
        rw [← mul_smul, ← Algebra.smul_def]⟩
    let l := (IsLocalizedModule.liftOfLE (Submonoid.powers a) p.asIdeal.primeCompl hp'
      (LocalizedModule.mkLinearMap (Submonoid.powers a) Γ(M, (U i : Y.Opens)))
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Γ(M, (U i : Y.Opens)))).extendScalarsOfIsLocalization
      (Submonoid.powers a) (Localization (Submonoid.powers a))
    have hloc : IsLocalization (Algebra.algebraMapSubmonoid (Localization (Submonoid.powers a))
        p.asIdeal.primeCompl) Rₚ :=
      IsLocalization.isLocalization_of_submonoid_le (Localization (Submonoid.powers a)) Rₚ
        (Submonoid.powers a) p.asIdeal.primeCompl hp'
    have hli : IsLocalizedModule p.asIdeal.primeCompl
        (l.restrictScalars Γ(Y, (U i : Y.Opens))) :=
      inferInstanceAs (IsLocalizedModule p.asIdeal.primeCompl
        ((IsLocalizedModule.liftOfLE (Submonoid.powers a) p.asIdeal.primeCompl hp'
          (LocalizedModule.mkLinearMap (Submonoid.powers a) Γ(M, (U i : Y.Opens)))
          (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Γ(M, (U i : Y.Opens))))))
    have hll : IsLocalizedModule
        (Algebra.algebraMapSubmonoid (Localization (Submonoid.powers a)) p.asIdeal.primeCompl) l :=
      IsLocalizedModule.of_restrictScalars p.asIdeal.primeCompl l
    have key := Module.finrank_of_isLocalizedModule_of_free Rₚ
      (Algebra.algebraMapSubmonoid (Localization (Submonoid.powers a)) p.asIdeal.primeCompl) l
    exact show Module.finrank Rₚ Mₚ = d from key.trans hd
  rw [h1, h2]
  exact h3
