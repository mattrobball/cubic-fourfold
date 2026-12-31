module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_stretch
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Ramified bulk substitution commutes with adding a fixed Laurent translation. -/
@[blueprint "HodgeAtoms.ramified_loop_point"]
theorem ramified_loop_point
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (s : ℕ) (hs : 0 < s)
    (V W : K → 𝒮(p,e,LaurentSeries ℂ)) (f out g : 𝒮(p,e,LaurentSeries ℂ))
    (h : NovikovSuperSubstitution p e V f out)
    (hW : ∀ i d m k, (((W i).coeff d).coeff m).coeff k =
      if (s : ℤ) ∣ k then (((V i).coeff d).coeff m).coeff (k / s) else 0)
    (hg : ∀ d m k, ((g.coeff d).coeff m).coeff k =
      if (s : ℤ) ∣ k then ((out.coeff d).coeff m).coeff (k / s) else 0)
    (hw : ∀ i, ((W i).coeff 0).coeff 0 = 0)
    (σ : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) →+*
      𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hσ : ∀ a, IsLoopBulkSubstitution p e W a (σ a))
    (c : LaurentSeries (LaurentPolynomial ℂ)) :
    let C : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id _ _) c)
    ∃ F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)),
      (∀ d m k z, (((F.coeff d).coeff m).coeff k).coeff z =
        if z = 0 then (if (s : ℤ) ∣ k then ((f.coeff d).coeff m).coeff (k / s) else 0) else 0) ∧
      (∀ d m k z, (((G.coeff d).coeff m).coeff k).coeff z =
        if z = 0 then ((g.coeff d).coeff m).coeff k else 0) ∧
      σ (F + C) = G + C := by
  intro C
  obtain ⟨V', f', g', hV', hf', hg', h'⟩ :=
    exists_novikovSuperSubstitution_stretch p e s hs V f out h
  have heq : V' = W := funext fun i => NovikovSeries.ext fun d =>
    SuperMvPowerSeries.ext (funext fun m => HahnSeries.ext
      (funext fun k => (hV' i d m k).trans (hW i d m k).symm))
  have heq' : g' = g := NovikovSeries.ext fun d => SuperMvPowerSeries.ext
    (funext fun m => HahnSeries.ext (funext fun k => (hg' d m k).trans (hg d m k).symm))
  rw [heq, heq'] at h'
  obtain ⟨F, G, hF, hG, hFG⟩ :=
    exists_isLoopBulkSubstitution_of_novikovSuperSubstitution p e W f' g h'
  refine ⟨F, G, fun d m k z => by rw [hF, hf'], hG, ?_⟩
  rw [map_add, IsLoopBulkSubstitution_unique_output p e W F _ G (hσ F) hFG]
  congr 1
  refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
    HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z =>
      loopBulkSubstitution_const_slice_eq p e hp hfin W hw C _ (hσ C) z ?_ d m k))
  intro a b l hab
  dsimp only [C]
  by_cases ha : a = 0
  · rw [ha, NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C_of_ne_zero
      (hab.resolve_left (not_not.mpr ha)), HahnSeries.coeff_zero]
    rfl
  · rw [NovikovSeries.coeff_single_of_ne ha, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
    rfl

end HodgeAtoms
