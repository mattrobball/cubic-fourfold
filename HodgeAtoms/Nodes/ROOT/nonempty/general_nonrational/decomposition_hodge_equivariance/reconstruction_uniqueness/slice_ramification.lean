module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Pull coefficients back along a curve map and multiply Laurent exponents by the stride. -/
theorem novikovSuper_ramify_curve
    {R K D W : Type} [CommRing R] [LinearOrder K] [AddCommMonoid D] [AddCommMonoid W]
    (p : K → ZMod 2) (e : D →+ ℝ) (eW : W →+ ℝ)
    (hfin : ∀ c : ℝ, {d : D | e d < c}.Finite)
    (curve : D → W) (stride : ℕ) (hs : 0 < stride)
    (x : 𝒮(p,eW,LaurentSeries R)) :
    ∃ y : 𝒮(p,e,LaurentSeries R), ∀ d m k, ((y.coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then ((x.coeff (curve d)).coeff m).coeff (k / stride) else 0 := by
  have hs' : (0 : ℤ) < stride := by exact_mod_cast hs
  let u : ℤ ↪o ℤ := OrderEmbedding.ofStrictMono (fun k => (stride : ℤ) * k)
    (fun _ _ h => mul_lt_mul_of_pos_left h hs')
  let b (d : D) : SuperMvPowerSeries p (AlgHom.id (LaurentSeries R) (LaurentSeries R)) :=
    ⟨fun m => HahnSeries.embDomain u ((x.coeff (curve d)).coeff m), fun hn => by
      rw [(x.coeff (curve d)).coeff_eq_zero_of_not_oddSquarefree hn, HahnSeries.embDomain_zero]⟩
  refine ⟨⟨b, fun c => (hfin c).subset fun _ h => h.2⟩, ?_⟩
  intro d m k
  let a := (x.coeff (curve d)).coeff m
  change (HahnSeries.embDomain u a).coeff k = _
  split_ifs with hk
  · have hu : u (k / stride) = k := Int.mul_ediv_cancel_of_dvd hk
    exact (congrArg (HahnSeries.embDomain u a).coeff hu.symm).trans
      (HahnSeries.embDomain_coeff (f := u) (x := a) (a := k / stride))
  · apply HahnSeries.embDomain_notin_image_support
    rintro ⟨j, -, hj⟩
    exact hk ⟨j, hj.symm⟩

end HodgeAtoms
