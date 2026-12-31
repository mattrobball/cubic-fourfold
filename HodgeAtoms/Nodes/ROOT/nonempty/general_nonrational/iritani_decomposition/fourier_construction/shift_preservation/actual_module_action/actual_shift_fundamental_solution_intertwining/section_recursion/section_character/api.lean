module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- An equivariant change of the vector coordinates may increase the target
stage. The source projection of the comparison is then the stage inclusion. -/
theorem torusBorelPullback_val_of_larger {ι κ Y Z : Type} [Finite ι] [Finite κ]
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    {n m : ℕ} (h : n ≤ m) (e : C(TorusVectors ι n, TorusVectors κ m))
    (he : ∀ t v, e (t • v) = φ t • e v)
    (z : torusBorelCohomology κ Z) :
    (torusBorelPullback φ hφ f hf z).val n =
      ordinaryCohomologyPullback ℂ (torusBorelDescend φ e he f hf).hom (z.val m) := by
  let p : C(TorusVectors ι n, TorusVectors ι m) :=
    ⟨fun v i => padNonzero h (v i), continuous_pi fun i =>
      ((Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right h 1))).continuous.comp
          (continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _⟩
  have hp (t : ι → ℂˣ) (v : TorusVectors ι n) : p (t • v) = t • p v := by
    funext i
    apply Subtype.ext
    exact map_smul (Function.ExtendByZero.continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right h 1))) (t i : ℂ) (v i).val
  let s : torusBorelApproximation ι Y n ⟶ torusBorelRoof φ Y m :=
    letI := torusRoofAction (Y := Y) φ m
    TopCat.ofHom
      { toFun := Quotient.lift
          (fun x : TorusVectors ι n × Y =>
            TauCeti.BalancedProduct.mk (ι → ℂˣ) (p x.1) (e x.1, x.2)) (by
            rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
            obtain rfl : t • b = a := congrArg Prod.fst ht
            obtain rfl : t • y' = y := congrArg Prod.snd ht
            change TauCeti.BalancedProduct.mk (ι → ℂˣ) (p (t • b)) (e (t • b), t • y') =
              TauCeti.BalancedProduct.mk (ι → ℂˣ) (p b) (e b, y')
            rw [hp, he, TauCeti.BalancedProduct.mk_smul_left]
            congr 1
            change (φ t⁻¹ • φ t • e b, t⁻¹ • t • y') = _
            rw [map_inv, inv_smul_smul, inv_smul_smul])
        continuous_toFun := Continuous.quotient_lift
          (continuous_quotient_mk'.comp
            ((p.continuous.comp continuous_fst).prodMk ((e.continuous.comp continuous_fst).prodMk continuous_snd))) _ }
  have hsrc : s ≫ torusBorelRoofSource φ Y m = torusBorelInclusion ι Y h := by
    let := torusRoofAction (Y := Y) φ m
    ext x
    refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (fun v y => ?_) x
    rw [torusBorelInclusion_mk]
    change TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι m)
        (Prod.snd : TorusVectors κ m × Y → Y) (fun _ _ => rfl)
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) (p v) (e v, y)) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) (p v) y
    exact TauCeti.BalancedProduct.mapRight_mk _ _ _ _
  have htgt : s ≫ torusBorelRoofTarget φ f hf m = torusBorelDescend φ e he f hf := by
    let := torusRoofAction (Y := Y) φ m
    ext x
    refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (fun v y => ?_) x
    exact (torusBorelDescend_mk φ e he f hf v y).symm
  have hroof := torusBorelPullback_spec φ hφ f hf z m
  have hstep := congrArg (ordinaryCohomologyPullback ℂ s.hom) hroof
  rw [← ordinaryCohomologyPullback_comp_stage, ← ordinaryCohomologyPullback_comp_stage,
    hsrc, htgt, torusBorelCohomology_pullback_inclusion] at hstep
  exact hstep

end HodgeAtoms
