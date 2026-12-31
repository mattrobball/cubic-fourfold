module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- If `e : TorusVectors ι n → TorusVectors κ n` is continuous and `φ`-equivariant, then at
stage `n` the torus-equivariant Borel pullback `torusBorelPullback φ hφ f hf` agrees with
ordinary cohomology pullback along `torusBorelDescend φ e he f hf`. -/
theorem torusBorelPullback_val_of_vectorMap {ι κ Y Z : Type} [Finite ι] [Finite κ]
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (n : ℕ) (e : C(TorusVectors ι n, TorusVectors κ n))
    (he : ∀ t v, e (t • v) = φ t • e v)
    (z : torusBorelCohomology κ Z) :
    (torusBorelPullback φ hφ f hf z).val n =
      ordinaryCohomologyPullback ℂ (torusBorelDescend φ e he f hf).hom (z.val n) := by
  let s : torusBorelApproximation ι Y n ⟶ torusBorelRoof φ Y n :=
    letI := torusRoofAction (Y := Y) φ n
    TopCat.ofHom
      { toFun := Quotient.lift
          (fun p : TorusVectors ι n × Y =>
            TauCeti.BalancedProduct.mk (ι → ℂˣ) p.1 (e p.1, p.2)) (by
            rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
            obtain rfl : t • b = a := congrArg Prod.fst ht
            obtain rfl : t • y' = y := congrArg Prod.snd ht
            change TauCeti.BalancedProduct.mk (ι → ℂˣ) (t • b) (e (t • b), t • y') =
              TauCeti.BalancedProduct.mk (ι → ℂˣ) b (e b, y')
            rw [he, TauCeti.BalancedProduct.mk_smul_left]
            congr 1
            change (φ t⁻¹ • φ t • e b, t⁻¹ • t • y') = _
            rw [map_inv, inv_smul_smul, inv_smul_smul])
        continuous_toFun := Continuous.quotient_lift
          (continuous_quotient_mk'.comp
            (continuous_fst.prodMk ((e.continuous.comp continuous_fst).prodMk continuous_snd))) _ }
  have hsrc : s ≫ torusBorelRoofSource φ Y n = 𝟙 _ := by
    let := torusRoofAction (Y := Y) φ n
    ext x
    refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (fun v y => ?_) x
    change TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
        (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl)
        (TauCeti.BalancedProduct.mk (ι → ℂˣ) v (e v, y)) =
      TauCeti.BalancedProduct.mk (ι → ℂˣ) v y
    exact TauCeti.BalancedProduct.mapRight_mk _ _ _ _
  have htgt : s ≫ torusBorelRoofTarget φ f hf n = torusBorelDescend φ e he f hf := by
    let := torusRoofAction (Y := Y) φ n
    ext x
    refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ) (fun v y => ?_) x
    exact (torusBorelDescend_mk φ e he f hf v y).symm
  have hroof := torusBorelPullback_spec φ hφ f hf z n
  have hstep := congrArg (ordinaryCohomologyPullback ℂ s.hom) hroof
  rw [← ordinaryCohomologyPullback_comp_stage, ← ordinaryCohomologyPullback_comp_stage,
    hsrc, htgt, ordinaryCohomologyPullback_id_apply] at hstep
  exact hstep

end HodgeAtoms
