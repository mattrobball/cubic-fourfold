module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import TauCeti.CategoryTheory.Sites.Units
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- For a smooth real manifold `M`, the smooth exponential sheaf morphism `A_M ⟶ A_M^*` from the
sheaf of smooth complex-valued functions to the sheaf of nowhere-zero smooth complex-valued
functions under multiplication, sending each local smooth section `f` on `U` to the nowhere-zero
smooth unit `x ↦ exp(2πi f(x))` with inverse `x ↦ exp(-2πi f(x))`. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.child2"]
noncomputable def smoothExponential
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] :
    smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ ⟶
    (CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
      (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ) where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun f =>
            let fMap : C^∞⟮𝓘(ℝ, Fin d → ℝ), (U.unop : Opens M); 𝓘(ℝ, ℂ), ℂ⟯ := Additive.toMul f
            let h_const : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) ∞
                (fun _ : ↥U.unop => (2 * Real.pi * Complex.I : ℂ)) := contMDiff_const
            let h_neg_const : ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) ∞
                (fun _ : ↥U.unop => (-2 * Real.pi * Complex.I : ℂ)) := contMDiff_const
            let h_exp : ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) ∞ Complex.exp :=
              Complex.contDiff_exp.contMDiff
            Additive.ofMul
              { val := (⟨fun x => Complex.exp (2 * Real.pi * Complex.I * fMap x),
                  h_exp.comp (h_const.mul fMap.contMDiff)⟩ :
                  C^∞⟮𝓘(ℝ, Fin d → ℝ), (U.unop : Opens M); 𝓘(ℝ, ℂ), ℂ⟯)
                inv := (⟨fun x => Complex.exp (-2 * Real.pi * Complex.I * fMap x),
                  h_exp.comp (h_neg_const.mul fMap.contMDiff)⟩ :
                  C^∞⟮𝓘(ℝ, Fin d → ℝ), (U.unop : Opens M); 𝓘(ℝ, ℂ), ℂ⟯)
                val_inv := ContMDiffMap.ext fun x => by
                  change Complex.exp (2 * Real.pi * Complex.I * fMap x) *
                    Complex.exp (-2 * Real.pi * Complex.I * fMap x) = 1
                  rw [← Complex.exp_add]
                  have h : 2 * Real.pi * Complex.I * fMap x +
                      (-2 * Real.pi * Complex.I * fMap x) = 0 := by ring
                  rw [h, Complex.exp_zero]
                inv_val := ContMDiffMap.ext fun x => by
                  change Complex.exp (-2 * Real.pi * Complex.I * fMap x) *
                    Complex.exp (2 * Real.pi * Complex.I * fMap x) = 1
                  rw [← Complex.exp_add]
                  have h : -2 * Real.pi * Complex.I * fMap x +
                      (2 * Real.pi * Complex.I * fMap x) = 0 := by ring
                  rw [h, Complex.exp_zero] }
          map_zero' := Units.ext (ContMDiffMap.ext fun x => by
            change Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ)) = 1
            simp)
          map_add' := fun f g => Units.ext (ContMDiffMap.ext fun x => by
            let fMap : C^∞⟮𝓘(ℝ, Fin d → ℝ), (U.unop : Opens M); 𝓘(ℝ, ℂ), ℂ⟯ := Additive.toMul f
            let gMap : C^∞⟮𝓘(ℝ, Fin d → ℝ), (U.unop : Opens M); 𝓘(ℝ, ℂ), ℂ⟯ := Additive.toMul g
            change Complex.exp (2 * Real.pi * Complex.I * (fMap x + gMap x)) =
              Complex.exp (2 * Real.pi * Complex.I * fMap x) *
              Complex.exp (2 * Real.pi * Complex.I * gMap x)
            rw [mul_add, Complex.exp_add]) }
      naturality := fun U V i => by
        ext f
        exact Units.ext (ContMDiffMap.ext fun x => rfl) }

end HodgeAtoms
