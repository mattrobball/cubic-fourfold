module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.interface_section
import TauCeti.RingTheory.Derivation.FormallyEtale

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open IsLocalRing
namespace HodgeAtoms

/-- A fixed branch tangent and a moving transverse branch tangent in a
common refinement force an étale section of the relative singular locus. -/
theorem bigJFixed_branch_section {R : Type} [CommRing R] (a : R)
    {X W : Scheme.{0}} [X.Over (Spec (.of R))] [W.Over (Spec (.of R))]
    [PrestableFamily (X ↘ Spec (.of R))] [SyntomicOfRelativeDimension 1 (W ↘ Spec (.of R))]
    (g : W ⟶ X) [Etale g] [g.IsOver (Spec (.of R))]
    (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ]
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = (W ↘ Spec (.of R)))
    (w : W) (hw : g w ∉ (X ↘ Spec (.of R)).smoothLocus) :
    let I := ((W ↘ Spec (.of R)) w).asIdeal
    ∀ [_i : I.IsPrime],
    let L := Localization.AtPrime I
    let b := algebraMap R L a
    ∀ {B : Type} [CommRing B] [IsLocalRing B] [Algebra L B] [IsLocalHom (algebraMap L B)]
      [Algebra (NodeAlgebra L b) B] [IsScalarTower L (NodeAlgebra L b) B]
      [Algebra.FormallyEtale (NodeAlgebra L b) B] [Module.Flat (NodeAlgebra L b) B]
      (φ : NodeAlgebra L b →ₐ[L] B), φ.toRingHom.FormallyEtale →
      (∀ i, IsLocalRing.residue B (algebraMap (NodeAlgebra L b) B (coord b i)) = 0) →
      let x := fun i => algebraMap (NodeAlgebra L b) B (coord b i)
      let y := fun i => φ (coord b i)
      ∀ D E : Derivation L B (ResidueField B),
        D (x 0) ≠ 0 → D (x 1) = 0 → E (x 0) = 0 → E (x 1) ≠ 0 →
        D (y 0) = D (x 0) → D (y 1) = 0 → E (y 0) = 0 → E (y 1) ≠ E (x 1) →
      ∃ (D : Scheme.{0}) (s : D ⟶ (X.singularLocus R).subscheme),
        Etale (s ≫ (X.singularLocus R).subschemeι ≫ (X ↘ Spec (.of R))) ∧
        g w ∈ Set.range (s ≫ (X.singularLocus R).subschemeι) := by
  intro I hI L b B _ _ _ _ _ _ _ _ φ hφ hn x y D E hd dz ez he d₀ d₁ e₀ e₁
  let r := E (y 1) / E (x 1)
  have hr : r ≠ 1 := fun h => e₁ ((div_eq_iff he).mp h |>.trans (one_mul _))
  refine bigJFixed_interface_section a g ψ h w hw φ hφ hn ![1,r] (by simpa using hr) ?_
  intro δ i
  let u := δ (x 0) / D (x 0)
  let v := δ (x 1) / E (x 1)
  have hδ : δ = u • D + v • E := by
    apply Derivation.eq_of_formallyUnramified (S := NodeAlgebra L b)
    have hc : δ.compAlgebraMap (NodeAlgebra L b) =
        (u • D + v • E).compAlgebraMap (NodeAlgebra L b) := by
      apply derivation_ext b
      intro k
      change δ (x k) = (u • D + v • E) (x k)
      fin_cases k <;> simp [u,v,dz,ez,div_mul_cancel₀ _ hd,div_mul_cancel₀ _ he]
    exact fun z => DFunLike.congr_fun hc z
  change δ (y i) = ![1,r] i * δ (x i)
  rw [hδ]
  fin_cases i
  · simp [d₀,e₀,ez]
  · simp [d₁,dz]
    rw [mul_left_comm, show r * E (x 1) = E (y 1) from div_mul_cancel₀ _ he]

end HodgeAtoms
