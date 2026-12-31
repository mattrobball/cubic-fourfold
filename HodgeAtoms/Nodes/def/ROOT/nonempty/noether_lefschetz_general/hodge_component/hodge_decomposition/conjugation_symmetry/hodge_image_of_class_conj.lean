module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison

@[expose] public section

open CategoryTheory TauCeti
open scoped Manifold ContDiff

/-- An involutive conjugate-semilinear map that conjugates the transported classes of all
closed forms exchanges the images of the two Hodge components. -/
@[blueprint "hodge_image_of_class_conj"]
theorem HodgeAtoms.conjugateHodgeComponents_of_class_eq
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (p q : ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V] :
    let k := p + q
    let H : ℕ → Type := fun n => ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of Y)) : Type)
    ∀ (e : H k →ₗ[ℂ] V) (g : V →ₛₗ[starRingEnd ℂ] V), Function.Involutive g →
      (∀ (φ ψ : TauCeti.complexClosedForms 𝓘(ℝ, E) Y k),
        (∀ (y : Y) (v : Fin k → TangentSpace 𝓘(ℝ, E) y),
          (ψ.1.1 y) v = starRingEnd ℂ ((φ.1.1 y) v)) →
        g (e ((HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k)
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ))) =
          e ((HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k)
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k ψ))) →
      Submodule.map g (Submodule.map e
        ((TauCeti.complexDeRhamCohomology.hodgePiece
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) (p + q) p q).map
          (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)))) =
        Submodule.map e ((show q + p = k from Nat.add_comm q p) ▸
          ((TauCeti.complexDeRhamCohomology.hodgePiece
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) (q + p) q p).map
            (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y (q + p)))) := by
  intro k H e g _ hg
  let I := 𝓘(ℝ, E)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E Y
  let G (j : ℕ) := HodgeAtoms.complexDeRhamComparison I Y j
  let d := (complexDeRhamCohomology.conj (I := I) (M := Y) k).toEquiv.toLinearMap
  let f := e.comp (G k)
  have hcomm : (g.comp f : _ →ₗ⋆[ℂ] _) = f.comp d := by
    apply LinearMap.ext
    intro x
    obtain ⟨φ, rfl⟩ := complexDeRhamCohomology.mk_surjective I k x
    change g (e (G k (complexDeRhamCohomology.mk I k φ))) =
      e (G k ((complexDeRhamCohomology.conj (I := I) (M := Y) k).toEquiv
        (complexDeRhamCohomology.mk I k φ)))
    rw [complexDeRhamCohomology.conj_mk]
    apply hg φ (complexClosedForms.conj I φ)
    intro y v
    change ((complexClosedForms.conj I φ).val.val y) v = starRingEnd ℂ ((φ.val.val y) v)
    rw [complexClosedForms.coe_conj, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rfl
  have hpiece (a b j : ℕ) (hab : a + b = j) (ej : H j →ₗ[ℂ] V) :
      (complexDeRhamCohomology.hodgePiece J j a b).map (ej.comp (G j)) =
        (hab ▸ (complexDeRhamCohomology.hodgePiece J (a + b) a b).map (G (a + b))).map ej := by
    subst j
    exact Submodule.map_comp (G (a + b)) ej _
  let P := complexDeRhamCohomology.hodgePiece J k p q
  let Q := complexDeRhamCohomology.hodgePiece J k q p
  calc
    _ = (P.map f).map g := congrArg (Submodule.map g) (hpiece p q k rfl e).symm
    _ = P.map (g.comp f) := (Submodule.map_comp f g P).symm
    _ = P.map (f.comp d) := congrArg (fun m => P.map m) hcomm
    _ = (P.map d).map f := Submodule.map_comp d f P
    _ = Q.map f := congrArg (Submodule.map f) (complexDeRhamCohomology.map_conj_hodgePiece J p q)
    _ = _ := hpiece q p k (Nat.add_comm q p) e
