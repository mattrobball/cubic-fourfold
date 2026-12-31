module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedAmplitude.UpperBounds

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

universe u v

/-- The homology functors in degrees `0` and `-1` of a morphism truncated at
`-1` have the same isomorphism and epimorphism properties as those of the
original morphism, since the truncation projection is an isomorphism in
degrees at least `-1`. -/
@[blueprint "classical_fixed_truncGE_homology_transfer"]
theorem truncGEHomologyTransfer {C : Type v} [Category.{u} C] [Abelian C]
    [HasDerivedCategory C] {E Z : DerivedCategory C} (ψ : E ⟶ Z)
    (h0 : IsIso ((DerivedCategory.homologyFunctor C 0).map ψ))
    (hm1 : Epi ((DerivedCategory.homologyFunctor C (-1)).map ψ)) :
    IsIso ((DerivedCategory.homologyFunctor C 0).map
        ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ)) ∧
      Epi ((DerivedCategory.homologyFunctor C (-1)).map
        ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ)) := by
  have hsq : ∀ (f : E ⟶ Z),
      f ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z) =
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E) ≫
          (DerivedCategory.TStructure.t.truncGE (-1)).map f :=
    fun f => (DerivedCategory.TStructure.t.truncGEπ (-1)).naturality f
  have hπ : ∀ (i : ℤ), -1 ≤ i → ∀ X : DerivedCategory C,
      IsIso ((DerivedCategory.homologyFunctor C i).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app X)) :=
    fun i hi X => Stacks.AlgebraicGeometry.isIso_homology_truncGE X (-1) i hi
  have key : ∀ (i : ℤ), -1 ≤ i →
      (DerivedCategory.homologyFunctor C i).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E) ≫
        (DerivedCategory.homologyFunctor C i).map
          ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ) =
      (DerivedCategory.homologyFunctor C i).map ψ ≫
        (DerivedCategory.homologyFunctor C i).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z) := by
    intro i _
    have h := congrArg (DerivedCategory.homologyFunctor C i).map (hsq ψ)
    simp only [Functor.map_comp] at h
    exact h.symm
  constructor
  · have hE := hπ 0 (by norm_num) E
    have hZ := hπ 0 (by norm_num) Z
    haveI : IsIso ((DerivedCategory.homologyFunctor C 0).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) := hE
    haveI : IsIso ((DerivedCategory.homologyFunctor C 0).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z)) := hZ
    haveI := h0
    have key0 : (DerivedCategory.homologyFunctor C 0).map
          ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ) =
        inv ((DerivedCategory.homologyFunctor C 0).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) ≫
        ((DerivedCategory.homologyFunctor C 0).map ψ ≫
          (DerivedCategory.homologyFunctor C 0).map
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z)) := by
      calc (DerivedCategory.homologyFunctor C 0).map
              ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ)
          = inv ((DerivedCategory.homologyFunctor C 0).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) ≫
            ((DerivedCategory.homologyFunctor C 0).map
                ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E) ≫
              (DerivedCategory.homologyFunctor C 0).map
                ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ)) := by
            rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv ((DerivedCategory.homologyFunctor C 0).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) ≫
            ((DerivedCategory.homologyFunctor C 0).map ψ ≫
              (DerivedCategory.homologyFunctor C 0).map
                ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z)) := by
            rw [key 0 (by norm_num)]
    rw [key0]
    infer_instance
  · have hE := hπ (-1) (by norm_num) E
    have hZ := hπ (-1) (by norm_num) Z
    haveI : IsIso ((DerivedCategory.homologyFunctor C (-1)).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) := hE
    haveI : IsIso ((DerivedCategory.homologyFunctor C (-1)).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z)) := hZ
    haveI := hm1
    have keym1 : (DerivedCategory.homologyFunctor C (-1)).map
          ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ) =
        inv ((DerivedCategory.homologyFunctor C (-1)).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) ≫
        ((DerivedCategory.homologyFunctor C (-1)).map ψ ≫
          (DerivedCategory.homologyFunctor C (-1)).map
            ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z)) := by
      calc (DerivedCategory.homologyFunctor C (-1)).map
              ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ)
          = inv ((DerivedCategory.homologyFunctor C (-1)).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) ≫
            ((DerivedCategory.homologyFunctor C (-1)).map
                ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E) ≫
              (DerivedCategory.homologyFunctor C (-1)).map
                ((DerivedCategory.TStructure.t.truncGE (-1)).map ψ)) := by
            rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv ((DerivedCategory.homologyFunctor C (-1)).map
              ((DerivedCategory.TStructure.t.truncGEπ (-1)).app E)) ≫
            ((DerivedCategory.homologyFunctor C (-1)).map ψ ≫
              (DerivedCategory.homologyFunctor C (-1)).map
                ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Z)) := by
            rw [key (-1) (by norm_num)]
    rw [keym1]
    infer_instance

end HodgeAtoms
