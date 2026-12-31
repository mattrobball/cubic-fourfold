module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)

private theorem lmap_eqToHom_comp {A B : Over Base} (h : A = B) {V : Type} [AddCommGroup V]
    [Module ℚ V] (f : V →ₗ[ℚ] ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint B)) k : Type))
    (f' : V →ₗ[ℚ] ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint A)) k : Type))
    (hf : HEq f f') :
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k
      (TopCat.ofHom (Point.continuousMap (eqToHom h)))) ∘ₗ f = f' := by
  subst h
  obtain rfl := eq_of_heq hf
  have h1 : (TopCat.ofHom (Point.continuousMap (eqToHom (rfl : A = A))) :
      TopCat.of (ComplexPoint A) ⟶ TopCat.of (ComplexPoint A)) = 𝟙 _ := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    change p ≫ eqToHom rfl = p
    simp
  rw [h1]
  refine LinearMap.ext fun v => DFinsupp.ext fun k => ?_
  change Singular.cohomologyMap ℚ k (𝟙 _) (f v k) = f v k
  rw [Singular.cohomologyMap_id]
  rfl

/-- The base component of the decomposition is the decomposition map on the base summand. -/
theorem blowupDecompositionComponents_fst_eq
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    :
    letI : IsProjective X.over.hom := X.projective
    (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1 =
      blowupDecompositionMap X.over.hom n r I hr hrn ∘ₗ LinearMap.inl ℚ _ _ := by
  have : IsProjective X.over.hom := X.projective
  rw [blowupDecompositionComponents_eq_def, ← blowupDecompositionMapComponents_fst]
  exact lmap_eqToHom_comp (smoothCenterBlowupVariety_over X I r hr hcodim) _ _ HEq.rfl

/-- A center component of the decomposition is the decomposition map on a center summand, after the
transport of the center to its embedded model. -/
theorem blowupDecompositionComponents_snd_eq
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    (l : Fin (r - 1)) :
    letI : IsProjective X.over.hom := X.projective
    (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 l =
      (blowupDecompositionMap X.over.hom n r I hr hrn ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ
        LinearMap.single ℚ (fun _ : Fin (r - 1) => ⨁ k : ℕ, (Singular.Cohomology ℚ
          (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) k : Type)) l) ∘ₗ
        DirectSum.lmap fun k => Singular.cohomologyMap ℚ k
          (TopCat.ofHom (Point.continuousMap eZ.inv) :
            TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ⟶
              TopCat.of (ComplexPoint Z.over)) := by
  have : IsProjective X.over.hom := X.projective
  rw [blowupDecompositionComponents_eq_def, ← blowupDecompositionMapComponents_snd]
  exact congrArg (· ∘ₗ _)
    (lmap_eqToHom_comp (smoothCenterBlowupVariety_over X I r hr hcodim) _ _ HEq.rfl)

end HodgeAtoms
