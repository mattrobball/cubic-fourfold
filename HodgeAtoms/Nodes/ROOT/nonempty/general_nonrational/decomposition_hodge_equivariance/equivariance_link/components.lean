module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.total_q_bijection_from_degreewise
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Mathlib.Topology.KrullDimension

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Pullback on total cohomology along an isomorphism of complex spaces over `ℂ` is injective. -/
theorem lmap_cohomologyMap_iso_injective {A B : Over (Spec (CommRingCat.of ℂ))} (e : A ≅ B) :
    Function.Injective (DirectSum.lmap fun k : ℕ => Singular.cohomologyMap ℚ k
      (TopCat.ofHom (Point.continuousMap e.hom) :
        TopCat.of (ComplexPoint A) ⟶ TopCat.of (ComplexPoint B))) := by
  refine Function.LeftInverse.injective (g := DirectSum.lmap fun k : ℕ => Singular.cohomologyMap ℚ k
      (TopCat.ofHom (Point.continuousMap e.inv) :
        TopCat.of (ComplexPoint B) ⟶ TopCat.of (ComplexPoint A))) fun x => ?_
  have h : (TopCat.ofHom (Point.continuousMap e.inv) :
      TopCat.of (ComplexPoint B) ⟶ TopCat.of (ComplexPoint A)) ≫
        TopCat.ofHom (Point.continuousMap e.hom) = 𝟙 _ := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    change (p ≫ e.inv) ≫ e.hom = p
    simp
  refine DFinsupp.ext fun k => ?_
  change Singular.cohomologyMap ℚ k _ (Singular.cohomologyMap ℚ k _ (x k)) = x k
  have hc := Singular.cohomologyMap_comp ℚ k
    (TopCat.ofHom (Point.continuousMap e.inv) :
      TopCat.of (ComplexPoint B) ⟶ TopCat.of (ComplexPoint A))
    (TopCat.ofHom (Point.continuousMap e.hom))
  rw [h, Singular.cohomologyMap_id] at hc
  exact (LinearMap.congr_fun hc (x k)).symm

/-- The components of the decomposition map are injective, also after extension to `ℂ`. -/
theorem blowupDecompositionComponents_baseChange_injective
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom)) (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n) :
    Function.Injective ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ) ∧
      ∀ j, Function.Injective
        (((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ) := by
  have flat {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
      (f : A →ₗ[ℚ] B) (hf : Function.Injective f) : Function.Injective (f.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  have : AlgebraicGeometry.IsIntegral X.scheme := X.isIntegral
  have : IsProjective X.over.hom := X.projective
  have : IrreducibleSpace X.scheme :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced X.scheme).mp X.isIntegral).1
  have : IrreducibleSpace I.subscheme :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced I.subscheme).mp inferInstance).1
  have hx : topologicalKrullDim X.scheme = (n : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.over.hom) (d := n)
  have hz : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_krullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := I.subschemeι ≫ X.over.hom) (d := n - r)
  have hdec := (blowupDecompositionMap_bijective X.over.hom n r I hr hrn (by
    change topologicalKrullDim X.scheme = _
    rw [hx, hz]
    exact_mod_cast (Nat.sub_add_cancel hrn).symm)).1
  rw [blowupDecompositionComponents_eq_def]
  have hXt := lmap_cohomologyMap_iso_injective
    (eqToIso (smoothCenterBlowupVariety_over X I r hr hcodim))
  constructor
  · refine flat _ (hXt.comp ?_)
    rw [blowupDecompositionMapComponents_fst]
    exact hdec.comp LinearMap.inl_injective
  · intro j
    refine flat _ (hXt.comp ?_)
    rw [LinearMap.coe_comp]
    refine Function.Injective.comp ?_ (lmap_cohomologyMap_iso_injective eZ.symm)
    rw [blowupDecompositionMapComponents_snd]
    exact hdec.comp (LinearMap.inr_injective.comp fun a b h => by
      simpa using congrFun h j)

end HodgeAtoms
