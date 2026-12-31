module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.key_multiplicity

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_push_pull
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_model
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits


/-- In the absence of cuts, pass from the central virtual class on a model
to the actual open part of the ordering stack. The resulting relative theory
has any prescribed cotangent presentation and compares to the central one. -/
theorem bigJFixed_central_open {K : Type} [Field K]
    {X M Q B C : StackOver (Spec (CommRingCat.of K))} {c κ : ℤ} {s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hM : IsSeparatedDMFiniteType M)
    (hQ : IsSeparatedDMFiniteType Q) (hB : IsSeparatedDMFiniteType B)
    (e : StackOver.Hom X M) (f : StackOver.Hom Q M)
    (ee : e.left.IsFiberwiseEquiv) (ef : f.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hM e) (hf : IsProperMorphismDMStacks hQ hM f)
    (j : StackOver.Hom B X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor B.X.toSchPseudofunctor j.left)
    (A : rationalChowGroup X.X κ)
    (hC : SmoothAlgebraicStackOfDimension C c) (q : StackOver.Hom Q C)
    (G : RelativePerfectObstructionTheory q.left hQ.1 hC.1)
    (J : BehrendFantechiConeWitness hQ hC q G s₁ s₀)
    (hk : κ = c + (s₀ : ℤ) - s₁)
    (model : chowProperPushforward K _ hX hM e hp (rationalChowReindex hk A) =
      chowProperPushforward K _ hQ hM f hf (behrendFantechiVirtualClass hQ hC q G J)) :
    ∃ w : StackOver.Hom B Q,
      Nonempty ((w.left ≫ f.left : B.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅
        j.left ≫ e.left) ∧
      representableOpenImmersion Q.X.toSchPseudofunctor B.X.toSchPseudofunctor w.left ∧
      ∀ (g : StackOver.Hom B C)
        (a : (w.left ≫ q.left : B.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
          g.left ≫ 𝟙 C.X.toSchPseudofunctor)
        (P : RelativeDmCotangentPresentation g.left),
        ∃ (R : RelativePerfectObstructionTheory g.left hB.1 hC.1)
          (H : BehrendFantechiConeWitness hB hC g R s₁ s₀),
          R.presentation = P ∧ G.IsBaseChangeCompatible R w.left (𝟙 C.X) a ∧
          rationalChowReindex (X := B.X) hk (openChowRestriction hB hX j hj κ A) =
            behrendFantechiVirtualClass hB hC g R H := by
  obtain ⟨w,cell,hw,restr⟩ := bigJFixed_open_model hX hM hQ hB e f ee ef hp hf j hj
  refine ⟨w,cell,hw,?_⟩
  intro g a P
  have lift := openRestriction_twoFiberProduct_lift_isRepresentableWith_etale q g w hw a
  obtain ⟨h₀,h₁⟩ := relativeDmCotangentDescent_lowDegree_of_lift hQ.1 hB.1 hC.1 hC.1
    w.left (𝟙 C.X) a lift G.presentation P
  obtain ⟨R,hr,hc,ranks,ht⟩ := G.exists_compatibleBaseChange_termwise_of_comparison
    w.left (𝟙 C.X) a P h₀ h₁
  obtain ⟨_,H,_⟩ := bfConeWitnesses_matching hQ hB hC hC q g w
    (𝟙 (StackOver.toOver C)) a lift identity_isRepresentableWith_flat G J.geometry R hc
    (ranks s₁ s₀ J.geometry.ranks) ht
  refine ⟨R,H,hr,hc,?_⟩
  rw [← openChowRestriction_reindex, restr _ _ _ model, openChowRestriction_apply]
  have flat := representableOpenImmersion_flat_pure_zero w.left hw
  exact behrendFantechiVirtualClass_etaleLift (s := 0) hQ hB hC hC q g w
    (𝟙 (StackOver.toOver C)) a lift identity_isRepresentableWith_flat flat.1 flat.2
    (by omega) G R hc J H

end HodgeAtoms.Stack
