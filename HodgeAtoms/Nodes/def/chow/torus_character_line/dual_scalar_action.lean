module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_tensor_carrier
import HodgeAtoms.Nodes.«def».chow.torus_character_line.dual_scalar

/-! # The scalar action of vertical arrows on a dual bundle: the inverse unit -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory Scheme.Modules Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The transitions of the dual bundle along two arrows with one base map differ by the inverse of
the unit by which those of the bundle differ. -/
theorem dual_trans_smul {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {z : A.toSchPseudofunctor.CoGrothendieck} (b : z.base ⟶ z.base)
    (f f₀ : z.fiber ⟶ (A.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj z.fiber)
    (r : Γ(z.base, ⊤)ˣ)
    (h : (stackFiniteLocallyFree_trans L (⟨b, f⟩ : z ⟶ z)).hom.hom =
      (stackFiniteLocallyFree_trans L (⟨b, f₀⟩ : z ⟶ z)).hom.hom ≫
        globalSectionsSmul (L.pullback z).obj r.val) :
    (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual L) (⟨b, f⟩ : z ⟶ z)).hom.hom =
      (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual L) (⟨b, f₀⟩ : z ⟶ z)).hom.hom ≫
        globalSectionsSmul ((stackFiniteLocallyFree_dual L).pullback z).obj (r⁻¹).val :=
  (congrArg (fun e => e.hom.hom) (stackFiniteLocallyFree_trans_dual L (⟨b, f⟩ : z ⟶ z))).trans
    ((dualIso_symm_smul (FiniteLocallyFreeSheaf.pullbackDualIso b (L.pullback z))
      (stackFiniteLocallyFree_trans L (⟨b, f⟩ : z ⟶ z))
      (stackFiniteLocallyFree_trans L (⟨b, f₀⟩ : z ⟶ z)) r h).trans
      (congrArg (fun e => e.hom.hom ≫ globalSectionsSmul (L.pullback z).dual.obj (r⁻¹).val)
        (stackFiniteLocallyFree_trans_dual L (⟨b, f₀⟩ : z ⟶ z)).symm))

/-- An arrow over the identity that acts on a bundle by a unit acts on the dual bundle by the
inverse unit. -/
theorem bigJFixed_dual_scalar {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (ha : a.base = 𝟙 z.base)
    (r : Γ(z.base, ⊤)ˣ) (h : bigJFixed_scalar_action L a ha r.val) :
    bigJFixed_scalar_action (stackFiniteLocallyFree_dual L) a ha (r⁻¹).val := by
  obtain ⟨b, f⟩ := a
  change b = 𝟙 _ at ha
  subst b
  exact (bigJFixed_scalar_action_iff_trans (stackFiniteLocallyFree_dual L) f _).mpr
    (dual_trans_smul L (𝟙 z.base) f (𝟙 z : z ⟶ z).fiber r
      ((bigJFixed_scalar_action_iff_trans L f _).mp h))

end HodgeAtoms
