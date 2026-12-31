module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_cover_iconormal_affine
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point

public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- Conormal frames with affine ambient schemes cover each point for the fppf topology. -/
theorem bigJFixed_frame_cover
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
    {r₁ r₀ : ℕ} {M : StackFiniteLocallyFreeModule X.X}
    (T : BigJFixedConeTest hX hB p E r₁ r₀ M) :
    ∀ z : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology z.base,
      ∀ (a : X.X.toSchPseudofunctor.CoGrothendieck) (θ : a ⟶ z), R θ.base →
        ∃ i : BigJFixedFrame T, Nonempty (a ⟶ i.c.point) := by
  intro z
  obtain ⟨R,hR,hc⟩ := exists_isConormalFrame_affine hX.1 hB.1
    (fun U t => ((sliceModel_baseChange p.left (Over.w p) hX.1 hX.2.2 hB.1).1 U t).2)
    E.presentation T.P E.morphism M T.frameIso₁ z
  refine ⟨R,hR, ?_⟩
  intro a θ hf
  obtain ⟨c,n,w,s,h,ha,⟨φ⟩⟩ := hc θ.base hf
  obtain ⟨σ,_⟩ := exists_restrictPoint_lift θ θ.base (𝟙 a.base) (Category.id_comp _)
  exact ⟨⟨c,ha,n,w,s,h⟩, ⟨σ ≫ φ⟩⟩

end HodgeAtoms
