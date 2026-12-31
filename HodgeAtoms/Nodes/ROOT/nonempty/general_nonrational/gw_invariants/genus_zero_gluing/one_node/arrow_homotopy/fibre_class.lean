module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.open_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_chow
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.compatible_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.equiv_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.point_class
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- Let `U` be an open substack of `X × A¹` containing the fibre over a point `i` of the line, with an
obstruction theory `G` over `B × A¹` whose virtual class is the pullback of a class `α` of `X`. If `G` and an
obstruction theory `D` of `X` over `B` have a common restriction to the fibre of `U` over `i`, then `α` is the
virtual class of `D`. -/
theorem virtualClass_eq_of_fibre {X B : StackOver S} {b : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (T : ClosedSubstack (arrowHomotopyProdA1 (K := K) X).X)
    (hU : IsSeparatedDMFiniteType (T.openComplement (arrowHomotopyProdA1 (K := K) X)).1)
    (i : StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K)))
    (hi : IsStackRegularClosedImmersionOfCodimension 1 i.left)
    (hl : ∃ g : StackOver.Hom (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) X) i)
      (T.openComplement (arrowHomotopyProdA1 (K := K) X)).1,
      g.left.vcomp (T.openComplement (arrowHomotopyProdA1 (K := K) X)).2.left =
        (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) X) i).left)
    (D : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (V : BehrendFantechiConeWitness (E := D) hX hB p s₁ s₀) :
    let U := (T.openComplement (arrowHomotopyProdA1 (K := K) X)).1
    let j : StackOver.Hom U (arrowHomotopyProdA1 (K := K) X) :=
      (T.openComplement (arrowHomotopyProdA1 (K := K) X)).2
    let q : StackOver.Hom U (arrowHomotopyProdA1 (K := K) B) :=
      @CategoryStruct.comp _ _ U.toOver (arrowHomotopyProdA1 (K := K) X).toOver
        (arrowHomotopyProdA1 (K := K) B).toOver j (arrowHomotopyProdMap (K := K) p)
    let t := arrowHomotopyProdSnd (K := K) B
    let test : StackOver.Hom U (arrowHomotopyA1Stack (K := K)) :=
      @CategoryStruct.comp _ _ U.toOver (arrowHomotopyProdA1 (K := K) B).toOver
        (arrowHomotopyA1Stack (K := K)).toOver q t
    let r : StackOver.Hom U X :=
      @CategoryStruct.comp _ _ U.toOver (arrowHomotopyProdA1 (K := K) X).toOver X.toOver
        j (arrowHomotopyProdFst (K := K) X)
    let g := StackOver.twoFibreProductFst test i
    let k := StackOver.twoFibreProductFst t i
    ∀ (G : RelativePerfectObstructionTheory (X := U.X) (Y := (arrowHomotopyProdA1 (K := K) B).X)
        q.left hU.1 (lineProduct_smooth hB).1)
      (_ : G.HasRanks r₁ r₀)
      (W : BehrendFantechiConeWitness (E := G) hU (lineProduct_smooth hB) q r₁ r₀)
      (flat : IsFlatMorphismDMStacks r.left) (pure : IsPureRelativeDimensionDMStacks r.left 1)
      (hd : (s₀ : ℤ) - s₁ = (r₀ : ℤ) - r₁)
      (α : rationalChowGroup X.X (b + s₀ - s₁))
      (_ : behrendFantechiVirtualClass hU (lineProduct_smooth hB) q G W =
        rationalChowReindex (show b + (s₀ : ℤ) - s₁ + ((1 : ℕ) : ℤ) = b + 1 + r₀ - r₁ by
          push_cast; omega) (rationalChowFlatPullback hU hX r flat 1 pure _ α))
      (_ : ∀ {Q C : StackOver S} (hQ : IsDeligneMumford Q.X) (hC : IsAlgebraicStack C.X)
        (g : StackOver.Hom Q U) (k : StackOver.Hom C (arrowHomotopyProdA1 (K := K) B))
        (f : StackOver.Hom Q C) (e : (g.left ≫ q.left : Q.X.toSchPseudofunctor ⟶ _) ≅ f.left ≫ k.left)
        (F : RelativePerfectObstructionTheory (X := Q.X) (Y := C.X) f.left hQ hC),
        (∃ h : StackOver.Hom Q (arrowHomotopyPtStack (K := K)),
          Nonempty ((g.left ≫ test.left : Q.X.toSchPseudofunctor ⟶ _) ≅ h.left ≫ i.left)) →
        G.IsBaseChangeCompatible F g.left k.left e →
        ∃ e', D.IsBaseChangeCompatible F (g.left.vcomp r.left)
          (k.left.vcomp (arrowHomotopyProdFst (K := K) B).left) e'),
      α = behrendFantechiVirtualClass hX hB p D V := by
  intro U j q t test r g k G hr W flat pure hd α hα hc
  have ht := nonempty_iso_comp_of_iso j (arrowHomotopyProdMap (K := K) p) t (arrowHomotopyProdSnd (K := K) X)
    (lineProduct_square (K := K) p).2 q rfl test rfl
  let s : StackOver.Hom (StackOver.twoFibreProduct test i) X :=
    @CategoryStruct.comp _ _ (StackOver.twoFibreProduct test i).toOver U.toOver X.toOver g r
  let f : StackOver.Hom (StackOver.twoFibreProduct t i) B :=
    @CategoryStruct.comp _ _ (StackOver.twoFibreProduct t i).toOver (arrowHomotopyProdA1 (K := K) B).toOver
      B.toOver k (arrowHomotopyProdFst (K := K) B)
  have hs : s.left.IsFiberwiseEquiv := openFibre_isFiberwiseEquiv T i test ht hl
  have hf : f.left.IsFiberwiseEquiv := lineProduct_fibre B i
  refine virtualClass_eq_of_specialization hX hB hU (lineProduct_smooth hB)
    (arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K))
    (arrowHomotopyPtStack_isSeparatedDMFiniteType (K := K)) p q t i hi D V G hr W hd α s hs f hf
    (exists_fibreSquare q t i) ?_ ?_
  · intro hQ' hC p' e F hF
    exact hc hQ' hC g k p' e F
      ⟨StackOver.twoFibreProductSnd test i, ⟨TauCeti.Stack.twoFiberProduct.iso test.left i.left⟩⟩ hF
  · intro sflat spure
    have gy := lineProduct_open_gysin hX T hU r rfl flat pure i hi test ht s rfl sflat spure _ α
    refine Eq.trans ?_ gy
    rw [hα]
    refine (congrArg _ (refinedGysin_reindex _ _ hU i test 1 hi _ (by push_cast; omega) _)).trans ?_
    exact rationalChowReindex_trans _ _ _

end HodgeAtoms.Stack
