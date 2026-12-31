module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_class
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.connected_ranks
import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

/-- On any inhabited split ordering cover, identify both the virtual
dimension and class of the matched theory from the full domain triangle.
The cover may have more than one connected component. -/
theorem bigJFixed_matched_class
    {X C : StackOver S₀} {c : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (x : GeometricPoint X.X)
    (hB : SmoothAlgebraicStackOfDimension pt 0)
    (hC : SmoothAlgebraicStackOfDimension C c)
    (p : StackOver.Hom X pt) (g : StackOver.Hom X C)
    (hf : p.left = g.left.vcomp C.toBase)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := schemeStack S₀) p.left hX.1 hB.1)
    (HE : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (P : RelativeDmCotangentPresentation (X := X.X) (S := C.X) g.left)
    (T : StackCotangentTransitivityForComposite (X := X.X) (B := C.X) (S := schemeStack S₀)
      g.left C.toBase hX.1 hC.1 hB.1 P (hf ▸ E.presentation))
    {G : DerivedCategory (DifferentialStackModules X.X)}
    (ψ : G ⟶ P.cotangentObject hX.1 hC.1)
    {i : DerivedCategory.Q.obj E.resolution ⟶ G}
    {δ : T.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj E.resolution)⟦(1 : ℤ)⟧}
    (tri : Triangle.mk i (ψ ≫ T.transitivity) δ ∈ distTriang _)
    (R : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
    (H : BehrendFantechiConeWitness hX hC g R s₁ s₀)
    (j : DerivedCategory.Q.obj R.resolution ≅ G) (hp : R.presentation = P)
    (hm : HEq R.morphism (j.hom ≫ ψ))
    {Y : StackOver S₀} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y pt) (l : StackOver.Hom X Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (e : (l.left ≫ z.left : X.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (F : RelativePerfectObstructionTheory z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z F r₁ r₀)
    (hc : F.IsBaseChangeCompatible E l.left (𝟙 (schemeStack S₀)) e)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0)
    : ∃ hd : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁,
      rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hC g R H) =
        rationalChowReindex (X := X.X) (Int.add_zero (0 + (r₀ : ℤ) - r₁))
          (rationalChowFlatPullback hX hY l flat 0 pure _ (behrendFantechiVirtualClass hY hB z F HG)) := by
  subst P
  have htri : Triangle.mk (i ≫ j.inv) (R.morphism ≫ T.transitivity) δ ∈ distTriang _ := by
    rw [eq_of_heq hm]
    refine isomorphic_distinguished _ tri _ (Triangle.isoMk _ _ (Iso.refl _) j (Iso.refl _) ?_ ?_ ?_)
    all_goals simp
  have hd := rank_sub_eq_of_homotopyFiber hC g.left hX.1 hC.1 hB.1 R.presentation _ T x
    E.resolution R.resolution _ ⟨_,_,_,htri⟩ ⟨Iso.refl _⟩ r₁ r₀ s₁ s₀
    ⟨E.boundedBelow,E.boundedAbove,E.finiteLocallyFreeMinusOne,E.finiteLocallyFreeZero,HE.geometry.ranks⟩
    ⟨R.boundedBelow,R.boundedAbove,R.finiteLocallyFreeMinusOne,R.finiteLocallyFreeZero,H.geometry.ranks⟩
  have eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁ := by omega
  have lift := (bigJFixed_flags_lift z p l I v hv hs rep split e).2
  refine ⟨eq, (bigJFixed_prestable_class _ hX hB hC p g
    (Over.homMk C.toBase (Category.comp_id _)) hC.2.1 hf E HE R H T _ _ htri eq).trans ?_⟩
  exact (behrendFantechiVirtualClass_etaleLift (s := 0) hY hX hB hB z p l
    (𝟙 (StackOver.toOver pt)) e lift identity_isRepresentableWith_flat flat pure
    (by omega) F E hc HG HE).symm

end HodgeAtoms.Stack
