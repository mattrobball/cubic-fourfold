module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_class
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.connected_ranks
import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

/-- On a connected fixed arm, the full shifted source triangle yields a
relative theory over the prestable base, with its dimension and virtual
class both computed by the absolute fixed theory. -/
theorem bigJFixed_augmented_class
    {X C : StackOver S₀} {c : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) [ConnectedSpace (StackPoints X.X)]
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
    (D : GlobalTwoTermPresentation X.X hX.1 G)
    (ψ : G ⟶ P.cotangentObject hX.1 hC.1)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map ψ))
    (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map ψ))
    {i : DerivedCategory.Q.obj E.resolution ⟶ G}
    {δ : T.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj E.resolution)⟦(1 : ℤ)⟧}
    (tri : Triangle.mk i (ψ ≫ T.transitivity) δ ∈ distTriang _) :
    ∃ (R : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
      (j : DerivedCategory.Q.obj R.resolution ≅ G) (s₁ s₀ : ℕ)
      (H : BehrendFantechiConeWitness hX hC g R s₁ s₀)
      (hd : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁),
      R.presentation = P ∧ HEq R.morphism (j.hom ≫ ψ) ∧
      rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hC g R H) =
        behrendFantechiVirtualClass hX hB p E HE := by
  have aux : ∃ (R : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
      (j : DerivedCategory.Q.obj R.resolution ≅ G) (s₁ s₀ : ℕ),
      R.HasRanks s₁ s₀ ∧ R.presentation = P ∧ HEq R.morphism (j.hom ≫ ψ) := by
    obtain ⟨s₁,s₀,hr⟩ := exists_hasRanks_of_connected hX.1 hC.1 P D ψ h₀ h₁
    let R := relativeObstructionTheoryOfTwoTermMorphism hX.1 hC.1 P D ψ
    have hj : ∃ j : DerivedCategory.Q.obj R.resolution ≅ G,
        R.presentation = P ∧ HEq R.morphism (j.hom ≫ ψ) :=
      relativeObstructionTheoryOfTwoTermMorphism_induction hX.1 hC.1 P D ψ
        (fun Q M a => ∃ j : M ≅ G, Q = P ∧ HEq a (j.hom ≫ ψ)) (fun _ j => ⟨j,rfl,HEq.rfl⟩)
    obtain ⟨j,hj⟩ := hj
    exact ⟨R,j,s₁,s₀,hr,hj⟩
  obtain ⟨R,j,s₁,s₀,hr,rfl,hm⟩ := aux
  obtain ⟨H⟩ := relativeBehrendFantechiConePresentation hX hC g R
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hX hC g R hr)
  have htri : Triangle.mk (i ≫ j.inv) (R.morphism ≫ T.transitivity) δ ∈ distTriang _ := by
    rw [eq_of_heq hm]
    refine isomorphic_distinguished _ tri _ (Triangle.isoMk _ _ (Iso.refl _) j (Iso.refl _) ?_ ?_ ?_)
    all_goals simp
  have hx : Nonempty (GeometricPoint X.X) := by
    by_contra h
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint X.X h
    exact not_isEmpty_of_nonempty (StackPoints X.X) this
  obtain ⟨x⟩ := hx
  have hd := rank_sub_eq_of_homotopyFiber hC g.left hX.1 hC.1 hB.1 R.presentation _ T x
    E.resolution R.resolution _ ⟨_,_,_,htri⟩ ⟨Iso.refl _⟩ r₁ r₀ s₁ s₀
    ⟨E.boundedBelow,E.boundedAbove,E.finiteLocallyFreeMinusOne,E.finiteLocallyFreeZero,HE.geometry.ranks⟩
    ⟨R.boundedBelow,R.boundedAbove,R.finiteLocallyFreeMinusOne,R.finiteLocallyFreeZero,hr⟩
  have eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁ := by omega
  exact ⟨R,j,s₁,s₀,H,eq,rfl,hm,bigJFixed_prestable_class _ hX hB hC p g
    (Over.homMk C.toBase (Category.comp_id _)) hC.2.1 hf E HE R H T _ _ htri eq⟩

end HodgeAtoms.Stack
