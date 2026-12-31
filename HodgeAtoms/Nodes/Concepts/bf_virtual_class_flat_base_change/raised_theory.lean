module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_theory
import StacksFrontier.Homology.DoubleMappingCone

public section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The resolution of an obstruction theory is a global two-term presentation of its complex. -/
theorem RelativePerfectObstructionTheory.exists_twoTermPresentation
    {X B : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X B} {hX : IsDeligneMumford X}
    {hB : IsAlgebraicStack B} (E : RelativePerfectObstructionTheory f hX hB) :
    ∃ V : GlobalTwoTermPresentation X hX (DerivedCategory.Q.obj E.resolution),
      V.neg = E.resolution.X (-1) ∧ V.zero = E.resolution.X 0 := by
  have : E.resolution.IsStrictlyGE (-1) := E.boundedBelow
  have : E.resolution.IsStrictlyLE 0 := E.boundedAbove
  let D := E.resolution.d (-1) 0
  let iso := Stacks.HomologicalComplex.doubleIsoOfIsZero (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) D (by decide) (by decide) E.resolution (Iso.refl _) (Iso.refl _)
    (by simp [D]) (by
      intro k hk
      change 0 + 1 = k at hk
      exact (CochainComplex.isZero_of_isStrictlyLE E.resolution 0 k (by omega)).eq_of_tgt _ _)
    (by
      intro k hk hl
      rcases show k < -1 ∨ 0 < k by omega with h | h
      · exact CochainComplex.isZero_of_isStrictlyGE E.resolution (-1) k h
      · exact CochainComplex.isZero_of_isStrictlyLE E.resolution 0 k h)
  exact ⟨{ neg := E.resolution.X (-1)
           zero := E.resolution.X 0
           differential := D
           neg_locallyFree := E.finiteLocallyFreeMinusOne
           zero_locallyFree := E.finiteLocallyFreeZero
           iso := DerivedCategory.Q.mapIso iso }, rfl, rfl⟩

/-- **Raising an obstruction theory along a smooth map of bases.** Let `X → B' → B` have smooth
bases, let `E` be an obstruction theory over `B`, and let `A` be a vector bundle on `X` with a map to
the complex of `E` such that the cone of `A → L_{X/B}` is `L_{X/B'}` by the natural map. Then the cone
of `A → E` is the complex of an obstruction theory over `B'` with the same virtual class. -/
theorem exists_raisedTheory {K : Type} [Field K]
    {X B' B : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B') (q : StackOver.Hom X B) (π : StackOver.Hom B' B)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
    (e : ((𝟙 _ : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p.left ≫ π.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) q.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB q r₁ r₀)
    (P : RelativeDmCotangentPresentation (X := X.X) (S := B'.X) p.left)
    (A : DifferentialStackModules X.X)
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) A)
    (hr : EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison X.X).inv).obj A) c)
    (u : (DerivedCategory.singleFunctor _ 0).obj A ⟶ DerivedCategory.Q.obj E.resolution)
    (δ : P.cotangentObject hX.1 hB'.1 ⟶ ((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧)
    (h : Triangle.mk (u ≫ E.morphism) ((dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1 q.left p.left (𝟙 _) π.left e
        E.presentation P).val) δ ∈ distTriang _)
    (hd : b' = b + c) :
    ∃ (F : RelativePerfectObstructionTheory (X := X.X) (Y := B'.X) p.left hX.1 hB'.1)
      (hF : BehrendFantechiConeWitness (E := F) hX hB' p (r₁ + c) r₀)
      (x : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
      (w : DerivedCategory.Q.obj F.resolution ⟶ ((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧),
      F.presentation = P ∧ Triangle.mk u x w ∈ distTriang _ ∧
      x ≫ F.morphism = E.morphism ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
        (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1 q.left p.left (𝟙 _) π.left e
          E.presentation F.presentation).val ∧
      rationalChowReindex (X := X.X)
        (show b' + (r₀ : ℤ) - ((r₁ + c : ℕ) : ℤ) = b + (r₀ : ℤ) - r₁ by push_cast; omega)
        (behrendFantechiVirtualClass hX hB' p F hF) = behrendFantechiVirtualClass hX hB q E hE := by
  obtain ⟨V, hn, hz⟩ := E.exists_twoTermPresentation
  have rk := hE.geometry.ranks
  obtain ⟨F, -, -, -, -, -, x, w, ψ, rank, -, -, -, pres, hψ, tri, hx, hw⟩ :=
    HodgeAtoms.bigJFixed_evaluation_theory hX.1 hB'.1 P V E.morphism E.isoH0 E.epiHMinus1 A hA u _ _ δ h rfl
      (a := r₁) (b := r₀) (c := c) (hn ▸ rk.1) (hz ▸ rk.2) hr
  subst pres
  obtain rfl := eq_of_heq hψ
  obtain ⟨hF⟩ := relativeBehrendFantechiConePresentation hX hB' p F
    (F.coneHypotheses_of_hasRanks hX hB' p rank)
  exact ⟨F, hF, x, w, rfl, tri, hx, behrendFantechiVirtualClass_smoothBase hX hB' hB p q π hπ e E hE F hF
    A hA u x w _ rfl δ tri h hx hw _⟩

end HodgeAtoms.Stack
