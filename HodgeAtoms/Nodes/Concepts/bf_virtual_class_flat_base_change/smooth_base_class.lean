module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_bundle_vanishing
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1

set_option backward.isDefEq.respectTransparency false in
/-- **The virtual class does not see a smooth change of the base.** Let `X → B' → B` have smooth
bases, with the relative cotangent complex of `B' → B` a vector bundle `A` on `X`, and let `E` and
`F` be obstruction theories over `B` and over `B'` that differ by `A`, compatibly with the cotangent
complexes. Then the two virtual classes agree. -/
theorem behrendFantechiVirtualClass_smoothBase {K : Type} [Field K]
    {X B' B : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B') (q : StackOver.Hom X B) (π : StackOver.Hom B' B)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
    (e : ((𝟙 _ : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p.left ≫ π.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) q.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB q r₁ r₀)
    (F : RelativePerfectObstructionTheory (X := X.X) (Y := B'.X) p.left hX.1 hB'.1)
    (hF : BehrendFantechiConeWitness (E := F) hX hB' p s₁ s₀)
    (A : DifferentialStackModules X.X)
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) A)
    (u : (DerivedCategory.singleFunctor _ 0).obj A ⟶ DerivedCategory.Q.obj E.resolution)
    (x : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
    (w : DerivedCategory.Q.obj F.resolution ⟶ ((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧)
    (m : E.presentation.cotangentObject hX.1 hB.1 ⟶ F.presentation.cotangentObject hX.1 hB'.1)
    (hm : m = (dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1 q.left p.left (𝟙 _) π.left e
        E.presentation F.presentation).val)
    (δ : F.presentation.cotangentObject hX.1 hB'.1 ⟶ ((DerivedCategory.singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧)
    (h₁ : Triangle.mk u x w ∈ distTriang _) (h₂ : Triangle.mk (u ≫ E.morphism) m δ ∈ distTriang _)
    (sq : x ≫ F.morphism = E.morphism ≫ m) (hw : F.morphism ≫ δ = w)
    (hd : b' + (s₀ : ℤ) - s₁ = b + (r₀ : ℤ) - r₁) :
    rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hB' p F hF) =
      behrendFantechiVirtualClass hX hB q E hE := by
  refine behrendFantechiVirtualClass_smoothBase_of_isZero hX hB' hB p q π
    (fun P t ht => compositionRepresentableSmooth t π.left ht hπ) e E hE F hF _ ?_
    u x w m hm δ h₁ h₂ sq hw hd
  intro Z
  obtain ⟨e₀⟩ := dmStackDerivedPullback_single_iso Z.e.hom hX.1 Z.hM.1 A hA 0
  exact HodgeAtoms.isZero_dmStackDual_of_bundle Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) _ _
    (modulePullback_preserves_isFiniteLocallyFree (inducedEtaleRingedToposMorphism Z.e.hom hX.1 Z.hM.1) hA) e₀

end HodgeAtoms.Stack
