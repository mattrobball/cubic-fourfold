module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.two_term_dual_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

attribute [local instance] derived_monoidal_structure
open CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal term relating two obstruction theories gives no first
dual cohomology on any marked slice when its tensor preserves positive degrees. -/
theorem markedSliceDualVanishing {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    {B B' : StackInGroupoids.{0}} {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    {q : StackInGroupoids.Hom X.X B} {p : StackInGroupoids.Hom X.X B'}
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B) q hX.1 hB)
    (G : RelativePerfectObstructionTheory (X := X.X) (Y := B') p hX.1 hB')
    (A : DerivedCategory (DifferentialStackModules X.X))
    (u : A ⟶ DerivedCategory.Q.obj E.resolution)
    (x : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj G.resolution)
    (w : DerivedCategory.Q.obj G.resolution ⟶ A⟦(1 : ℤ)⟧)
    (ht : Triangle.mk u x w ∈ distTriang _)
    (hA : ∀ N : DerivedCategory (DifferentialStackModules X.X), N.IsGE 1 → (A ⊗ N).IsGE 1)
    (Z : MarkedConeSlice X) : IsZero ((hOne(Z)).obj ((dx(Z,hX)).obj (op A))) := by
  let R := structureSheafCommRing X.X.toSchPseudofunctor
  let S := structureSheafCommRing (sl(Z)).X.toSchPseudofunctor
  let T := ringF(Z)
  let a := inducedEtaleRingedToposMorphism Z.e.hom hX.1 Z.hM.1
  let b := topos(Z)
  let L := Sheaf.ringedToposTotalLeftPullback R S a
  let M := Sheaf.ringedToposTotalLeftPullback S T b
  let F := L ⋙ M
  let := derived_symmetric_monoidal_tensor R
  let := derived_symmetric_monoidal_tensor S
  let := derived_symmetric_monoidal_tensor T
  let := derivedSheafMonoidalClosedData T
  let _ : L.Braided := Sheaf.pullback_symmetric_monoidal R S a
  let _ : M.Braided := Sheaf.pullback_symmetric_monoidal S T b
  obtain ⟨⟨cL, tL⟩, hL, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures R S a
  obtain ⟨⟨cM, tM⟩, hM, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures S T b
  let _ : L.CommShift ℤ := cL
  let _ : M.CommShift ℤ := cM
  have : L.IsTriangulated := tL
  have : M.IsTriangulated := tM
  let _ : F.CommShift ℤ := inferInstanceAs ((L ⋙ M).CommShift ℤ)
  have : F.IsTriangulated := inferInstanceAs (L ⋙ M).IsTriangulated
  have hF : ∀ P, DerivedCategory.IsLE P 0 → (F.obj P).IsLE 0 :=
    fun P hP => hM 0 _ (hL 0 P hP)
  change IsZero ((hOne(Z)).obj ((du(Z)).obj (op ((dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1).obj A))))
  rw [DmStackDualComplex_obj, dmStackDerivedPullback_eq]
  refine twoTermDualFiberVanishing R F hF E.resolution G.resolution ?_ ?_ ?_ ?_ u x w ht hA
  · rintro i (hi | hi)
    · exact (CochainComplex.isStrictlyGE_iff _ _).mp E.boundedBelow i hi
    · exact (CochainComplex.isStrictlyLE_iff _ _).mp E.boundedAbove i hi
  · intro i hi hi'
    rcases show i = -1 ∨ i = 0 by omega with rfl | rfl
    · exact E.finiteLocallyFreeMinusOne
    · exact E.finiteLocallyFreeZero
  · rintro i (hi | hi)
    · exact (CochainComplex.isStrictlyGE_iff _ _).mp G.boundedBelow i hi
    · exact (CochainComplex.isStrictlyLE_iff _ _).mp G.boundedAbove i hi
  · intro i hi hi'
    rcases show i = -1 ∨ i = 0 by omega with rfl | rfl
    · exact G.finiteLocallyFreeMinusOne
    · exact G.finiteLocallyFreeZero

end HodgeAtoms.Stack
