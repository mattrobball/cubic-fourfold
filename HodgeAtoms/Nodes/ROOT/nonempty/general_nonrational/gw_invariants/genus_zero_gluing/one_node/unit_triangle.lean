module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.single_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.biprod_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "Pull(" f "," hS "," hX ")" =>
  Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism f hS hX)
local notation "Single[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

private theorem transport_unit {C : Type*} [Category* C] {A B A' B' S E : C} {u : A ⟶ B} {e : B ⟶ S}
    {e' : S ⟶ B} {s : A ⟶ S} (he : u ≫ e = s) (hee : e ≫ e' = 𝟙 B) {i : A ⟶ A'} {u' : A' ⟶ B'}
    {r : B ⟶ B'} (h : i ≫ u' = u ≫ r) {q : B' ⟶ E} : s ≫ e' ≫ r ≫ q = i ≫ u' ≫ q := by
  rw [← he, Category.assoc, reassoc_of% hee, reassoc_of% h]

/-- The derived pullback of a vector bundle in degree zero is a vector bundle in degree zero. -/
theorem isBundleComplex_pullback {U Y : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (F : StackInGroupoids.Hom U Y) {Z : D[Y]} (hZ : IsBundleComplex Z) :
    IsBundleComplex ((dmStackDerivedPullback F hY hU).obj Z) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hZ
  have := singlePullbackIsIsoOfFiniteLocallyFree Ret[Y] Ret[U]
    (inducedEtaleRingedToposMorphism F hY hU) T hT
  exact ⟨(Sheaf.modulePullback Ret[Y] Ret[U] (inducedEtaleRingedToposMorphism F hY hU)).obj T,
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism F hY hU) hT,
    ⟨(dmStackDerivedPullback F hY hU).mapIso e ≪≫
      asIso (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hU) 0 T)⟩⟩

/-- Restriction of a vector bundle in degree zero to a closed piece is the unit of sheaves of modules. -/
theorem exists_pieceUnit_single {U P Y : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) (hl : HodgeAtoms.Stack.IsClosedImmersion l)
    {G : StackInGroupoids.Hom P Y} (ν : Cell(P, Y; l.vcomp F, G)) (Z : D[Y])
    (N : DifferentialStackModules U)
    (hN : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[U]) N)
    (i : Single[U].obj N ≅ (dmStackDerivedPullback F hY hU).obj Z) :
    ∃ j : Single[U].obj ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).obj
          ((Sheaf.modulePullback Ret[U] Ret[P] (inducedEtaleRingedToposMorphism l hU hP)).obj N)) ≅
        (R*(l,hU,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z),
      Single[U].map (Pull(l,hU,hP).unit.app N) ≫ j.hom = i.hom ≫ pieceUnit hU hP hY F l ν Z := by
  obtain ⟨e, he⟩ := exists_single_unit hU hP l hl N hN
  have h := (adj(l,hU,hP)).unit.naturality i.hom
  refine ⟨e.symm ≪≫ (dmStackDerivedPullback l hU hP ⋙ R*(l,hU,hP)).mapIso i ≪≫
    (R*(l,hU,hP)).mapIso ((dmDerivedPullbackCompIso F l hY hU hP).symm.app Z ≪≫
      (dmEtaleDerivedTwoMorphism hY hP ν).app Z), ?_⟩
  rw [pieceUnit_eq, Adjunction.homEquiv_unit]
  exact transport_unit he e.hom_inv_id h

/-- **The triangle of a stack with two closed pieces.** Let `U` consist of two closed pieces `L` and `R`
meeting in `Z`, and let `F` be a map from `U` to `Y`. For a vector bundle `E` on `Y`, restriction of
`F^* E` to the two pieces and the difference of any two maps that carry these restrictions to the
restriction to `Z` form a distinguished triangle. -/
theorem exists_unit_triangle {U L R S Y : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom L U) (r : StackInGroupoids.Hom R U) (z : StackInGroupoids.Hom S U)
    (hl : HodgeAtoms.Stack.IsClosedImmersion l) (hr : HodgeAtoms.Stack.IsClosedImmersion r)
    (hz : HodgeAtoms.Stack.IsClosedImmersion z) (hg : FunctionsGlue hU hL hR hS l r z)
    {FL : StackInGroupoids.Hom L Y} {FR : StackInGroupoids.Hom R Y} {v : StackInGroupoids.Hom S Y}
    (εL : Cell(L, Y; l.vcomp F, FL)) (εR : Cell(R, Y; r.vcomp F, FR)) (θ : Cell(S, Y; z.vcomp F, v))
    {Z : D[Y]} (hZ : IsBundleComplex Z)
    (ζL : (R*(l,hU,hL)).obj ((dmStackDerivedPullback FL hY hL).obj Z) ⟶
      (R*(z,hU,hS)).obj ((dmStackDerivedPullback v hY hS).obj Z))
    (ζR : (R*(r,hU,hR)).obj ((dmStackDerivedPullback FR hY hR).obj Z) ⟶
      (R*(z,hU,hS)).obj ((dmStackDerivedPullback v hY hS).obj Z))
    (hζL : pieceUnit hU hL hY F l εL Z ≫ ζL = pieceUnit hU hS hY F z θ Z)
    (hζR : pieceUnit hU hR hY F r εR Z ≫ ζR = pieceUnit hU hS hY F z θ Z) :
    ∃ δ, Triangle.mk (biprod.lift (pieceUnit hU hL hY F l εL Z) (pieceUnit hU hR hY F r εR Z))
      (biprod.desc ζL (-ζR)) δ ∈ distTriang _ := by
  obtain ⟨N, hN, ⟨i⟩⟩ := isBundleComplex_pullback hU hY F hZ
  obtain ⟨_, _, f, g, hf, hg', w, hw⟩ := exists_unit_shortExact hU hL hR hS l r z hl hr hz hg N hN
  obtain ⟨jL, hjL⟩ := exists_pieceUnit_single hU hL hY F l hl εL Z N hN i.symm
  obtain ⟨jR, hjR⟩ := exists_pieceUnit_single hU hR hY F r hr εR Z N hN i.symm
  obtain ⟨jZ, hjZ⟩ := exists_pieceUnit_single hU hS hY F z hz θ Z N hN i.symm
  exact exists_glued_difference_triangle Single[U] hf hg' ⟨_, hw.singleTriangle_distinguished⟩ i.symm jL jR jZ
    ζL ζR hjL hjR hjZ hζL hζR

end HodgeAtoms.Stack
