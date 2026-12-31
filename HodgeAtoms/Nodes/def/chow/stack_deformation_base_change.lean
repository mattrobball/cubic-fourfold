module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.extended_rees_scalar_comparison
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.extended_rees_parameter_rigidity
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.deformation_common_affine_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.rigid_affine_comparison_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Ideal.extendedReesAlgebra
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- A Cartesian change of the centre induces a parameter-preserving map of deformations, which is a
closed immersion into the pullback and identifies the deformation with its pullback for a flat test
map. Neither total space is assumed separated. -/
@[blueprint "stack_deformation_base_change_square"]
theorem stackDeformation_baseChange_square {K : Type u} [Field K]
    {W W₁ Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : IsTwoCartesian q.left w₁.left w.left p.left)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁) :
    ∃ m : StackOver.Hom D₁.total D.total,
      m.left.vcomp D.parameter = D₁.parameter ∧
      (let A := D₁.total.X.toSchPseudofunctor
       let f : A ⟶ Z.X.toSchPseudofunctor := m.left.vcomp D.projection.left
       let g : A ⟶ Z.X.toSchPseudofunctor := D₁.projection.left.vcomp p.left
       Nonempty (f ≅ g)) ∧
      (let P := StackOver.twoFibreProduct p D.projection
       ∃ e : StackOver.Hom D₁.total P,
         IsClosedImmersion e.left ∧
         (let A := D₁.total.X.toSchPseudofunctor
          let f : A ⟶ Z₁.X.toSchPseudofunctor :=
            e.left.vcomp (StackOver.twoFibreProductFst p D.projection).left
          let g : A ⟶ Z₁.X.toSchPseudofunctor := D₁.projection.left
          Nonempty (f ≅ g)) ∧
         e.left.vcomp (StackOver.twoFibreProductSnd p D.projection).left = m.left) ∧
      (IsFlatMorphismDMStacks p.left →
        IsTwoCartesian m.left D₁.projection.left D.projection.left p.left) := by
  obtain ⟨R, S, rR, rS, alg, I, s, v, hv, het, hsur, hflat, i, j, hi, hj, ha, hc⟩ :=
    deformation_commonAffineChart p q sq D D₁ hZ hZ₁
  let J := I.map (algebraMap R S)
  let P := StackOver.twoFibreProduct p D.projection
  let fst : StackOver.Hom P Z₁ := StackOver.twoFibreProductFst p D.projection
  let snd : StackOver.Hom P D.total := StackOver.twoFibreProductSnd p D.projection
  -- On the source chart the parameter is regular, even when S has zero divisors.
  have hreg : Function.Injective (fun z : J.extendedReesAlgebra => tInv J * z) := by
    intro x y h
    have he := congrArg J.extendedReesAlgebra.val h
    simp only [map_mul, Subalgebra.val_apply, coe_tInv] at he
    exact Subtype.ext ((LaurentPolynomial.isUnit_T (-1)).mul_left_cancel he)
  obtain ⟨f, hf, honto, hinj⟩ := extendedRees_scalarComparison I S
  obtain ⟨e, he, ht, ⟨e₁⟩, heq⟩ :=
    rigidAffineComparison_descent D₁.projection fst D₁.parameter
      (snd.left.vcomp D.parameter) s v hv het hsur (tInv J) (1 ⊗ₜ[R] tInv I)
      i j hi hj ha hc hreg (fun _ _ _ g h => extendedRees_parameterRigidity I g h) f hf honto
  let m : StackOver.Hom D₁.total D.total :=
    show D₁.total.toOver ⟶ D.total.toOver from e ≫ snd
  have hprod : IsTwoCartesian snd.left fst.left D.projection.left p.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian p.left D.projection.left)
  refine ⟨m, ?_, ?_, ⟨e, he, ⟨e₁⟩, rfl⟩, ?_⟩
  · exact (Category.assoc (obj := StackInGroupoids.{u}) (W := D₁.total.X)
      (X := P.X) (Y := D.total.X) e.left snd.left D.parameter).trans ht
  · obtain ⟨comm⟩ := hprod.twoCell
    let a : D₁.total.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := e.left
    let b : P.X.toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor := snd.left
    let c : P.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor := fst.left
    let d : D.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := D.projection.left
    let r : Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := p.left
    exact ⟨(α_ a b d) ≪≫ Bicategory.whiskerLeftIso a comm ≪≫
      (α_ a c r).symm ≪≫ Bicategory.whiskerRightIso e₁ r⟩
  · intro hp
    exact isTwoCartesian_paste_left hprod (heq (hinj (hflat hp)))
      (Over.comp_left (a := D₁.total.toOver) (b := P.toOver) (c := D.total.toOver) e snd)
      (Category.id_comp (obj := StackInGroupoids.{u}) p.left).symm

/-- The map of deformations for a Cartesian change of the centre is proper if the
test map is proper, and identifies the deformation with its pullback for a flat test map. -/
@[blueprint "stack_deformation_base_change"]
theorem stackDeformation_baseChange {K : Type u} [Field K]
    {W W₁ Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    (sq : IsTwoCartesian q.left w₁.left w.left p.left)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total) :
    ∃ m : StackOver.Hom D₁.total D.total,
      m.left.vcomp D.parameter = D₁.parameter ∧
      (let A := D₁.total.X.toSchPseudofunctor
       let f : A ⟶ Z.X.toSchPseudofunctor := m.left.vcomp D.projection.left
       let g : A ⟶ Z.X.toSchPseudofunctor := D₁.projection.left.vcomp p.left
       Nonempty (f ≅ g)) ∧
      (let P := StackOver.twoFibreProduct p D.projection
       ∃ e : StackOver.Hom D₁.total P,
         IsClosedImmersion e.left ∧
         (let A := D₁.total.X.toSchPseudofunctor
          let f : A ⟶ Z₁.X.toSchPseudofunctor :=
            e.left.vcomp (StackOver.twoFibreProductFst p D.projection).left
          let g : A ⟶ Z₁.X.toSchPseudofunctor := D₁.projection.left
          Nonempty (f ≅ g)) ∧
         (let A := D₁.total.X.toSchPseudofunctor
          let f : A ⟶ D.total.X.toSchPseudofunctor :=
            e.left.vcomp (StackOver.twoFibreProductSnd p D.projection).left
          let g : A ⟶ D.total.X.toSchPseudofunctor := m.left
          Nonempty (f ≅ g))) ∧
      (IsProperMorphismDMStacks hZ₁ hZ p → IsProperMorphismDMStacks hD₁ hD m) ∧
      (IsFlatMorphismDMStacks p.left →
        IsTwoCartesian m.left D₁.projection.left D.projection.left p.left)  := by
  obtain ⟨m, hpar, hiso, ⟨e, he, ⟨e₁⟩, hm⟩, hflat⟩ :=
    stackDeformation_baseChange_square p q sq D D₁ hZ hZ₁
  refine ⟨m, hpar, hiso, ⟨e, he, ⟨e₁⟩, ⟨eqToIso hm⟩⟩, ?_, hflat⟩
  intro hp
  let P := StackOver.twoFibreProduct p D.projection
  let snd : StackOver.Hom P D.total := StackOver.twoFibreProductSnd p D.projection
  have hm' : m = (show D₁.total.toOver ⟶ D.total.toOver from e ≫ snd) :=
    CategoryTheory.Over.OverMorphism.ext hm.symm
  rw [hm']
  have hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hD hZ hZ₁ D.projection p
  have hsnd : IsProperMorphismDMStacks hP hD snd :=
    pullback_proper p D.projection hZ₁ hZ hD hp
  have heproper : IsProperStack e.left := by
    apply (IsProperStack.iff_representable _).mpr
    obtain ⟨hX, hY, htest⟩ := (isRepresentableWith_iff _).mp
      ((isClosedImmersion_iff_isRepresentableWith _).mp he)
    refine (isRepresentableWith_iff _).mpr ⟨hX, hY, ?_⟩
    intro T t
    obtain ⟨M, hM⟩ := htest T t
    have hid : IsProperHom (yoneda.map (𝟙 T)) :=
      (scheme_agreement (𝟙 T)).2.2.2.2.2.2.2.2.mpr inferInstance
    have hcomp : M.toBase ≫ yoneda.map (𝟙 T) = M.toBase :=
      (congrArg (fun k : yoneda.obj T ⟶ yoneda.obj T => M.toBase ≫ k)
        (yoneda.map_id T)).trans (Category.comp_id M.toBase)
    have hproper := isProperHom_comp_closedImmersion M.toBase (yoneda.map (𝟙 T))
      M.isAlgebraicSpace (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T) hM hid
    exact ⟨M, (congrArg (fun k : M.space ⟶ yoneda.obj T => IsProperHom k) hcomp).mp hproper⟩
  exact dmStackProperComposition hD₁ hP hD e snd
    (representableProperDM_morphism hD₁ hP e heproper) hsnd

end HodgeAtoms.Stack
