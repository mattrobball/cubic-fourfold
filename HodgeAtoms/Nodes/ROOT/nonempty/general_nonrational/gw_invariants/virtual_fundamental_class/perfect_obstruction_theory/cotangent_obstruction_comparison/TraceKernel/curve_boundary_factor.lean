module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_second_factor

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

/-- Cancel a comparison isomorphism against its naturality square,
placing the boundary sign on the coefficient map. -/
theorem traceKernel_cancel_signed_factor
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (S T : C ⥤ D) [S.Additive] {U V I J : C} (e : U ≅ V) (l : I ⟶ J)
    {A B P Q R : D} (a : A ≅ B) (m : A ⟶ T.obj U) (n : B ⟶ T.obj V)
    (x : B ⟶ P) (y : P ⟶ Q) (z : Q ⟶ R) (w : R ⟶ S.obj I) (δ : T.obj U ⟶ S.obj J)
    (he : a.hom ≫ n = m ≫ T.map e.hom)
    (h : a.hom ≫ x ≫ y ≫ z ≫ w ≫ S.map l = -(m ≫ δ)) :
    x ≫ y ≫ z ≫ w ≫ S.map (-l) = n ≫ T.map e.inv ≫ δ := by
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc _ n, he, Category.assoc, ← Category.assoc (T.map e.hom),
    ← T.map_comp, e.hom_inv_id, T.map_id, Category.id_comp]
  simp only [Functor.map_neg, Preadditive.comp_neg, h, neg_neg]

/-- In the second factor of the trace, the negative coefficient comparison
cancels the boundary sign and transports along the given two-cell. -/
theorem traceKernel_curve_boundary_factor {Y X : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    {f g : StackInGroupoids.Hom X Y} (a : (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from f) ≅ g)
    (Ω : Modules Y) {I J : Modules X} (l : I ⟶ J) (i : ℤ) :
    let D := (DerivedCategory.singleFunctor (Modules Y) 0).obj Ω
    let S := DerivedCategory.singleFunctor (Modules X) i
    let T := DerivedCategory.singleFunctor (Modules X) 0
    let e := (etaleModuleTwoIso a hY hX).app Ω
    let m := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hX) 0 Ω
    let m' := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hY hX) 0 Ω
    ∀ {P Q R : Der X} (x : (dmStackDerivedPullback g hY hX).obj D ⟶ P)
      (y : P ⟶ Q) (z : Q ⟶ R) (w : R ⟶ S.obj I)
      (δ : T.obj (dmModulePullbackObj hY hX f Ω) ⟶ S.obj J),
      (dmEtaleDerivedTwoMorphism hY hX a).hom.app D ≫ x ≫ y ≫ z ≫ w ≫ S.map l = -(m ≫ δ) →
      x ≫ y ≫ z ≫ w ≫ S.map (-l) = m' ≫ T.map e.inv ≫ δ := by
  intro D S T e m m' P Q R x y z w δ h
  exact traceKernel_cancel_signed_factor S T e l ((dmEtaleDerivedTwoMorphism hY hX a).app D)
    m m' x y z w δ (dmTraceKernel_singleTwoAtDegree hY hX a 0 Ω) h

end HodgeAtoms.Stack
