module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.adjunction_twist_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.UniformSpace.Basic
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

/-- Twisted evaluation for a morphism of ringed topoi: the module pullback of the direct image
of `V ⊗ L^{⊗ N}`, tensored with the dual of `L^{⊗ N}`, maps to `V` by the counit and
evaluation. -/
@[blueprint "curve_twist_evaluation"]
def curveTwistEvaluation
    {C D : Type w} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    (L V : SheafOfModules.{w} (ringCatSheaf S)) (N : ℕ) :
    (Sheaf.modulePullback R S φ).obj
        ((Sheaf.moduleDirectImage φ).obj (V ⊗ TauCeti.tensorPow L N)) ⊗
          (TauCeti.tensorPow L N).dual ⟶ V :=
  HodgeAtoms.adjunctionTwistEvaluation (Sheaf.modulePullbackDirectImageAdjunction R S φ)
    V (TauCeti.tensorPow L N)

/-- A tensor power of an invertible sheaf of modules is invertible. -/
theorem curveTwistPowerInvertible
    {D : Type w} [Category D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w}] [HasPullbacks D]
    [HasSheafify K AddCommGrpCat.{w}] [HasBinaryProducts D]
    {S : Sheaf K CommRingCat.{w}} (L : SheafOfModules.{w} (ringCatSheaf S))
    [TauCeti.SheafOfModules.IsInvertible.{w} L] (N : ℕ) :
    TauCeti.SheafOfModules.IsInvertible.{w} (TauCeti.tensorPow L N) := by
  induction N with
  | zero =>
      rw [TauCeti.tensorPow_zero, TauCeti.SheafOfModules.tensorUnit_eq]
      exact TauCeti.SheafOfModules.IsInvertible.of_iso
        (TauCeti.SheafOfModules.freePUnitIsoUnit (ringCatSheaf S))
  | succ n ih =>
      have := ih
      rw [TauCeti.tensorPow_succ]
      have e : TauCeti.SheafOfModules.tensorProduct S L
            (TauCeti.tensorPow L n) ≅ L ⊗ TauCeti.tensorPow L n :=
        TauCeti.SheafOfModules.tensorProductIso S L (TauCeti.tensorPow L n) ≪≫
          (_root_.SheafOfModules.tensorUnderlyingIso L (TauCeti.tensorPow L n)).symm
      have : TauCeti.SheafOfModules.IsInvertible.{w}
          (TauCeti.SheafOfModules.tensorProduct S L
            (TauCeti.tensorPow L n)) :=
        TauCeti.SheafOfModules.IsInvertible.tensorProduct
      exact TauCeti.SheafOfModules.IsInvertible.of_iso e

/-- If `P = L^{⊗N}` is invertible and the counit of the module pullback-direct image
adjunction at `V ⊗ P` is an epimorphism, then the twisted evaluation is an
epimorphism. -/
theorem curveTwistEvaluation_epi_of_counit_epi
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}] [HasPullbacks D]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    (L V : SheafOfModules.{w} (ringCatSheaf S)) (N : ℕ)
    [TauCeti.SheafOfModules.IsInvertible.{w} (TauCeti.tensorPow L N)]
    [Epi ((Sheaf.modulePullbackDirectImageAdjunction R S φ).counit.app
      (V ⊗ TauCeti.tensorPow L N))] :
    Epi (curveTwistEvaluation φ L V N) := by
  haveI : IsIso ((ihom.ev (TauCeti.tensorPow L N)).app
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))) := by
    rw [TauCeti.SheafOfModules.tensorUnit_eq]
    infer_instance
  exact HodgeAtoms.adjunctionTwistEvaluation_epi_of_counit_epi _ V _

end HodgeAtoms.Stack
