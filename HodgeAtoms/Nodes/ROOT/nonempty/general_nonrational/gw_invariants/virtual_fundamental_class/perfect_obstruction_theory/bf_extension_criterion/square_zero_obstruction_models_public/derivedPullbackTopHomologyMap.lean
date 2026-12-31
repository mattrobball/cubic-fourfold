module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.homologyMap_isIso_of_preservesIsLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u







namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap










section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]









end





section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B P : Sheaf τ CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]



end

section

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end




section DerivedDifference

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end DerivedDifference

section TopDegreePullback

universe w

open CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option maxHeartbeats 1000000 in
/-- The canonical comparison from top homology after total derived pullback to
the ordinary pullback of top homology. -/
def derivedPullbackTopHomologyMap
    (f : Sheaf.RingedToposMorphism A B)
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))) (n : ℤ)
    (hL : L.IsLE n) (hF : ((ringedToposTotalLeftPullback A B f).obj L).IsLE n) :
    (DerivedCategory.homologyFunctor _ n).obj ((ringedToposTotalLeftPullback A B f).obj L) ⟶
      (modulePullback A B f).obj ((DerivedCategory.homologyFunctor _ n).obj L) :=
  let V := (DerivedCategory.homologyFunctor _ n).obj L
  let q := (homologyToSingleAddEquiv L n hL V).symm (𝟙 V)
  let F := ringedToposTotalLeftPullback A B f
  homologyToSingleAddEquiv (F.obj L) n hF ((modulePullback A B f).obj V)
    (F.map q ≫ ringedToposSinglePullbackComparison f n V)

/-- Right t-exactness of derived pullback, and its canonical comparison in
top degree. The ordinary module pullback preserves cokernels. -/
theorem derivedPullbackTopHomology_isIso
    (f : Sheaf.RingedToposMorphism A B)
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))) (n : ℤ)
    (hL : L.IsLE n) :
    ∃ hF : ((ringedToposTotalLeftPullback A B f).obj L).IsLE n,
      IsIso (derivedPullbackTopHomologyMap f L n hL hF) := by
  have hS := Sheaf.ringedToposTotalLeftPullback_structures A B f
  obtain ⟨hShift, hTri⟩ := hS.1
  let F := ringedToposTotalLeftPullback A B f
  letI : F.CommShift ℤ := hShift
  letI : F.IsTriangulated := hTri
  have hF : (F.obj L).IsLE n := hS.2.1 n L hL
  refine ⟨hF, ?_⟩
  let V := (DerivedCategory.homologyFunctor _ n).obj L
  let q := (homologyToSingleAddEquiv L n hL V).symm (𝟙 V)
  have hq : (DerivedCategory.homologyFunctor _ n).map q ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V = 𝟙 V :=
    (homologyToSingleAddEquiv L n hL V).apply_symm_apply (𝟙 V)
  have hqi : IsIso ((DerivedCategory.homologyFunctor _ n).map q) := by
    have : IsIso ((DerivedCategory.homologyFunctor _ n).map q ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V) := by
      rw [hq]; infer_instance
    exact IsIso.of_isIso_comp_right _
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app V)
  have hM : ((DerivedCategory.singleFunctor _ n).obj V).IsLE n := by
    infer_instance
  have hq' : Epi ((DerivedCategory.homologyFunctor _ (n - 1)).map q) := by
    have hzero : IsZero ((DerivedCategory.homologyFunctor _ (n - 1)).obj
        ((DerivedCategory.singleFunctor _ n).obj V)) :=
      DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor _ n).obj V) n (n - 1) (by omega)
    exact hzero.epi _
  have h1 := homologyMap_isIso_of_preservesIsLE F (fun m K hK => hS.2.1 m K hK)
    L ((DerivedCategory.singleFunctor _ n).obj V) n hL hM q hq' hqi
  have h2 := singlePullbackComparison_homology_isIso f n V
  change IsIso ((DerivedCategory.homologyFunctor _ n).map
      (F.map q ≫ ringedToposSinglePullbackComparison f n V) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).hom.app _)
  rw [Functor.map_comp]
  infer_instance

/-- The canonical isomorphism identifying top cohomology of a derived
pullback with ordinary pullback of top cohomology. -/
def derivedPullbackTopHomologyIso
    (f : Sheaf.RingedToposMorphism A B)
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))) (n : ℤ)
    (hL : L.IsLE n) :
    (DerivedCategory.homologyFunctor _ n).obj ((ringedToposTotalLeftPullback A B f).obj L) ≅
      (modulePullback A B f).obj ((DerivedCategory.homologyFunctor _ n).obj L) := by
  let h := derivedPullbackTopHomology_isIso f L n hL
  letI := h.choose_spec
  exact asIso (derivedPullbackTopHomologyMap f L n hL h.choose)

end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
