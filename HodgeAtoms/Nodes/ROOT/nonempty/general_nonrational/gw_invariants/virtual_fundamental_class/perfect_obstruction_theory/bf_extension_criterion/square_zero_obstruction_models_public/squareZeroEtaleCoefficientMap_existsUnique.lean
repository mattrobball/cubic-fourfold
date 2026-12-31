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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringedIsoOfEq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingle_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.homologyMap_isIso_of_preservesIsLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

@[expose] public noncomputable section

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

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]










end

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap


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




end TopDegreePullback


set_option maxHeartbeats 1800000 in
/-- For a commutative square of square-zero thickenings, the unique morphism
between the quotient-ring conormal modules whose induced degree-minus-one map
makes the pulled-back source cotangent projection, followed by the derived
single-object pullback comparison, equal the ringed-topos cotangent base-change
map followed by the target cotangent projection. -/
theorem squareZeroEtaleCoefficientMap_existsUnique
    {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))] :
    let Ji := cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)
    let Jj := cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap j)
    let V := DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing U)) (-1)
    let sa := schemeMapToEtaleRingedTopos a
    let F := Sheaf.ringedToposTotalLeftPullback _ _ sa
    let G := Sheaf.modulePullback.{u + 1} _ _ sa
    let Li := dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')
    let Lj := dmEtaleCotangentComplex (schemeStackMap j) (SchemeDM U) (SchemeDM U')
    let qi := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Li ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i) (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app Ji
    let qj := (DerivedCategory.TStructure.t.truncGEπ (-1)).app Lj ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap j) (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app Jj
    ∃! c : G.obj Ji ⟶ Jj,
      F.map qi ≫ ringedToposSinglePullbackComparison sa (-1) Ji ≫ V.map c =
      ringedToposCotangentBaseChange (schemeMapToEtaleRingedTopos i)
        (schemeMapToEtaleRingedTopos j) (schemeMapToEtaleRingedTopos b)
        (schemeMapToEtaleRingedTopos a) (squareZeroSchemeEtaleSquare_exists w).choose ≫ qj := by
  intro Ji Jj V sa F G Li Lj qi qj
  -- The t-structure on the source derived category and its truncation triangle.
  let t : Triangulated.TStructure
      (DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T))) :=
    DerivedCategory.TStructure.t
  let Tri := (t.triangleLTGE (-1)).obj Li
  have hTri := t.triangleLTGE_distinguished (-1) Li
  have h1 : t.IsLE Tri.obj₁ (-2) := t.isLE_truncLT_obj Li (-1) (-2)
  have h1' : t.IsLE Tri.obj₁ (-1) := t.isLE_of_le Tri.obj₁ (-2) (-1) (by omega)
  let e1 := cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
    (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2
  let e2 := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app Ji
  have h3 : t.IsLE Tri.obj₃ (-1) := t.isLE_of_iso (e1 ≪≫ asIso e2).symm (-1)
  have hLi : Li.IsLE (-1) := t.isLE₂ Tri hTri (-1) h1' h3
  -- Derived pullback `F` is triangulated and preserves `IsLE`, by its structures.
  have hS := Sheaf.ringedToposTotalLeftPullback_structures _ _ sa
  obtain ⟨hShift, hTriang⟩ := hS.1
  letI : F.CommShift ℤ := hShift
  letI : F.IsTriangulated := hTriang
  have hFK : (F.obj Li).IsLE (-1) := hS.2.1 (-1) Li hLi
  -- The projection `qi` is an isomorphism on degree `-1` homology.
  have hz (m : ℤ) (hm : (-2 : ℤ) < m) :
      IsZero ((DerivedCategory.homologyFunctor _ m).obj Tri.obj₁) :=
    (DerivedCategory.isLE_iff Tri.obj₁ (-2)).mp h1 m hm
  have hpmono : Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      ((t.truncGEπ (-1)).app Li)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff Tri hTri (-1)).mpr
      ((hz (-1) (by omega)).eq_of_src _ _)
  have hpepi : Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      ((t.truncGEπ (-1)).app Li)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff Tri hTri (-1) 0).mpr
      ((hz 0 (by omega)).eq_of_tgt _ _)
  have hpiso : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
      ((t.truncGEπ (-1)).app Li)) := isIso_of_mono_of_epi _
  have hqi_hom : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map qi) := by
    have hcomp : (DerivedCategory.homologyFunctor _ (-1)).map qi =
        (DerivedCategory.homologyFunctor _ (-1)).map ((t.truncGEπ (-1)).app Li) ≫
          (DerivedCategory.homologyFunctor _ (-1)).map (e1 ≪≫ asIso e2).hom := by
      have hqi : qi = (t.truncGEπ (-1)).app Li ≫ (e1 ≪≫ asIso e2).hom := rfl
      rw [hqi]
      exact Functor.map_comp _ _ _
    rw [hcomp]
    exact CategoryTheory.IsIso.comp_isIso' hpiso
      (CategoryTheory.Functor.map_isIso _ (e1 ≪≫ asIso e2).hom)
  -- Hence `F.map qi` is also an isomorphism on degree `-1` homology.
  have hVJi : ((DerivedCategory.singleFunctor _ (-1)).obj Ji).IsLE (-1) := by
    infer_instance
  have hzero : IsZero ((DerivedCategory.homologyFunctor _ ((-1 : ℤ) - 1)).obj
      ((DerivedCategory.singleFunctor _ (-1)).obj Ji)) :=
    DerivedCategory.isZero_of_isGE _ (-1) ((-1 : ℤ) - 1) (by omega)
  have hq' : Epi ((DerivedCategory.homologyFunctor _ ((-1 : ℤ) - 1)).map qi) :=
    hzero.epi _
  letI : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map (F.map qi)) :=
    homologyMap_isIso_of_preservesIsLE F (fun m K hK => hS.2.1 m K hK)
      Li _ (-1) hLi hVJi qi hq' hqi_hom
  -- Put `u = F.map qi ≫ comparison`, `H` the degree `-1` homology functor,
  -- `d` the right-hand side, and `β` the single-functor homology comparison.
  let u := F.map qi ≫ ringedToposSinglePullbackComparison sa (-1) Ji
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (EtaleRing U)) (-1)
  letI : IsIso (H.map (ringedToposSinglePullbackComparison sa (-1) Ji)) :=
    singlePullbackComparison_homology_isIso sa (-1) Ji
  letI : IsIso (H.map u) := by
    show IsIso (H.map (F.map qi ≫ ringedToposSinglePullbackComparison sa (-1) Ji))
    rw [Functor.map_comp]
    infer_instance
  let β := DerivedCategory.singleFunctorCompHomologyFunctorIso
    (SheafOfModules.{u + 1} (EtaleRing U)) (-1)
  let d := ringedToposCotangentBaseChange (schemeMapToEtaleRingedTopos i)
      (schemeMapToEtaleRingedTopos j) (schemeMapToEtaleRingedTopos b)
      (schemeMapToEtaleRingedTopos a) (squareZeroSchemeEtaleSquare_exists w).choose ≫ qj
  letI : IsIso (H.map u ≫ β.hom.app (G.obj Ji)) := by infer_instance
  let c : G.obj Ji ⟶ Jj :=
    CategoryTheory.inv (H.map u ≫ β.hom.app (G.obj Ji)) ≫ H.map d ≫ β.hom.app Jj
  -- Naturality of `β` computes the homology of `u ≫ V.map x` for any `x`.
  have key (x : G.obj Ji ⟶ Jj) : H.map (u ≫ V.map x) ≫ β.hom.app Jj =
      (H.map u ≫ β.hom.app (G.obj Ji)) ≫ x := by
    have hb := β.hom.naturality x
    change H.map (V.map x) ≫ β.hom.app Jj = β.hom.app (G.obj Ji) ≫ x at hb
    rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc]
  refine ⟨c, ?_, ?_⟩
  · change F.map qi ≫ ringedToposSinglePullbackComparison sa (-1) Ji ≫ V.map c = d
    rw [← Category.assoc]
    change u ≫ V.map c = d
    apply (homologyToSingle_bijective (F.obj Li) (-1) hFK Jj).injective
    show H.map (u ≫ V.map c) ≫ β.hom.app Jj = H.map d ≫ β.hom.app Jj
    rw [key c]
    show (H.map u ≫ β.hom.app (G.obj Ji)) ≫
        (CategoryTheory.inv (H.map u ≫ β.hom.app (G.obj Ji)) ≫ H.map d ≫ β.hom.app Jj) =
      H.map d ≫ β.hom.app Jj
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rfl
  · intro c' hc'
    have hc'' : u ≫ V.map c' = d := by
      show (F.map qi ≫ ringedToposSinglePullbackComparison sa (-1) Ji) ≫ V.map c' = d
      rw [Category.assoc]
      exact hc'
    have key' : (H.map u ≫ β.hom.app (G.obj Ji)) ≫ c' = H.map d ≫ β.hom.app Jj := by
      rw [← key c', hc'']
      rfl
    calc c' = CategoryTheory.inv (H.map u ≫ β.hom.app (G.obj Ji)) ≫
          ((H.map u ≫ β.hom.app (G.obj Ji)) ≫ c') := by
          rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = CategoryTheory.inv (H.map u ≫ β.hom.app (G.obj Ji)) ≫ H.map d ≫ β.hom.app Jj := by
          rw [key']
          rfl
      _ = c := rfl



section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
