module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512




set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Test quasi-coherence after the localization comparison from the named small-Hom derived
category to the target of `etaleDerivedModuleEquivalence`, then the inverse module comparison. -/
def IsDmSmallQcoh {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X)) : Prop :=
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := DifferentialStackModules X
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  let small : HasDerivedCategory.{u + 1} A :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
  let toSmall :
      @DerivedCategory.{u + 1} A _ _ (HodgeAtoms.Stack.smallEtaleHasDerivedCategory X) ≌
        @DerivedCategory.{u + 1} A _ _ small :=
    Localization.uniq
      (@DerivedCategory.Q A _ _ (HodgeAtoms.Stack.smallEtaleHasDerivedCategory X))
      (@DerivedCategory.Q A _ _ small)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  let toEtale := toSmall.functor ⋙ (etaleDerivedModuleEquivalence X hX).inverse
  (dmStackQcohDerivedCategory X hX).1.D_qc (toEtale.obj K)

/-- Ordinary and derived projection-formula data for the induced morphism of small étale
ringed topoi of `π : U ⟶ M`, with direct images of the structure sheaf identified with `A`
and `A[0]`, respectively. -/
structure StackProjectionFormulaData {U M : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (A : DifferentialStackModules M) where
  /-- Identification `π_* 𝒪_U ≅ A` as sheaves of modules. -/
  moduleDirectImageUnitIso :
    let φ := inducedEtaleRingedToposMorphism π hM hU
    (Sheaf.moduleDirectImage φ).obj
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ≅ A
  /-- Identification `Rπ_* 𝟙_U ≅ A[0]` in `D(M)`. -/
  derivedDirectImageUnitIso :
    let φ := inducedEtaleRingedToposMorphism π hM hU
    (unboundedTotalDirectImage φ).obj
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules U))) ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A
  /-- For every `K ∈ D_qc(M)`, the canonical derived projection morphism
  `Rπ_* 𝒪_U ⊗^L K ⟶ Rπ_* (𝒪_U ⊗^L Lπ^* K)` is an isomorphism. -/
  derivedProjection_isIso :
    let φ := inducedEtaleRingedToposMorphism π hM hU
    let RM := structureSheafCommRing M.toSchPseudofunctor
    let RU := structureSheafCommRing U.toSchPseudofunctor
    ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules M)),
      IsDmSmallQcoh hM K →
      IsIso ((Sheaf.canonicalProjectionMorphism RM RU φ).1
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules U))) K)
  /-- Underived natural projection isomorphism `π_* (π^* H) ≅ A ⊗_{𝒪_M} H` for quasi-coherent
  `𝒪_M`-modules `H`. -/
  moduleProjectionIso :
    let φ := inducedEtaleRingedToposMorphism π hM hU
    ∀ (H : DifferentialStackModules M),
      (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))) H →
      ((Sheaf.moduleDirectImage φ).obj ((dmModulePullback π hM hU).obj H) ≅ A ⊗ H)
  /-- Naturality of the underived projection isomorphism for morphisms of quasi-coherent modules. -/
  moduleProjectionIso_natural :
    let φ := inducedEtaleRingedToposMorphism π hM hU
    ∀ {H₁ H₂ : DifferentialStackModules M}
      (h₁ : (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))) H₁)
      (h₂ : (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))) H₂)
      (f : H₁ ⟶ H₂),
      (Sheaf.moduleDirectImage φ).map ((dmModulePullback π hM hU).map f) ≫
          (moduleProjectionIso H₂ h₂).hom =
        (moduleProjectionIso H₁ h₁).hom ≫ (𝟙 A ⊗ₘ f)

/-- From `StackProjectionFormulaData π hM hU A`, the derived projection-formula isomorphism
`Rπ_* Lπ^* K ≅ K ⊗^L A` for `K ∈ D_qc(M)`. -/
@[no_expose] def StackProjectionFormulaData.derivedProjectionIso {U M : StackInGroupoids.{u}}
    {π : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {A : DifferentialStackModules M}
    (pf : StackProjectionFormulaData π hM hU A)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules M))
    (hK : IsDmSmallQcoh hM K) :
    let φ := inducedEtaleRingedToposMorphism π hM hU
    (unboundedTotalDirectImage φ).obj ((dmStackDerivedPullback π hM hU).obj K) ≅
      K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A :=
  let φ := inducedEtaleRingedToposMorphism π hM hU
  let unitU := 𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules U))
  let Rφ := unboundedTotalDirectImage φ
  let Lφ := dmStackDerivedPullback π hM hU
  let eProj := @asIso _ _ _ _ _ (pf.derivedProjection_isIso K hK)
  let e₁ : Rφ.obj (Lφ.obj K) ≅ Rφ.obj (unitU ⊗ Lφ.obj K) :=
    Rφ.mapIso (λ_ (Lφ.obj K)).symm
  let e₂ : Rφ.obj unitU ⊗ K ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A ⊗ K :=
    tensorIso pf.derivedDirectImageUnitIso (Iso.refl K)
  let e₃ : (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A ⊗ K ≅
      K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A :=
    β_ ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A) K
  e₁ ≪≫ eProj.symm ≪≫ e₂ ≪≫ e₃









end HodgeAtoms
