module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDeriv
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms


local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))












/-- Derived tensor on the Zariski derived category of a scheme, from
`derived_monoidal_structure`. -/
@[instance_reducible]
noncomputable def schemeDerivedMonoidal (S : Scheme.{u}) :
    MonoidalCategory (DerivedCategory S.Modules) :=
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
    HasDerivedCategory.standard _
  derived_monoidal_structure S.sheaf


/-- Derived internal Hom on the Zariski derived category of a scheme. -/
@[instance_reducible]
noncomputable def schemeDerivedClosed (S : Scheme.{0}) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    MonoidalClosed (DerivedCategory S.Modules) :=
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
    HasDerivedCategory.standard _
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  derivedSheafMonoidalClosedData S.sheaf



set_option synthInstance.maxSize 512 in
/-- The tensorator of the localization restricted to flat-term K-flat complexes. -/
noncomputable def schemeDerivedFlatTensorIso (X : Scheme.{u})
    (K M : CochainComplex X.Modules ℤ) :
    letI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat.{u} X.sheaf (K.X i)) →
    (hM : M.IsKFlat ∧ ∀ i, _root_.Flat.{u} X.sheaf (M.X i)) →
    (DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj M ≅
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj K M)) :=
  letI : HasDerivedCategory.{u + 1} (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
    HasDerivedCategory.standard _
  ringedSiteDerivedFlatTensorIso.{u, u + 1} X.sheaf K M


/-- The localization's unit is represented by the complex of the structure sheaf
in degree zero. -/
noncomputable def schemeDerivedTensorUnitIso (X : Scheme.{u}) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    𝟙_ (DerivedCategory X.Modules) ≅ derivedStructureSheaf X :=
  (DerivedCategory.quotientCompQhIso X.Modules).app
    (HomologicalComplex.tensorUnit X.Modules (ComplexShape.up ℤ))


/-- The oplax structure on the native derived scheme-module pullback. -/
@[instance_reducible]
noncomputable def schemeDerivedPullbackOplax {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalCategory (DerivedCategory Y.Modules) := schemeDerivedMonoidal Y
    (L[f]).OplaxMonoidal :=
  (schemeDerivedPullbackOplaxMonoidal f).choose




/-- The Zariski form of the perfect-dual comparison: specialize
`monoidalInternalDualComparison` to derived pullback, then identify both units with
the degree-zero structure sheaves. -/
noncomputable def schemeDerivedPullbackDualComparison
    {S' S : Scheme.{0}} (g : S' ⟶ S) (P : DerivedCategory S.Modules) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    (∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B)) →
    IsIso (Functor.OplaxMonoidal.η L[g]) →
    (L[g].obj ((ihom P).obj (derivedStructureSheaf S)) ⟶
      (ihom (L[g].obj P)).obj (derivedStructureSheaf S')) := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  intro hTensor hUnit
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := hTensor
  letI : IsIso (Functor.OplaxMonoidal.η L[g]) := hUnit
  letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
  exact L[g].map ((ihom P).map (schemeDerivedTensorUnitIso S).inv) ≫
    monoidalInternalDualComparison L[g] P ≫
      (ihom (L[g].obj P)).map (schemeDerivedTensorUnitIso S').hom

/-- Invertibility of the oplax tensor and unit structure maps on derived pullback. -/
@[blueprint "scheme_derived_pullback_comparisons_are_iso"]
def schemeDerivedPullbackIsStrong {S' S : Scheme.{u}} (g : S' ⟶ S) : Prop :=
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  (∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B)) ∧ IsIso (Functor.OplaxMonoidal.η L[g])

/- The tensor and unit comparisons are separate localization steps. -/



/-- The right side of the duality base-change square, using the inverse of
the dual of the given pushforward comparison. -/
@[no_expose] noncomputable def schemeDualityBaseChangeRight
    {S' S : Scheme.{0}} (g : S' ⟶ S)
    {P : DerivedCategory S.Modules} {P' : DerivedCategory S'.Modules}
    (b : L[g].obj P ⟶ P') (hb : IsIso b) (h : schemeDerivedPullbackIsStrong g) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    L[g].obj ((ihom P).obj (derivedStructureSheaf S)) ⟶
      (ihom P').obj (derivedStructureSheaf S') := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
  letI : IsIso b := hb
  exact schemeDerivedPullbackDualComparison g P h.1 h.2 ≫
    (MonoidalClosed.internalHom.map (inv b).op).app (derivedStructureSheaf S')









end HodgeAtoms
