module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackCompTensor
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.traceDualityMorphism_baseChange
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPushforwardBaseChangeLaxTensorChase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDeriv

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

/-- The base-change map of derived pushforwards, followed by the counit, is the comparison of the
two composite pullbacks followed by the pullback of the counit. -/
theorem derivedPushforwardBaseChange_counit
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (sq : CommSq g' f' f g) (A : DerivedCategory C.Modules) :
    L[f'].map ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' sq).app A) ≫
        (Scheme.Modules.derivedAdjunction f').counit.app (L[g'].obj A) =
      (Scheme.Modules.derivedPullbackSquareIso f f' g g' sq).hom.app (R[f].obj A) ≫
        L[g'].map ((Scheme.Modules.derivedAdjunction f).counit.app A) := by
  rw [Scheme.Modules.derivedPushforwardBaseChange_eq_mate]
  exact CategoryTheory.mateEquiv_counit (Scheme.Modules.derivedAdjunction f)
    (Scheme.Modules.derivedAdjunction f') _ A

/-- The comparison of the two composite pullbacks of a commutative square is the composition
isomorphism of one side, the equality of the two composites, and the inverse of the composition
isomorphism of the other side. -/
theorem derivedPullbackSquareIso_hom_eq
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (sq : CommSq g' f' f g) :
    (Scheme.Modules.derivedPullbackSquareIso f f' g g' sq).hom =
      (Scheme.Modules.derivedPullbackComp f' g).hom ≫
        (eqToIso (congrArg (fun j : C' ⟶ S => L[j]) sq.w.symm)).hom ≫
          (Scheme.Modules.derivedPullbackComp g' f).inv := by
  rw [Scheme.Modules.derivedPullbackSquareIso_eq_comp f f' g g' sq]
  simp only [Iso.trans_hom, Iso.symm_hom]

/-- Base change of derived pushforwards is compatible with their lax monoidal structures. -/
@[blueprint "HodgeAtoms.schemeDerivedPushforwardBaseChange_lax_tensor"]
theorem schemeDerivedPushforwardBaseChange_lax_tensor
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (sq : CommSq g' f' f g)
    (hg : schemeDerivedPullbackIsStrong g) (hg' : schemeDerivedPullbackIsStrong g')
    (X Y : DerivedCategory C.Modules) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    letI : (L[f']).OplaxMonoidal := schemeDerivedPullbackOplax f'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : (L[g']).OplaxMonoidal := schemeDerivedPullbackOplax g'
    letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := hg.1
    letI : IsIso (Functor.OplaxMonoidal.η L[g]) := hg.2
    letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
    letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g'] A B) := hg'.1
    letI : IsIso (Functor.OplaxMonoidal.η L[g']) := hg'.2
    letI : (L[g']).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g']
    letI := (Scheme.Modules.derivedAdjunction f).rightAdjointLaxMonoidal
    letI := (Scheme.Modules.derivedAdjunction f').rightAdjointLaxMonoidal
    let b := Scheme.Modules.derivedPushforwardBaseChange f f' g g' sq
    Functor.LaxMonoidal.μ L[g] (R[f].obj X) (R[f].obj Y) ≫
        L[g].map (Functor.LaxMonoidal.μ R[f] X Y) ≫ b.app (X ⊗ Y) =
      (b.app X ⊗ₘ b.app Y) ≫
        Functor.LaxMonoidal.μ R[f'] (L[g'].obj X) (L[g'].obj Y) ≫
        R[f'].map (Functor.LaxMonoidal.μ L[g'] X Y) := by
  exact @baseChange_lax_tensor_of_comp _ _ (schemeDerivedMonoidal S) _ _ (schemeDerivedMonoidal C)
    _ _ (schemeDerivedMonoidal S') _ _ (schemeDerivedMonoidal C')
    _ _ (Scheme.Modules.derivedAdjunction f) _ _ (Scheme.Modules.derivedAdjunction f')
    L[g] L[g'] _ (fun j : C' ⟶ S => L[j]) _ _ sq.w.symm
    (schemeDerivedPullbackOplax f) (schemeDerivedPullbackOplax f')
    (schemeDerivedPullbackOplax g) (schemeDerivedPullbackOplax g')
    (fun j => schemeDerivedPullbackOplax j)
    hg.1 hg.2 hg'.1 hg'.2
    (Scheme.Modules.derivedPullbackComp f' g)
    (Scheme.Modules.derivedPullbackComp g' f)
    (Scheme.Modules.derivedPullbackSquareIso f f' g g' sq).hom
    (Scheme.Modules.derivedPushforwardBaseChange f f' g g' sq)
    (derivedPushforwardBaseChange_counit f f' g g' sq)
    (derivedPullbackSquareIso_hom_eq f f' g g' sq)
    (fun U V => schemeDerivedPullbackComp_tensor f' g U V)
    (fun U V => schemeDerivedPullbackComp_tensor g' f U V) X Y

end HodgeAtoms
