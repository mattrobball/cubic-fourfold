module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

/-- The dual of a complex on a Deligne–Mumford stack. -/
abbrev complexDual {M : StackInGroupoids.{0}} (P : D[M]) : D[M] :=
  letI := derivedSheafMonoidalClosedData Ret[M]
  (ihom P).obj (𝟙_ D[M])

/-- The dual of a map of complexes. -/
abbrev complexDualMap {M : StackInGroupoids.{0}} {P P' : D[M]} (f : P ⟶ P') :
    complexDual P' ⟶ complexDual P :=
  letI := derivedSheafMonoidalClosedData Ret[M]
  (MonoidalClosed.pre f).app (𝟙_ D[M])

/-- The complex `Z` is a vector bundle in degree `0`. -/
abbrev IsBundleComplex {X : StackInGroupoids.{0}} (Z : D[X]) : Prop :=
  ∃ T : DifferentialStackModules X,
    SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[X]) T ∧
      Nonempty (Z ≅ (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj T)

/-- The pullback of `A` maps to the dual of the pullback of the dual of `A`, by evaluation. -/
def pullbackToDual {M Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hY : IsDeligneMumford Y)
    (t : StackInGroupoids.Hom M Y) (A : D[Y]) :
    (dmStackDerivedPullback t hY hM).obj A ⟶
      complexDual ((dmStackDerivedPullback t hY hM).obj (complexDual A)) :=
  letI := derivedSheafMonoidalClosedData Ret[M]
  letI := derivedSheafMonoidalClosedData Ret[Y]
  letI : (dmStackDerivedPullback t hY hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
  MonoidalClosed.curry (Functor.LaxMonoidal.μ (dmStackDerivedPullback t hY hM) (complexDual A) A ≫
    (dmStackDerivedPullback t hY hM).map ((β_ (complexDual A) A).hom ≫
      (ihom.ev A).app (𝟙_ D[Y])) ≫ Functor.OplaxMonoidal.η (dmStackDerivedPullback t hY hM))

/-- The pullback of a dual maps to the dual of the pullback. -/
def dualPullback {M N : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hN : IsDeligneMumford N)
    (g : StackInGroupoids.Hom N M) (P : D[M]) :
    (dmStackDerivedPullback g hM hN).obj (complexDual P) ⟶
      complexDual ((dmStackDerivedPullback g hM hN).obj P) :=
  letI := derivedSheafMonoidalClosedData Ret[M]
  letI := derivedSheafMonoidalClosedData Ret[N]
  letI : (dmStackDerivedPullback g hM hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
  ((dmStackDerivedPullback g hM hN).ihomComparison P).app (𝟙_ D[M]) ≫
    (ihom ((dmStackDerivedPullback g hM hN).obj P)).map
      (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN))

section
variable {M U P Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
  (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
  (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
  (l : StackInGroupoids.Hom P U)

/-- Let `U ⟶ M` carry a map `F` to `Y`, and let `l : P ⟶ U` be a map over `M`. The derived direct
image of `F^* Z`, pulled back to `P`, maps to the pullback of `Z` along the composite of `l` and `F`:
a section over `M` is restricted to `P`. -/
def mapEvaluation {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    (dmStackDerivedPullback ϖ hM hP).obj
        ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ⟶
      (dmStackDerivedPullback G hY hP).obj Z :=
  (dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP).hom.app _ ≫
    (dmStackDerivedPullback l hU hP).map ((adj(π,hM,hU)).counit.app _) ≫
      (dmDerivedPullbackCompIso F l hY hU hP).inv.app Z ≫ (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z

/-- Restriction to a piece `P` of the curves `U`: from the derived direct image of `F^* Z` on `U` to
that of the restriction of `F^* Z` on `P`. -/
def mapRestriction {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    (R*(π,hM,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z) ⟶
      (R*(ϖ,hM,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z) :=
  (adj(ϖ,hM,hP)).homEquiv _ _ (mapEvaluation hM hU hP hY π F l c ε Z)

/-- Base change along `g : N ⟶ M`: the derived direct image of `F^* Z`, pulled back to `N`, maps to
the derived direct image of its pullback to the curves `ϖ : P ⟶ N` over `g`. -/
def mapBaseChange {N : StackInGroupoids.{0}} (hN : IsDeligneMumford N) {ϖ : StackInGroupoids.Hom P N}
    {g : StackInGroupoids.Hom N M} (c : Cell(P, M; ϖ.vcomp g, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    (dmStackDerivedPullback g hM hN).obj
        ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) ⟶
      (R*(ϖ,hN,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z) :=
  (adj(ϖ,hN,hP)).homEquiv _ _
    ((dmDerivedPullbackCompIso g ϖ hM hN hP).inv.app _ ≫ mapEvaluation hM hU hP hY π F l c ε Z)

end

/-- The value at a section `s` of the curves `U ⟶ M`: from the derived direct image of `F^* Z` to the
pullback of `Z` along the value `t` of `F` at the section. -/
def mapValue {M U Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    {t : StackInGroupoids.Hom M Y} (ε : Cell(M, Y; s.vcomp F, t)) (Z : D[Y]) :
    (R*(π,hM,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z) ⟶
      (dmStackDerivedPullback t hY hM).obj Z :=
  (dmDerivedPullbackIdentityIso M hM).inv.app _ ≫ mapEvaluation hM hU hM hY π F s c ε Z

end HodgeAtoms.Stack
