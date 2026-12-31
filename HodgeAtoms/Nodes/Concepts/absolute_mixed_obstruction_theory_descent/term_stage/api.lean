module
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.translation_label.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_comparisons
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.label_normalize.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_translation.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_neutral.api

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.translation_tests.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cech_act
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.overlap_base
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.comparisons
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.api
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.relative_pot_terms_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marking.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_common_base_smooth

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rank
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import StacksFrontier.AlgebraicGeometry.Quot.CurvesCohenMacaulayDimOne
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labelled_cell
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.mixed_section_arrow
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_torsor
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_corner
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.action_transport.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.assembly
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.postchain.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.termComponents
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.termTransport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cochain.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cochain.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.action_law.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.mixed_projected
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.trip_unit
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.trip_rigid
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.faithful_atlas
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.AlgebraicGeometry.Geometrically.Connected
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

section
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w
variable {C D E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
local notation "cochain" => ComplexShape.up ℤ

/-- Specify the components in degrees minus one and zero of a cochain
isomorphism presenting a comparison of derived pullbacks. -/
def IsPresentedWithComponents (f : RingedToposMorphism R T) (g : RingedToposMorphism S T)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (B : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (j : (ringedToposTotalLeftPullback R T f).obj (DerivedCategory.Q.obj A) ≅
      (ringedToposTotalLeftPullback S T g).obj (DerivedCategory.Q.obj B))
    {L M : Type w} (n : L) (o : M) : Prop :=
  let F := modulePullback R T f
  let G := modulePullback S T g
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R T f).choose
  letI : G.Additive := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
  let a := (ringedToposPullbackCochainComparison R T f).app A
  let b := (ringedToposPullbackCochainComparison S T g).app B
    ∃ e : (F.mapHomologicalComplex cochain).obj A ≅ (G.mapHomologicalComplex cochain).obj B,
      a ≫ DerivedCategory.Q.map e.hom = j.hom ≫ b ∧ HEq (e.hom.f (-1)) n ∧ HEq (e.hom.f 0) o
end

unseal dmModulePullback in
/-- A comparison on the small étale sites of stacks presents the specified two components. -/
theorem isPresentedWithComponents_of_dm {P Z X : StackInGroupoids.{0}}
    (c : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (R : CochainComplex (DifferentialStackModules Z) ℤ)
    (W : CochainComplex (DifferentialStackModules X) ℤ)
    (j : (dmStackDerivedPullback c hZ hP).obj (DerivedCategory.Q.obj R) ≅
      (dmStackDerivedPullback p hX hP).obj (DerivedCategory.Q.obj W))
    {L M : Type 1} (n : L) (o : M)
    (e : ((dmModulePullback c hZ hP).mapHomologicalComplex (ComplexShape.up ℤ)).obj R ≅
      ((dmModulePullback p hX hP).mapHomologicalComplex (ComplexShape.up ℤ)).obj W)
    (he : dmPullbackCochainComparison c hZ hP R ≫ DerivedCategory.Q.map e.hom =
      j.hom ≫ dmPullbackCochainComparison p hX hP W)
    (hn : HEq (e.hom.f (-1)) n) (ho : HEq (e.hom.f 0) o) :
    IsPresentedWithComponents (inducedEtaleRingedToposMorphism c hZ hP)
      (inducedEtaleRingedToposMorphism p hX hP) R W j n o := by
  exact ⟨e, he, hn, ho⟩

/-- The comparison obtained from an isomorphism of arrows, followed by the
resolution isomorphism, realizes the given maps at both ends of the arrows. -/
theorem isPresentedWithComponents_of_arrow {P Z X : StackInGroupoids.{0}}
    (c : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    {d : Arrow (DifferentialStackModules Z)}
    {X₀ X₁ : DifferentialStackModules X} {f : X₀ ⟶ X₁}
    (e : (dmModulePullback c hZ hP).mapArrow.obj d ≅
      (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk f))
    {W : CochainComplex (DifferentialStackModules X) ℤ}
    (θ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      f (by decide) ≅ W)
    (hneg : X₀ = W.X (-1))
    (hθ1 : θ.hom.f (-1) =
      (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        f (by decide) ≪≫ eqToIso hneg).hom)
    (hzero : X₁ = W.X 0)
    (hθ0 : θ.hom.f 0 =
      (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        f (by decide) (by decide) ≪≫ eqToIso hzero).hom)
    (h1 : ((cochainDoubleFunctor _ (-1)).obj d).X (-1) = d.left)
    (h0 : ((cochainDoubleFunctor _ (-1)).obj d).X 0 = d.right)
    {j0 : (dmStackDerivedPullback c hZ hP).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj d)) ≅
        (dmStackDerivedPullback p hX hP).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk f)))}
    (hcomp : j0.hom ≫ dmPullbackCochainComparison p hX hP
          ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk f)) =
        dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
          DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).inv.app d ≫
              (cochainDoubleFunctor _ (-1)).map e.hom ≫
              (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).hom.app
                (Arrow.mk f))) :
    IsPresentedWithComponents (inducedEtaleRingedToposMorphism c hZ hP)
      (inducedEtaleRingedToposMorphism p hX hP)
      ((cochainDoubleFunctor _ (-1)).obj d) W
      (j0 ≪≫ (dmStackDerivedPullback p hX hP).mapIso (DerivedCategory.Q.mapIso θ))
      (eqToHom (congrArg (dmModulePullback c hZ hP).obj h1) ≫ e.hom.left)
      (eqToHom (congrArg (dmModulePullback c hZ hP).obj h0) ≫ e.hom.right) := by
  have key := dmComp_term_eq c p hZ hP hX e θ hcomp
  have hn := termComponent_left (dmModulePullback c hZ hP)
    (dmModulePullback p hX hP) θ hneg hθ1 e h1
  have ho := termComponent_right (dmModulePullback c hZ hP)
    (dmModulePullback p hX hP) θ hzero hθ0 e h0
  refine isPresentedWithComponents_of_dm c p hZ hP hX _ _ _ _ _
    (((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).symm.app d ≪≫
      (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
      (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
        (Arrow.mk f)) ≪≫
      ((dmModulePullback p hX hP).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso θ)
    key ?_ ?_
  · rw [hn, ← Category.assoc]
    exact comp_eqToHom_heq _ _
  · rw [ho, ← Category.assoc]
    exact comp_eqToHom_heq _ _

/-- The marking of an atlas square of a principal cover by a trivialization
of the torsor: over the classifying stack `D` the atlas square, followed by the
fixed neutral square, the base cell `e` and the trivialization, is the cell of
the mixed space, up to the cell of the principal cover. -/
def IsAtlasMarkedByTorsor {P Z Q X S D B U : SchPseudofunctor.{0}}
    {v : P ⟶ Z} {f : Z ⟶ Q} {p : P ⟶ X} {i : X ⟶ Q} {q : Q ⟶ D} {l : X ⟶ S}
    {n : S ⟶ D} {w : P ⟶ U} {s : U ⟶ S} {π : U ⟶ B} {c : B ⟶ D} {z : Z ⟶ B}
    (sqAtlas : v ≫ f ≅ p ≫ i) (neutralCell : i ≫ q ≅ l ≫ n) (e : p ≫ l ≅ w ≫ s)
    (triv : s ≫ n ≅ π ≫ c) (coverCell : v ≫ z ≅ w ≫ π)
    (mixedCell : f ≫ q ≅ z ≫ c) : Prop :=
  ∀ V x, (q.app V).toFunctor.map (cellAt sqAtlas.hom V x) ≫
      cellAt neutralCell.hom V ((p.app V).toFunctor.obj x) ≫
      (n.app V).toFunctor.map (cellAt e.hom V x) ≫
      cellAt triv.hom V ((w.app V).toFunctor.obj x) ≫
      (c.app V).toFunctor.map (cellAt coverCell.inv V x) =
    cellAt mixedCell.hom V ((v.app V).toFunctor.obj x)

/-- The cotangent and source comparisons for a given pair of squares. The
source comparison has a cochain lift carrying both prescribed term markings. -/
def termwiseStageComparisons
    {P Z : StackInGroupoids.{0}} (cover : StackInGroupoids.Hom P Z)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom P X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap cover p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P)
    (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {Y : StackOver S} {g : StackInGroupoids.Hom X.X Y.X}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase g act actY}
    {hY : IsAlgebraicStack Y.X} {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X}
    {hFlat : Flat G.hom}
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat)
    {W U : StackInGroupoids.{0}} (hB : IsAlgebraicStack W) (hU : IsAlgebraicStack U)
    (f : StackInGroupoids.Hom Z W) (u : StackInGroupoids.Hom P U)
    (b : StackInGroupoids.Hom U W) (t : StackInGroupoids.Hom U Y.X)
    (cell : (cover ≫ f : P.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ u ≫ b)
    (e : (p ≫ g : P.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ u ≫ t)
    (C : RelativeDmCotangentPresentation u)
    (N : AbsoluteMixedStageModel f hZ hB cover) : Prop :=
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        N.A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hY hU g u p t e E.underlying.presentation C).val
      ∃ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hY hGX hGY E.underlying.presentation B
          hFlat E.linearization.hTriple) ∧
      ∃ j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj N.R) ≅
          (dmStackDerivedPullback p hX hP).obj E.E,
        Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) N.R
          E.underlying.resolution j ∧
        DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent ∧
        N.w ≫ Zcot =
          j.hom ≫ (dmStackDerivedPullback p hX hP).map E.underlying.morphism ≫ Xcot ∧
        ∃ (n : (dmModulePullback cover hZ hP).obj (N.R.X (-1)) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.neg)
          (o : (dmModulePullback cover hZ hP).obj (N.R.X 0) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.zero),
          IsPresentedWithComponents (inducedEtaleRingedToposMorphism cover hZ hP)
            (inducedEtaleRingedToposMorphism p hX hP) N.R E.underlying.resolution j n o ∧
          DmTorsorModuleMarking cover p act O hX hP hZ hGX n E.linearization.linNeg.lin ∧
          DmTorsorModuleMarking cover p act O hX hP hZ hGX o E.linearization.linZero.lin

open TauCeti.SheafOfModules (ringCatSheaf) in
/-- Transport the obstruction arrow through the two cotangent comparisons
while preserving the two marked components of the source comparison. -/
theorem goodPairComparedStage
    {P Z : StackInGroupoids.{0}} (cover : StackInGroupoids.Hom P Z)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom P X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap cover p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P)
    (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {Y : StackOver S} {g : StackInGroupoids.Hom X.X Y.X}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase g act actY}
    {hY : IsAlgebraicStack Y.X} {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X}
    {hFlat : Flat G.hom}
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat)
    {W U : StackInGroupoids.{0}} (hB : IsAlgebraicStack W) (hU : IsAlgebraicStack U)
    (f : StackInGroupoids.Hom Z W) (u : StackInGroupoids.Hom P U)
    (b : StackInGroupoids.Hom U W) (t : StackInGroupoids.Hom U Y.X)
    (cell : (cover ≫ f : P.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ u ≫ b)
    (e : (p ≫ g : P.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ u ≫ t)
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation u)
    (R : CochainComplex (DifferentialStackModules Z) ℤ)
    (lo : R.IsStrictlyGE (-1))
    (hi : R.IsStrictlyLE 0)
    (neg : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X (-1)))
    (zero : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X 0))
    (j : (dmStackDerivedPullback cover hZ hP).obj (DerivedCategory.Q.obj R) ≅
          (dmStackDerivedPullback p hX hP).obj E.E)
    (hj : Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism cover hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) R E.underlying.resolution j)
    (hm : DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent)
    (terms :
        ∃ (n : (dmModulePullback cover hZ hP).obj (R.X (-1)) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.neg)
          (o : (dmModulePullback cover hZ hP).obj (R.X 0) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.zero),
          IsPresentedWithComponents (inducedEtaleRingedToposMorphism cover hZ hP)
            (inducedEtaleRingedToposMorphism p hX hP) R E.underlying.resolution j n o ∧
          DmTorsorModuleMarking cover p act O hX hP hZ hGX n E.linearization.linNeg.lin ∧
          DmTorsorModuleMarking cover p act O hX hP hZ hGX o E.linearization.linZero.lin) :
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hY hU g u p t e E.underlying.presentation C).val
      ∀ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hY hGX hGY E.underlying.presentation B
          hFlat E.linearization.hTriple) →
      ∃ N : AbsoluteMixedStageModel f hZ hB cover,
        termwiseStageComparisons cover p act O hX hP hZ hGX E hB hU f u b t cell e C N := by
  intro Zcot Xcot iZ iX B hcot
  exact mixedStageOfComparisons cover p act O hX hP hZ hGX E hB hU f u b t cell e A C
    (fun R j =>
        ∃ (n : (dmModulePullback cover hZ hP).obj (R.X (-1)) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.neg)
          (o : (dmModulePullback cover hZ hP).obj (R.X 0) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.zero),
          IsPresentedWithComponents (inducedEtaleRingedToposMorphism cover hZ hP)
            (inducedEtaleRingedToposMorphism p hX hP) R E.underlying.resolution j n o ∧
          DmTorsorModuleMarking cover p act O hX hP hZ hGX n E.linearization.linNeg.lin ∧
          DmTorsorModuleMarking cover p act O hX hP hZ hGX o E.linearization.linZero.lin)
    R lo hi neg zero j hj hm terms iZ iX B hcot

/-- A single stage marked by a fixed action cell and a fixed neutral square
of the quotient atlas over the classifying stack. The projection to the
original stack comes from a trivialization of the torsor of the stable pair.
The cochain comparison that induces the source isomorphism carries the given
linearizations in both degrees, so its term markings can be used on a common
space. -/
def IsTermwiseMixedStage {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {actS : DmStackGroupAction (G := T.X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS}
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left))
      (n : (schemeStack S).toSchPseudofunctor ⟶
        (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      (neutralCell : ((stackActionQuotientAtlasMap T X.stack X.action).left ≫ q.left :
        M.X.toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n),
      EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom) →
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X),
        AbsoluteMixedStageModel f ((X.comparisons v).mixedDM a).1 hB (a.principalProjection q).left → Prop := by
  intro S T M base hX hS hGX hGS q D act actS m actAtlasCell n neutralCell E a f hB N
  exact
    let Z := a.mixed q
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    let hP := N.hP
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (C : RelativeDmCotangentPresentation u),
      IsTwoCartesianWithCell (a.toQuotient q).left
          (stackActionQuotientAtlasMap T X.stack X.action).left cover p sqAtlas ∧
      IsTwoCartesianWithCell M.toBase t p u e ∧
      (∃ triv : (t ≫ n : (schemeStack U.E.left).toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅
            schemeStackMap U.π.left ≫ a.classifying.left,
        IsTwoCartesianWithCell (F := schemeStack S)
          (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
          (F' := schemeStack U.E.left) (X' := schemeStack a.pair.quotient.left)
          n a.classifying.left t (schemeStackMap U.π.left) triv ∧
        IsAtlasMarkedByTorsor sqAtlas neutralCell e triv
          (twoFibreProductComm.{0, 1} z (schemeStackMap U.π.left))
          (twoFibreProductComm.{0, 1} q.left a.classifying.left)) ∧
      a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell ∧
      HasLabelledAtlasCell X act actAtlasCell a p e sqAtlas ∧
      let O := a.markedActionOverlap q M act p e afterAction
      termwiseStageComparisons cover p act O hX hP hZ hGX E hB hU f u b t cell e C N

/-- Forget the cochain markings and recover both prescribed ranks from
the comparison on the principal cover. -/
theorem isAbsoluteMixedStageModel_of_termwise {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} (r₁ r₀ : ℕ) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {actS : DmStackGroupAction (G := T.X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS}
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left))
      (n : (schemeStack S).toSchPseudofunctor ⟶
        (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      (neutralCell : ((stackActionQuotientAtlasMap T X.stack X.action).left ≫ q.left :
        M.X.toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom)), E.underlying.HasRanks r₁ r₀ →
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X)
        (N : AbsoluteMixedStageModel f ((X.comparisons v).mixedDM a).1 hB (a.principalProjection q).left),
        IsTermwiseMixedStage (v := v) X actAtlasCell n neutralCell E a f hB N →
          IsAbsoluteMixedStageModel (v := v) X r₁ r₀ E a f hB N := by
  intro S T M base hX hS hGX hGS q D act actS m actCell n neutralCell E hr a f hB N h
  obtain ⟨p, e, b, hb, cell, sq, after, C, hs, ht, _, hroute, hlabel, iZ, iX, B, hcot,
    j, hj, hm, hw, _⟩ := h
  have ranks := goodPairPresentedRank q a p hX N.hP ((X.comparisons v).mixedDM a).1
    N.R E.underlying.resolution j hj
  exact ⟨ranks (-1) r₁ N.neg hr.1, ranks 0 r₀ N.zero hr.2, p, e, b, hb, cell, sq, after,
    actCell, C, hs, ht, hroute, hlabel, iZ, iX, B, hcot, j, hj, hm, hw⟩

section
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget

/-- A normalized action cell on the neutral Cartesian atlas, with its torsor label. -/
theorem mixedAtlasLabelledCell {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ x, ∃ h, (totalProj F).map (E.hom.app x) = eqToHom h),
    ∃ (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n) (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
      IsTwoCartesianWithCell (F := (stackActionQuotient T X.stack X.action).X)
        (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X) (F' := M.X) (X' := schemeStack S)
        q.left n A M.toBase β ∧
      AtlasGroupLabel T M act A q.left n E β actAtlasCell ∧
      (∀ V x, ∃ h, cellAt actAtlasCell.hom V ((act.unitMap.app V).toFunctor.obj x) = eqToHom h) ∧
      HasMarkedNeutralCell X n E β := by
  intro S T M q F A act ha n E he
  let P := stackActionQuotientSlicePresentation T X.stack X.action
  let I := sliceExtensionTotalComparison X.stack.val
  let N := (stackActionQuotient_unit_marked_exists T X.stack X.action).choose_spec.2.choose
  let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let proj := groupSchemeActionProjectionPseudofunctor T.X M
  have step1 := mixedActionSectionArrow X act ha
  have step2 := mixedMarkedTranslationLabel X act step1.choose step1.choose_spec
  have h := mixedAtlasComparisons X
  let eK := h.1.some
  have hQ := exists_quotientForget_marking T X.stack X.action
  let eQ := hQ.choose
  have step3 := mixedMarkedAtlasSquare X eK eQ n E he
  have step5 := mixedTranslationLabel X act eK eQ n E step3.choose h.2.2 step2.choose
    step3.choose_spec.2 step2.choose_spec
  have step6 := mixedLabelNormalizeSealed X act n E step3.choose step5.choose step5.choose_spec
  have hn := mixedMarkedAtlasNeutral X eK eQ n E step3.choose hQ.choose_spec step3.choose_spec.2
  exact ⟨step3.choose, step6.choose, step3.choose_spec.1, step6.choose_spec.1,
    step6.choose_spec.2, hn⟩

/-- A normalized labelled cell respects multiplication on the torus. -/
theorem mixedAtlasLabelMultiplicative {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ x, ∃ h, (totalProj F).map (E.hom.app x) = eqToHom h),
    ∀ (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n) (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
      IsTwoCartesianWithCell (F := (stackActionQuotient T X.stack X.action).X)
        (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X) (F' := M.X) (X' := schemeStack S)
        q.left n A M.toBase β →
      AtlasGroupLabel T M act A q.left n E β actAtlasCell →
      (∀ V x, ∃ h, cellAt actAtlasCell.hom V ((act.unitMap.app V).toFunctor.obj x) = eqToHom h) →
      ActionAtlasMultiplicative (X := M) act A actAtlasCell := by
  intro S T M q F A act _ n E _ β c cart labels unit
  have : GeometricallyConnected T.X.hom := by
    have : ConnectedSpace T.X.left := by
      change ConnectedSpace (TauCeti.DiagonalizableGroup.groupScheme k
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin r)))).X.left
      rw [TauCeti.DiagonalizableGroup.groupScheme_def]
      have : IsDomain (MonoidAlgebra k (Multiplicative (ULift.{0} (Fin r) →₀ ℤ))) :=
        NoZeroDivisors.to_isDomain _
      change ConnectedSpace (PrimeSpectrum
        (MonoidAlgebra k (Multiplicative (ULift.{0} (Fin r) →₀ ℤ))))
      infer_instance
    let s : Over.mk (𝟙 S) ⟶ T.X := 1
    exact TauCeti.geometricallyConnected_of_section (s := s.left) (Over.w s)
  exact mixedAtlasLift (M := M) (G := T.X) (Q := (stackActionQuotient T X.stack X.action).X)
    (D := (quotientStackOver T.X (Over.mk (𝟙 S))).X) act A (q := q.left) (n := n) (β := β)
    c cart (stackActionQuotientAtlasMap_faithful T X.stack X.action) unit
    (mixedTripRigid (M := M) (G := T.X) X.isDM.1 X.isDM.2.1)
    (mixedTripUnit (M := M) act)
    (mixedAtlasProjected T M act (Q := (stackActionQuotient T X.stack X.action).X)
      A q.left n E β c labels)

/-- On the overlap the label on the action cell identifies the two lifts of the marked square. -/
theorem mixedAtlasLabelOverlap {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ x, ∃ h, (totalProj F).map (E.hom.app x) = eqToHom h),
    ∀ (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n) (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
      IsTwoCartesianWithCell (F := (stackActionQuotient T X.stack X.action).X)
        (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X) (F' := M.X) (X' := schemeStack S)
        q.left n A M.toBase β →
      AtlasGroupLabel T M act A q.left n E β actAtlasCell →
    ∀ {i : ℤ} (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let L := trivialTorsorFunctor T
    let R := torsorTotalSpace T ⋙ Mod.forget (D := Over S) T.X
    let d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _ :=
      eqToIso (trivialTorsorFunctor_forget T)
    ∀ (counitMap : L.obj U.E ⟶ (⟨a.pair.quotient, U⟩ : F.CoGrothendieck))
      (_ : (trivialTorsorPointedFamily T).sec U.E ≫ R.map counitMap = d.hom.app U.E)
      (hf : ∀ V, IsGroupoid (F.obj ⟨V⟩)) (hs : F.IsStack (Scheme.fppfTopology.over S))
      (H : MarkedSectionSquare F hf hs L n E U.E a.pair.quotient U.π U counitMap a.classifying.left)
      (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)),
      IsAtlasMarkedByTorsor sqAtlas β e H.cell
        (twoFibreProductComm.{0, 1} z (schemeStackMap U.π.left))
        (twoFibreProductComm.{0, 1} q.left a.classifying.left) →
      ∃ afterAction, a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell := by
  intro S T M q F A act _ n E _ β c cart label i a P U z u t cover L R d counit hcounit hf hs H p e sq mark
  let τ := a.cechActionTransition q M p e
  let C := a.classifying.left
  let ρ := twoFibreProductComm.{0,1} z (schemeStackMap U.π.left)
  let α := twoFibreProductComm.{0,1} q.left C
  refine goodPairAfterAction_of_translation X a act p e sq c n β cart (z.vcomp C) α ?_
  refine mixedAtlasTranslation T n E a.pair.quotient U counit hcounit hf hs C H
    (P := P.X) (Z := (a.mixed q).X) (Q := (stackActionQuotient T X.stack X.action).X)
    (X := M.X) (K := (twoFibreProductStack cover cover).toSchPseudofunctor)
    (Y := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
    cover p (a.toQuotient q).left A q.left M.toBase z u sq β α e ρ
    (TauCeti.Stack.twoFiberProduct.fst.{1,0} cover cover)
    (TauCeti.Stack.twoFiberProduct.snd.{1,0} cover cover)
    (twoFibreProductComm.{0,1} cover cover) τ.val act.smul
    (groupSchemeActionProjectionPseudofunctor T.X M) c τ.property.2
    (mixedOverlapBase X a act p e) (fun _ y => y.fst.down.as) mark label ?_
  intro W x Z hV g u₁ u₂ hg
  have eqg : ((τ.val.app W).toFunctor.obj x).fst.down.as =
      (((a.cechGroupTransition q).app W).toFunctor.obj x).down.as :=
    congrArg (fun f => ((f.app W).toFunctor.obj x).down.as) τ.property.1
  exact mixedTorsorCechAct a q W x Z hV g u₁ u₂ (hg.trans (congrArg (eqToHom hV ≫ ·) eqg))

/-- A multiplicative action comparison on the quotient atlas with
Cartesian charts and the prescribed transition on each principal cover, each marked by a
trivialization of its torsor over one fixed neutral square. -/
theorem absoluteMixedMarkedAtlas {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action),
      ∀ i : ℤ,
        let I := EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension
        ∃ (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
        ActionAtlasMultiplicative (X := M) act
          (stackActionQuotientAtlasMap T X.stack X.action).left actAtlasCell ∧
        ∃ (n : (schemeStack S).toSchPseudofunctor ⟶
            (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
          (neutralCell : ((stackActionQuotientAtlasMap T X.stack X.action).left ≫ q.left :
            M.X.toSchPseudofunctor ⟶
              (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n),
        IsTwoCartesianWithCell q.left n
          (stackActionQuotientAtlasMap T X.stack X.action).left M.toBase neutralCell ∧
        ∀ a : I,
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    IsDeligneMumford P.X ∧
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul)),
      IsTwoCartesianWithCell (a.toQuotient q).left
          (stackActionQuotientAtlasMap T X.stack X.action).left cover p sqAtlas ∧
      IsTwoCartesianWithCell M.toBase t p u e ∧
      (∃ triv : (t ≫ n : (schemeStack U.E.left).toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅
            schemeStackMap U.π.left ≫ a.classifying.left,
        IsTwoCartesianWithCell (F := schemeStack S)
          (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
          (F' := schemeStack U.E.left) (X' := schemeStack a.pair.quotient.left)
          n a.classifying.left t (schemeStackMap U.π.left) triv ∧
        IsAtlasMarkedByTorsor sqAtlas neutralCell e triv
          (twoFibreProductComm.{0, 1} z (schemeStackMap U.π.left))
          (twoFibreProductComm.{0, 1} q.left a.classifying.left)) ∧
      a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell ∧
      HasLabelledAtlasCell X act actAtlasCell a p e sqAtlas := by
  intro S T M q D act ha i I
  refine (neutralTotalMarking T).elim fun n w => ?_
  refine w.elim fun E w => ?_
  have he := w
  refine (mixedAtlasLabelledCell X act ha n E he).elim fun β w => ?_
  refine w.elim fun c w => ?_
  have hc := w.1
  have hl := w.2.1
  have hu := w.2.2.1
  have hβ := w.2.2.2
  refine ⟨c, mixedAtlasLabelMultiplicative X act ha n E he β c hc hl hu,
    n, β, hc, ?_⟩
  intro a P U z u t cover
  let F := quotientSlice T.X (Over.mk (𝟙 S))
  refine (markedTorsorProjectionSquare T n E he
    (⟨a.pair.quotient, U⟩ : F.CoGrothendieck) a.classifying.left a.classifies.some).elim fun counitMap w => ?_
  have hcounitMap := w.1
  have w := w.2
  refine w.elim fun hf w => ?_
  refine w.elim fun hs w => ?_
  have H := w.some
  refine (doublePullbackAtlas_coherence
    (U := schemeStack U.E.left) (B := schemeStack a.pair.quotient.left)
    (Q := (stackActionQuotient T X.stack X.action).X) (X := M.X)
    (S := schemeStack S) (D := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
    (schemeStackMap U.π.left) t a.classifying.left n q.left
    (stackActionQuotientAtlasMap T X.stack X.action).left M.toBase H.cell β H.cartesian hc).elim fun p w => ?_
  refine w.elim fun chartCell w => ?_
  refine w.elim fun e w => ?_
  have hchartCell := w.1
  have het := w.2.1
  have hcorner := w.2.2
  refine (mixedAtlasLabelOverlap X act ha n E he β c hc hl a
    counitMap hcounitMap hf hs H p e chartCell hcorner).elim fun after w => ?_
  have route := w
  exact ⟨dmStackFibreProduct_isDeligneMumford z (schemeStackMap U.π.left)
    ((X.comparisons i).mixedDM a).1 (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _), p, e, chartCell, after, hchartCell, het, ⟨H.cell, H.cartesian, hcorner⟩, route,
    n, E, he, β, hc, hl, hu, hβ, counitMap, hcounitMap, hf, hs, H, hcorner⟩

end

open TauCeti.SheafOfModules (ringCatSheaf)

/-- A strictly two-term resolution on the base, marked on the torsor by a single
cochain comparison with prescribed degree minus one and degree zero maps. -/
structure MarkedTermResolution
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom P X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P)
    (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {Y : StackOver S} {f : StackInGroupoids.Hom X.X Y.X}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f act actY}
    {hY : IsAlgebraicStack Y.X} {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X}
    {hFlat : Flat G.hom}
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat) where
  R : CochainComplex (DifferentialStackModules Z) ℤ
  lo : R.IsStrictlyGE (-1)
  hi : R.IsStrictlyLE 0
  neg : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X (-1))
  zero : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X 0)
  j : (dmStackDerivedPullback c hZ hP).obj (DerivedCategory.Q.obj R) ≅
          (dmStackDerivedPullback p hX hP).obj E.E
  hj : Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism c hZ hP)
          (inducedEtaleRingedToposMorphism p hX hP) R E.underlying.resolution j
  hm : DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX
          E.linearization.hTriple j E.sourceDescent
  terms : ∃ (n : (dmModulePullback c hZ hP).obj (R.X (-1)) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.neg)
          (o : (dmModulePullback c hZ hP).obj (R.X 0) ⟶
            (dmModulePullback p hX hP).obj E.underlying.twoTermPresentation.zero),
          IsPresentedWithComponents (inducedEtaleRingedToposMorphism c hZ hP)
            (inducedEtaleRingedToposMorphism p hX hP) R E.underlying.resolution j n o ∧
          DmTorsorModuleMarking c p act O hX hP hZ hGX n E.linearization.linNeg.lin ∧
          DmTorsorModuleMarking c p act O hX hP hZ hGX o E.linearization.linZero.lin

/-- Descend the differential and retain both components of the marking. -/
theorem goodPairTermResolution
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford (a.principalCover q).X)
    (hZ : IsDeligneMumford (a.mixed q).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hO : dmTorsorActionTriple (a.principalProjection q).left p act O)
    {Y : StackOver S} {f : StackInGroupoids.Hom X.X Y.X}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f act actY}
    {hY : IsAlgebraicStack Y.X} {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X}
    {hFlat : Flat G.hom}
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat) :
    Nonempty (MarkedTermResolution (a.principalProjection q).left p act O hX hP hZ hGX E) := by
  obtain ⟨d, hl, hr, e, hn, hz⟩ := goodPairLinearizedDifferential q a p act O hX hP hZ hGX hO
    E.E E.underlying.twoTermPresentation E.linearization
  obtain ⟨j0, hj0, hcomp0, hm0⟩ := torsorMarking_of_arrowSquare_comparison
    (a.principalProjection q).left p act O hX hP hZ hGX E.E E.underlying.twoTermPresentation
    E.linearization E.sourceDescent E.presentationSquare d e hn hz hl hr
  obtain ⟨θ, hθ, hθ1, hθ0⟩ := twoTermPresentation_iso E.underlying
  have hX1 := cochainDoubleFunctor_obj_X_left (-1) d
  have hX0 : ((cochainDoubleFunctor _ (-1)).obj d).X 0 = d.right := by
    have h := cochainDoubleFunctor_obj_X_right (-1) d
    rwa [show (-1 : ℤ) + 1 = 0 by omega] at h
  have hmark1 : DmTorsorModuleMarking (a.principalProjection q).left p act O hX hP hZ hGX
      (eqToHom (congrArg (dmModulePullback (a.principalProjection q).left hZ hP).obj hX1) ≫
        e.hom.left) E.linearization.linNeg.lin :=
    dmTorsorModuleMarking_of_eq_heq (a.principalProjection q).left p act O hX hP hZ hGX
      hX1 (eqToHom_comp_heq _ _) hn
  have hmark0 : DmTorsorModuleMarking (a.principalProjection q).left p act O hX hP hZ hGX
      (eqToHom (congrArg (dmModulePullback (a.principalProjection q).left hZ hP).obj hX0) ≫
        e.hom.right) E.linearization.linZero.lin :=
    dmTorsorModuleMarking_of_eq_heq (a.principalProjection q).left p act O hX hP hZ hGX
      hX0 (eqToHom_comp_heq _ _) hz
  refine ⟨{ R := (cochainDoubleFunctor _ (-1)).obj d
            lo := ?_
            hi := ?_
            neg := ?_
            zero := ?_
            j := j0 ≪≫ (dmStackDerivedPullback p hX hP).mapIso
              E.underlying.twoTermPresentation.iso
            hj := ?_
            hm := hm0
            terms := ?_ }⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact HomologicalComplex.isZero_double_X d.hom
      (show (ComplexShape.up ℤ).Rel (-1) 0 from by decide) i (by omega) (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact HomologicalComplex.isZero_double_X d.hom
      (show (ComplexShape.up ℤ).Rel (-1) 0 from by decide) i (by omega) (by omega)
  · rw [cochainDoubleFunctor_obj_X_left]
    exact hl
  · rw [show (0 : ℤ) = -1 + 1 by omega, cochainDoubleFunctor_obj_X_right]
    exact hr
  · rw [hθ]
    exact Sheaf.IsPresentedPullbackIso.postcompose _ _ _ _ _ j0 hj0 θ
  · refine ⟨eqToHom (congrArg (dmModulePullback (a.principalProjection q).left hZ hP).obj hX1) ≫
        e.hom.left,
      eqToHom (congrArg (dmModulePullback (a.principalProjection q).left hZ hP).obj hX0) ≫
        e.hom.right, ?_, hmark1, hmark0⟩
    rw [hθ]
    exact isPresentedWithComponents_of_arrow (a.principalProjection q).left p hZ hP hX e θ
      (twoTermPresentation_neg E.underlying) hθ1 (twoTermPresentation_zero E.underlying) hθ0
      hX1 hX0 hcomp0

/-- Conjugate the given arrow using the marked comparisons while retaining
both components of the source marking for the common space. -/
theorem goodPairTermPack {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {actS : DmStackGroupAction (G := T.X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS},
      ∀ E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom),
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    ∀ (hP : IsDeligneMumford P.X) (A : RelativeDmCotangentPresentation f),
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left))
      (n : (schemeStack S).toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
        (neutralCell : ((stackActionQuotientAtlasMap T X.stack X.action).left ≫ q.left :
          M.X.toSchPseudofunctor ⟶
            (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n)
      (C : RelativeDmCotangentPresentation u),
      IsTwoCartesianWithCell (a.toQuotient q).left
          (stackActionQuotientAtlasMap T X.stack X.action).left cover p sqAtlas →
      IsTwoCartesianWithCell M.toBase t p u e →
      (∃ triv : (t ≫ n : (schemeStack U.E.left).toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅
            schemeStackMap U.π.left ≫ a.classifying.left,
        IsTwoCartesianWithCell (F := schemeStack S)
          (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
          (F' := schemeStack U.E.left) (X' := schemeStack a.pair.quotient.left)
          n a.classifying.left t (schemeStackMap U.π.left) triv ∧
        IsAtlasMarkedByTorsor sqAtlas neutralCell e triv
          (twoFibreProductComm.{0, 1} z (schemeStackMap U.π.left))
          (twoFibreProductComm.{0, 1} q.left a.classifying.left)) →
      a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell →
      HasLabelledAtlasCell X act actAtlasCell a p e sqAtlas →
      let O := a.markedActionOverlap q M act p e afterAction
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e E.underlying.presentation C).val
      ∀ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hS hGX hGS E.underlying.presentation B
          (inferInstance : Flat T.X.hom) E.linearization.hTriple) →
      MarkedTermResolution cover p act O hX hP hZ hGX E →
      ∃ N : AbsoluteMixedStageModel f hZ hB cover,
        IsTermwiseMixedStage (v := v) X actAtlasCell n neutralCell E a f hB N := by
  intro S T M base hX hS hGX hGS q D act actS m E a f hB P U z u t cover hZ hU
    hP A p e b hb cell sq after actAtlasCell n neutralCell C hs ht htriv hroute hlabel O Zcot Xcot
    iZ iX B hcot H
  refine (goodPairComparedStage cover p act O hX hP hZ hGX E hB hU f u b t cell e A C
    H.R H.lo H.hi H.neg H.zero H.j H.hj H.hm H.terms iZ iX B hcot).elim fun N hN => ?_
  exact ⟨N, p, e, b, hb, cell, sq, after, C, hs, ht, htriv, hroute, hlabel, hN⟩

/-- Conjugate the given arrow using the marked comparisons while retaining
both components of the source marking for the common space. -/
theorem goodPairTermModel {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {actS : DmStackGroupAction (G := T.X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS},
      ∀ E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom),
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    ∀ (hP : IsDeligneMumford P.X) (A : RelativeDmCotangentPresentation f),
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left))
      (n : (schemeStack S).toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
        (neutralCell : ((stackActionQuotientAtlasMap T X.stack X.action).left ≫ q.left :
          M.X.toSchPseudofunctor ⟶
            (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n)
      (C : RelativeDmCotangentPresentation u),
      IsTwoCartesianWithCell (a.toQuotient q).left
          (stackActionQuotientAtlasMap T X.stack X.action).left cover p sqAtlas →
      IsTwoCartesianWithCell M.toBase t p u e →
      (∃ triv : (t ≫ n : (schemeStack U.E.left).toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅
            schemeStackMap U.π.left ≫ a.classifying.left,
        IsTwoCartesianWithCell (F := schemeStack S)
          (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
          (F' := schemeStack U.E.left) (X' := schemeStack a.pair.quotient.left)
          n a.classifying.left t (schemeStackMap U.π.left) triv ∧
        IsAtlasMarkedByTorsor sqAtlas neutralCell e triv
          (twoFibreProductComm.{0, 1} z (schemeStackMap U.π.left))
          (twoFibreProductComm.{0, 1} q.left a.classifying.left)) →
      a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell →
      HasLabelledAtlasCell X act actAtlasCell a p e sqAtlas →
      let O := a.markedActionOverlap q M act p e afterAction
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        A C).val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e E.underlying.presentation C).val
      ∀ (iZ : IsIso Zcot) (iX : IsIso Xcot) (B : RelativeDmCotangentPresentation m.onProduct),
      DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX E.linearization.hTriple
        (@asIso _ _ _ _ Zcot iZ ≪≫ (@asIso _ _ _ _ Xcot iX).symm)
        (dmCotangentActionDescent m hX hS hGX hGS E.underlying.presentation B
          (inferInstance : Flat T.X.hom) E.linearization.hTriple) →
      dmTorsorActionTriple cover p act O →
      ∃ N : AbsoluteMixedStageModel f hZ hB cover,
        IsTermwiseMixedStage (v := v) X actAtlasCell n neutralCell E a f hB N := by
  intro S T M base hX hS hGX hGS q D act actS m E a f hB P U z u t cover hZ hU
    hP A p e b hb cell sq after actCell n neutralCell C hs ht htriv hroute hlabel O Zcot Xcot iZ iX B hcot htriple
  refine (goodPairTermResolution q a p act O hX hP hZ hGX htriple E).elim ?_
  exact goodPairTermPack (v := v) X E a f hB hP A p e b hb cell sq after actCell n neutralCell C
    hs ht htriv hroute hlabel iZ iX B hcot

/-- For a single fixed multiplicative atlas comparison, descend the
linearized differential separately on each principal cover, retaining
the two term markings and the cotangent comparison. -/
theorem absoluteMixedTermStages {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T.X.hom)),
      ∀ i : ℤ,
        let δ := D.inducedDiagram i X.toStackOver.chowDimension
        let I := EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension
        let B := fun a : I => (absoluteMixedStageBase_smoothAlgebraicStack (q := q) a).1
        ∃ (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
        ActionAtlasMultiplicative (X := M) act
          (stackActionQuotientAtlasMap T X.stack X.action).left actAtlasCell ∧
        ∃ (n : (schemeStack S).toSchPseudofunctor ⟶
            (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
          (neutralCell : ((stackActionQuotientAtlasMap T X.stack X.action).left ≫ q.left :
            M.X.toSchPseudofunctor ⟶
              (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n),
        IsTwoCartesianWithCell q.left n
          (stackActionQuotientAtlasMap T X.stack X.action).left M.toBase neutralCell ∧
        ∀ a : I, ∃ N : AbsoluteMixedStageModel (δ.stage a).left
            ((X.comparisons i).mixedDM a).1 (B a) (a.principalProjection q).left,
          IsTermwiseMixedStage (v := i) X actAtlasCell n neutralCell E a (δ.stage a).left (B a) N := by
  intro S T M base hS hGX hGS q D act ha actS hb m E i δ I B
  obtain ⟨cell, hmul, n, neutralCell, hn, charts⟩ := absoluteMixedMarkedAtlas X act ha i
  refine ⟨cell, hmul, n, neutralCell, hn, ?_⟩
  intro a
  obtain ⟨hP, p, e, sq, after, hs, ht, hη, hr, hlabel⟩ := charts a
  let hZ := ((X.comparisons i).mixedDM a).1
  let U := a.pair.torsorObject
  let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
  let f := (δ.stage a).left
  let cover := (a.principalProjection q).left
  let u : StackInGroupoids.Hom (a.principalCover q).X (schemeStack U.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q a.classifying).left
      (schemeStackMap U.π.left)
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hZ (B a) (B a).nonempty_smoothAtlas.some
  let C := RelativeDmCotangentPresentation.ofSmoothAtlas (f := u) hP hU hU.nonempty_smoothAtlas.some
  let B' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := m.onProduct) hGX hGS hGS.nonempty_smoothAtlas.some
  obtain ⟨b, hb', κ, _, hk, iz⟩ := absoluteMixedStageCotangentIso q a hZ hP (B a) hU
  let : Flat U.E.hom := Stacks.AlgebraicGeometry.flat_of_eq_spec_field U.E.hom k rfl
  have ix := cotangentDescent_isIso_of_flatCell X.isDM.1 hP hS hU
    (schemeStackMap_representableFlat U.E.hom) ht E.underlying.presentation C
  have hcot := absoluteMixedMarkedCotangent (v := i) X act ha actS hb m E a f (B a)
    hP A p e b hb' κ sq after cell C rfl hs hr hmul hk ht (iz A C) ix B'
  let O := a.markedActionOverlap q M act p e after
  have htr := goodPairTripleOfAtlas X a act p e sq after cell hr hmul
  exact goodPairTermModel (v := i) X E a f (B a) hP A p e b hb' κ sq after cell n neutralCell C
    hs ht hη hr hlabel (iz A C) ix B' hcot htr

end HodgeAtoms
