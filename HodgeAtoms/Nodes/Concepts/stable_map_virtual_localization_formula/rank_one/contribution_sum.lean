module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.has_comparison
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.Concepts.a33e322483824102c5c221fa
meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_sum_of_eq
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_stack
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.full_arrow
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.coordinate_isogeny.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_resolution_of_eq
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.quotient_points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.restricted_descent
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_presentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.pot_perfect_amplitude_of_has_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

/-!
# The virtual class of a rank-one torus action is the sum of the component contributions
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))
local notation "Tor" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "Spl" => splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

/-- A map isomorphic to a connected component inclusion is one. -/
theorem isStackConnectedComponentInclusion_of_iso {F X : StackInGroupoids.{0}}
    {i j : StackInGroupoids.Hom F X} (e : Cell(F, X; i, j)) {c : ConnectedComponents (StackPoints X)}
    (h : IsStackConnectedComponentInclusion j c) : IsStackConnectedComponentInclusion i c := by
  refine isStackConnectedComponentInclusion_mk
    ((representableOpenImmersion_iff _).mpr (isRepresentableWith_of_iso e.symm
      ((representableOpenImmersion_iff _).mp (isStackConnectedComponentInclusion_open h))))
    ((isClosedImmersion_iff_isRepresentableWith _).mpr (isRepresentableWith_of_iso e.symm
      ((isClosedImmersion_iff_isRepresentableWith _).mp
        (isStackConnectedComponentInclusion_isClosedImmersion h)))) ?_
  rw [stackPointsMap_eq_of_obj_iso i j fun U x =>
    ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op U⟩)).app x⟩]
  exact isStackConnectedComponentInclusion_range_eq h

/-- The whole fixed stack, with its equivariant closed immersion over evaluation, for an action
equal to the given one. The closed immersion of evaluation is supplied separately. -/
theorem exists_fixedStack_inclusion_of_closed (X : AffineEquivariantDMStack ℂ 1)
    (hT : IsSplitTorusOver Tor) (A : CoherentGroupPresheafAction (yonedaGrp.obj Tor) X.stack.val)
    (hA : A = X.action) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    Stack.IsClosedImmersion R.toOriginalOver.left →
    let s := TorusReparametrizations.ofIsogeny (𝟙 Tor) hT (TauCeti.GroupScheme.isIsogeny_id Tor)
    (∀ U : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ)))).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∃ (_ : IsSeparatedDMFiniteType R.stackOver)
      (β : (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val).action ⟶
        A.action),
      Nonempty (Cell(R.stackOver.X, X.toStackOver.X;
        (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
          (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
          X.stack A β).left, R.toOriginalOver.left)) ∧
      Stack.IsClosedImmersion (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
        X.stack A β).left := by
  subst hA
  intro R hclosed s hs
  obtain ⟨hL, β, -, hev, hcl⟩ := exists_fixedStack_closedImmersion_of_closed X R hclosed hs
  exact ⟨hL, β, hev, hcl⟩


/-- The identity followed by a map of stacks over a base is the map. -/
theorem stackOver_id_left_vcomp {S : Scheme.{0}} {M N : StackOver S} (g : StackOver.Hom M N) :
    (𝟙 M.toOver : StackOver.Hom M M).left.vcomp g.left = g.left :=
  Category.id_comp (obj := StackInGroupoids.{0}) g.left

/-- A closed equivariant map from a stack with trivial action, over a given map, is a fixed stack
inclusion for that map. -/
def FixedStackEquivariantInclusion.ofStack {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (L : FppfSliceStack (Spec (CommRingCat.of k)))
    (hL : IsSeparatedDMFiniteType (OnBase L)) (ev : StackOver.Hom (OnBase L) X.toStackOver)
    (β : (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      L.val).action ⟶ X.action.action)
    (hev : Cell((OnBase L).X, X.toStackOver.X;
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))) L
        (trivialCoherentAction (yonedaGrp.obj _) L.val) X.stack X.action β).left, ev.left))
    (hcl : Stack.IsClosedImmersion
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))) L
        (trivialCoherentAction (yonedaGrp.obj _) L.val) X.stack X.action β).left) :
    FixedStackEquivariantInclusion X ev where
  stack := L
  isDM := hL
  comparison := 𝟙 (OnBase L).toOver
  isEquivalence := fun U => inferInstanceAs (𝟭 _).IsEquivalence
  equivariant := β
  overEvaluation := hev ≪≫ eqc
    (CategoryTheory.Category.id_comp (obj := StackInGroupoids.{0}) ev.left).symm
  closed := hcl

/-- The isogeny in coordinates is the stack map of any map equal to the coordinate change followed
by the isogeny. -/
theorem TorusObstructionFixedData.coordinateIsogeny_eq_of_comp {k : Type} [Field k]
    (D : TorusObstructionFixedData k)
    (f : splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1)) ⟶ D.torus.val)
    (h : (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).hom ≫ D.isogeny = f) :
    D.coordinateIsogeny = schemeStackMap f.hom.hom.left := by
  rw [TorusObstructionFixedData.coordinateIsogeny_eq, h]

/-- The commutative ring underlying the field of complex numbers is the usual one. -/
theorem complex_toCommRing : @Field.toCommRing ℂ Complex.instField = Complex.commRing :=
  rfl

section

variable (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T)
  (X : EquivariantDMStack (Spec (CommRingCat.of ℂ)) ⟨T, hT⟩)
  (act : DmStackGroupAction (G := T.X) X.toStackOver.X X.toStackOver.toBase)
  (hact : DmActionRealizesCoherentAction (X := X.stack) act X.action)
  (actS : DmStackGroupAction (G := T.X) (Base ℂ).X (Base ℂ).toBase)
  (hactS : actS.smul = groupSchemeActionProjectionPseudofunctor T.X (Base ℂ))
  (m : EquivariantDmStackMorphism X.toStackOver.X (Base ℂ).X X.toStackOver.toBase (Base ℂ).toBase
    X.toStackOver.toBase act actS)
  (hFlat : Flat T.X.hom)
  (E : EquivariantPerfectObstructionTheory (X := X.toStackOver) (Y := Base ℂ) m X.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
    (groupSchemeActionProduct_isDeligneMumford T X.toStackOver X.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford T (Base ℂ)
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ)))).isAlgebraicStack hFlat)

/-- The truncation of an equivariant obstruction theory of constant ranks. -/
def EquivariantPerfectObstructionTheory.truncatedTheory
    (hP : PerfectAmplitudeComplex X.toStackOver.X X.isDM.1
      (DerivedCategory.Q.obj E.underlying.resolution)) :
    TruncatedEquivariantObstructionTheory (X := X.toStackOver) (Y := Base ℂ) m X.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
      (groupSchemeActionProduct_isDeligneMumford T X.toStackOver X.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford T (Base ℂ)
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ)))).isAlgebraicStack hFlat
      (groupSchemeActionTriple_isDeligneMumford T X.toStackOver X.isDM.1) where
  presentation := E.underlying.presentation
  E := DerivedCategory.Q.obj E.underlying.resolution
  descent := E.sourceDescent
  phi := E.underlying.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _
  perfect := hP
  isoH0 := isIso_homology_zero_comp_truncGEπ _ E.underlying.isoH0
  epiHMinus1 := epi_homology_neg_one_comp_truncGEπ _ E.underlying.epiHMinus1
  equivariant := fun B => dmTruncatedPullback_intertwines _ _ X.isDM.1 _ _ _ _
    ((isEquivariantDerivedHom_iff X.isDM.1 act _ _ _).mp (E.equivariant B))

/-- The fixed data of an equivariant obstruction theory for a stabilizing isogeny from
the split torus of rank one: the whole fixed stack with its equivariant closed immersion, and the
truncated theory. -/
def isogenyObstructionData
    (j : Tor ⟶ T) (hj : TauCeti.GroupScheme.IsIsogeny j) (hTor : IsSplitTorusOver Tor)
    (hP : PerfectAmplitudeComplex X.toStackOver.X X.isDM.1
      (DerivedCategory.Q.obj E.underlying.resolution))
    [IsFiltered (TorusReparametrizations T)]
    (R : ReparametrizedHomotopyFixedData X.stack X.action)
    (hs : ∀ U : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ)))).map
        (R.colimit.cocone.leg (TorusReparametrizations.ofIsogeny j hTor hj))).app ⟨U⟩).toFunctor.IsEquivalence)
    (hL : IsSeparatedDMFiniteType R.stackOver)
    (β : (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val).action ⟶
      (X.action.restrictGroup (yonedaGrp.map j)).action)
    (hev : Cell(R.stackOver.X, X.toStackOver.X;
      (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
        X.stack (X.action.restrictGroup (yonedaGrp.map j)) β).left, R.toOriginalOver.left))
    (hcl : Stack.IsClosedImmersion (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
      (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
      X.stack (X.action.restrictGroup (yonedaGrp.map j)) β).left) :
    TorusObstructionFixedData ℂ where
  torus := ⟨T, hT⟩
  flat := hFlat
  space := X
  action := act
  realizes := hact
  baseAction := actS
  baseAction_trivial := hactS
  structureMap := m
  theory := EquivariantPerfectObstructionTheory.truncatedTheory T hT X act actS m hFlat E hP
  isogeny := j
  isIsogeny := hj
  fixedPresentation := R
  stabilizes := hs
  inclusion := FixedStackEquivariantInclusion.ofStack
    ⟨X.stack, X.action.restrictGroup (yonedaGrp.map j), X.isDM⟩
    R.colimit.stackification.stack hL R.toOriginalOver β hev hcl

/-- The sum formula for the fixed data of a stabilizing isogeny, with a resolved moving part and
the restricted descents given. -/
theorem localizedClass_eq_sum_of_resolution
    (j : Tor ⟶ T) (hj : TauCeti.GroupScheme.IsIsogeny j) (hTor : IsSplitTorusOver Tor)
    (hP : PerfectAmplitudeComplex X.toStackOver.X X.isDM.1
      (DerivedCategory.Q.obj E.underlying.resolution))
    [IsFiltered (TorusReparametrizations T)]
    (R : ReparametrizedHomotopyFixedData X.stack X.action)
    (hs : ∀ U : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ)))).map
        (R.colimit.cocone.leg (TorusReparametrizations.ofIsogeny j hTor hj))).app ⟨U⟩).toFunctor.IsEquivalence)
    (hL : IsSeparatedDMFiniteType R.stackOver)
    (β : (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val).action ⟶
      (X.action.restrictGroup (yonedaGrp.map j)).action)
    (hev : Cell(R.stackOver.X, X.toStackOver.X;
      (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
        X.stack (X.action.restrictGroup (yonedaGrp.map j)) β).left, R.toOriginalOver.left))
    (hcl : Stack.IsClosedImmersion (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
      (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
      X.stack (X.action.restrictGroup (yonedaGrp.map j)) β).left)
    (f : Spl ⟶ T) (hf : (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom ≫ j = f)
    (M : MovingBundleResolution (isogenyObstructionData T hT X act hact actS hactS m hFlat E
      j hj hTor hP R hs hL β hev hcl))
    [Fintype (ConnectedComponents (StackPoints R.stackOver.X))]
    (F : ConnectedComponents (StackPoints R.stackOver.X) →
      FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hF : ∀ c, IsSeparatedDMFiniteType (OnBase (F c)))
    [∀ c, ConnectedSpace (StackPoints (OnBase (F c)).X)]
    (t : ∀ c, (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val).action ⟶
      (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val).action)
    (a : ∀ c, (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val).action ⟶
      (X.action.restrictGroup (yonedaGrp.map j)).action)
    (ha : ∀ c, Nonempty (t c ≫ β ≅ a c))
    (hcomp : ∀ c, IsStackConnectedComponentInclusion (X := R.stackOver.X)
      (coherentActionUnderlyingMap Tor (F c) (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val)
        R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val) (t c)).left c)
    (hp : ∀ c, IsProperMorphismDMStacks (Y := R.stackOver) (hF c) hL
      (coherentActionUnderlyingMap Tor (F c) (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val)
        R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val) (t c)))
    (hq : ∀ c, IsProperMorphismDMStacks (Y := X.toStackOver) (hF c) X.isDM
      (coherentActionUnderlyingMap Tor (F c) (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val)
        X.stack (X.action.restrictGroup (yonedaGrp.map j)) (a c)))
    (desc : ∀ c, EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (Spl).X (hF c).1
      (trivialDmStackGroupAction Spl (F c))
      ((dmStackDerivedPullback (coherentActionUnderlyingMap Tor (F c)
        (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val) X.stack
        (X.action.restrictGroup (yonedaGrp.map j)) (a c)).left X.isDM.1 (hF c).1).obj
          (DerivedCategory.Q.obj E.underlying.resolution))
      (groupSchemeActionProduct_isDeligneMumford Spl (OnBase (F c)) (hF c).1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl (OnBase (F c)) (hF c).1)
      (smallEtaleHasDerivedCategory _))
    (hdesc : ∀ c, IsRestrictedActionGroupoidIso (F := (OnBase (F c)).X) (X := X.toStackOver.X)
      (coherentActionUnderlyingMap Tor (F c)
        (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val) X.stack
        (X.action.restrictGroup (yonedaGrp.map j)) (a c)).left
      (schemeStackMap f.hom.hom.left)
      (actFst (G := T.X) X.toStackOver.toBase) (actFst (G := (Spl).X) (OnBase (F c)).toBase)
      (groupSchemeActionProjectionPseudofunctor T.X X.toStackOver) act.smul
      (groupSchemeActionProjectionPseudofunctor (Spl).X (OnBase (F c)))
      (trivialDmStackGroupAction Spl (F c)).smul X.isDM.1 (hF c).1
      (groupSchemeActionProduct_isDeligneMumford T X.toStackOver X.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford Spl (OnBase (F c)) (hF c).1)
      (DerivedCategory.Q.obj E.underlying.resolution) E.sourceDescent.descentIso
      (desc c).descentIso)
    (x : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (F c) (hF c) 1))
    (hx : ∀ c, AbsoluteRestrictedVirtualLocalizationTerm 1 (F c) (hF c) X.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
      (coherentActionUnderlyingMap Tor (F c)
        (trivialCoherentAction (yonedaGrp.obj Tor) (F c).val) X.stack
        (X.action.restrictGroup (yonedaGrp.map j)) (a c))
      E.underlying.presentation E.underlying.morphism (desc c)
      (trivialEquivariantDMStack (F c) (hF c) 1) (x c)) :
    let X₁ : AffineEquivariantDMStack ℂ 1 :=
      ⟨X.stack, X.action.restrictGroup (yonedaGrp.map j), X.isDM⟩
    ∀ (z : (equivariantChowTotalModule X₁ : Type _))
      (_ : ComponentwiseTruncatedVirtualClass X₁ T j act E.underlying.presentation
        (E.underlying.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
        E.sourceDescent z),
      LocalizedEquivariantChow.tmul X₁ 1 z =
        ∑ c, localizedEquivariantChowPushforward
          (trivialEquivariantDMStack (F c) (hF c) 1) X₁ (a c) (hq c) (x c) := by
  have key := @virtualClass_eq_sum_componentTerms_of_eq ℂ _
    (isogenyObstructionData T hT X act hact actS hactS m hFlat E j hj hTor hP R hs hL β hev hcl)
  dsimp +instances only [complex_toCommRing, isogenyObstructionData,
    EquivariantPerfectObstructionTheory.truncatedTheory, FixedStackEquivariantInclusion.ofStack,
    TorusObstructionFixedData.ambient, TorusObstructionFixedData.fixed,
    TorusObstructionFixedData.mapToAmbient, TorusObstructionFixedData.mapToFixed,
    TorusObstructionFixedData.DescentOn, TorusObstructionFixedData.complexOn,
    TorusObstructionFixedData.equivariantInclusion, EquivariantDMStack.restrictGroup] at key
  exact fun z hz => @key M f hf E.underlying.morphism rfl ‹_› F hF ‹_› t a ha hcomp hp hq desc
    hdesc x hx z hz

end

section

variable (X : AffineEquivariantDMStack ℂ 1)
  (act : DmStackGroupAction (G := (Tor).X) X.toStackOver.X X.toStackOver.toBase)
  (hact : DmActionRealizesCoherentAction (X := X.stack) act X.action)
  (actS : DmStackGroupAction (G := (Tor).X) (Base ℂ).X (Base ℂ).toBase)
  (hactS : actS.smul = groupSchemeActionProjectionPseudofunctor (Tor).X (Base ℂ))
  (m : EquivariantDmStackMorphism X.toStackOver.X (Base ℂ).X X.toStackOver.toBase (Base ℂ).toBase
    X.toStackOver.toBase act actS)
  (hFlat : Flat (Tor).X.hom)
  (E : EquivariantPerfectObstructionTheory (X := X.toStackOver) (Y := Base ℂ) m X.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
    (groupSchemeActionProduct_isDeligneMumford Tor X.toStackOver X.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford Tor (Base ℂ)
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ)))).isAlgebraicStack hFlat)

/-- The fixed data for the identity of the torus have a resolved moving part as soon as the fixed
stack has coherent cells along the coordinates of the torus. -/
theorem nonempty_movingResolution_identity (hT : IsSplitTorusOver Tor)
    (hP : PerfectAmplitudeComplex X.toStackOver.X X.isDM.1
      (DerivedCategory.Q.obj E.underlying.resolution))
    [IsFiltered (TorusReparametrizations Tor)]
    (R : ReparametrizedHomotopyFixedData X.stack X.action)
    (hs : ∀ U : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ)))).map
        (R.colimit.cocone.leg (TorusReparametrizations.ofIsogeny (𝟙 Tor) hT
          (TauCeti.GroupScheme.isIsogeny_id Tor)))).app ⟨U⟩).toFunctor.IsEquivalence)
    (hL : IsSeparatedDMFiniteType R.stackOver)
    (β : (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val).action ⟶
      (X.action.restrictGroup (yonedaGrp.map (𝟙 Tor))).action)
    (hev : Cell(R.stackOver.X, X.toStackOver.X;
      (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
        X.stack (X.action.restrictGroup (yonedaGrp.map (𝟙 Tor))) β).left, R.toOriginalOver.left))
    (hcl : Stack.IsClosedImmersion (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
      (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
      X.stack (X.action.restrictGroup (yonedaGrp.map (𝟙 Tor))) β).left)
    (θ : Cell((groupSchemeActionProduct (Tor).X X.toStackOver).X, X.toStackOver.X;
      (coherentActionMorphism (X.action.restrictGroup (yonedaGrp.map (𝟙 Tor)))).left, act.smul))
    (hC : HasChangeGroupCells (G := Spl) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom
      (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
        (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val) X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 Tor))) β) act
      (coherentFixingCell Tor R.colimit.stackification.stack X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 Tor))) β) θ) :
    Nonempty (MovingBundleResolution (isogenyObstructionData Tor hT X act hact actS hactS m hFlat E
      (𝟙 Tor) (TauCeti.GroupScheme.isIsogeny_id Tor) hT hP R hs hL β hev hcl)) := by
  obtain ⟨desc₀, hd₀, V, hV⟩ := hC.exists_presentation (hF := hL.1)
    (hGF := groupSchemeActionProduct_isDeligneMumford Spl
      (OnBase R.colimit.stackification.stack) hL.1)
    E.underlying (groupSchemeActionTriple_isDeligneMumford Spl _ hL.1) E.linearization
    E.sourceDescent E.presentationSquare
  exact MovingBundleResolution.nonempty_of_eq
    (isogenyObstructionData Tor hT X act hact actS hactS m hFlat E
      (𝟙 Tor) (TauCeti.GroupScheme.isIsogeny_id Tor) hT hP R hs hL β hev hcl)
    (coherentActionUnderlyingMap Tor R.colimit.stackification.stack
      (trivialCoherentAction (yonedaGrp.obj Tor) R.colimit.stackification.stack.val)
      X.stack (X.action.restrictGroup (yonedaGrp.map (𝟙 Tor))) β)
    (TorusObstructionFixedData.underlyingInclusion_spec _)
    (schemeStackMap (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom.left)
    (TorusObstructionFixedData.coordinateIsogeny_eq_of_comp
      (isogenyObstructionData Tor hT X act hact actS hactS m hFlat E
      (𝟙 Tor) (TauCeti.GroupScheme.isIsogeny_id Tor) hT hP R hs hL β hev hcl)
      (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom (Category.comp_id _))
    desc₀ (hd₀.isRestricted _ rfl) V hV

include hact hactS in
/-- For the action restricted along the identity, the virtual class is the sum of the pushforwards
of any coherent contributions of the components of the fixed stack. The closed immersion of evaluation is supplied separately. -/
theorem localizedClass_eq_sum_contributions_restrictId_of_closed (hT : IsSplitTorusOver Tor)
    {r₁ r₀ : ℕ} (hr : E.underlying.HasRanks r₁ r₀) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    Stack.IsClosedImmersion R.toOriginalOver.left →
    let s := TorusReparametrizations.ofIsogeny (𝟙 Tor) hT (TauCeti.GroupScheme.isIsogeny_id Tor)
    (∀ U : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ)))).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    let X₁ : AffineEquivariantDMStack ℂ 1 :=
      ⟨X.stack, X.action.restrictGroup (yonedaGrp.map (𝟙 Tor)), X.isDM⟩
    ∀ [Fintype (ConnectedComponents (StackPoints R.stackOver.X))]
      (I : ∀ c, FixedComponentLocalizationInclusion X₁ R.toOriginalOver c)
      (actStrict : StrictSliceGroupAction Tor X.stack.val)
      (_ : HasStrictCoherentComparison X₁.stack X₁.action actStrict act)
      (x : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (I c).stack (I c).isDM 1))
      (_ : ∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
        X₁.action actStrict act
        (groupSchemeActionProduct_isDeligneMumford Tor X.toStackOver X.isDM.1) (I c).equivariant
        E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso
        (trivialEquivariantDMStack (I c).stack (I c).isDM 1) (x c))
      (z : (equivariantChowTotalModule X₁ : Type _))
      (_ : ComponentwiseTruncatedVirtualClass X₁ Tor (𝟙 Tor) act E.underlying.presentation
        (E.underlying.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
        E.sourceDescent z),
      LocalizedEquivariantChow.tmul X₁ 1 z =
        ∑ c, localizedEquivariantChowPushforward
          (trivialEquivariantDMStack (I c).stack (I c).isDM 1) X₁ (I c).equivariant (I c).proper
          (x c) := by
  intro R hclosed s hs X₁ _ I actStrict hcmp x hx z hz
  have := (torusReparametrizations_isFiltered hT).1
  obtain ⟨hL, β, ⟨hev⟩, hcl⟩ := exists_fixedStack_inclusion_of_closed X hT X₁.action
    (CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id Tor X.action) R hclosed hs
  obtain ⟨θ, -, hcells⟩ := (hasStrictCoherentComparison_iff X.stack X₁.action actStrict
    act).mp hcmp
  have hP : PerfectAmplitudeComplex X.toStackOver.X X.isDM.1
      (DerivedCategory.Q.obj E.underlying.resolution) :=
    pot_perfectAmplitudeComplex_of_hasRanks X.isDM (fieldBase_smoothAlgebraicStackOfDimension ℂ)
      (StackOver.Hom.mk' X.toStackOver.toBase (fun _ _ => rfl)) E.underlying hr
  obtain ⟨M⟩ := nonempty_movingResolution_identity X act hact actS hactS m hFlat E hT hP R hs hL
    β hev hcl θ
    (hcells Spl (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom inferInstance
      R.colimit.stackification.stack β)
  have ht := fun c => exists_trivialAction_factor hT (I c).stack R.colimit.stackification.stack
    X.stack X.isDM.1 X.isDM.2.1 X₁.action (I c).component (I c).equivariant β
    ((I c).overEvaluation ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
      (I c).component.left hev.symm)
  choose t ht₁ ht₂ using ht
  have hcomp := fun c => isStackConnectedComponentInclusion_of_iso (ht₂ c).some (I c).isComponent
  have : ∀ c, ConnectedSpace (StackPoints (OnBase (I c).stack).X) :=
    fun c => fixedComponent_connectedSpace (I c).component.left c (I c).isComponent
  choose θ' desc hd hterm using fun c => (hx c).exists_restrictedDescent E.sourceDescent
  exact localizedClass_eq_sum_of_resolution Tor hT X act hact actS hactS m hFlat E (𝟙 Tor)
    (TauCeti.GroupScheme.isIsogeny_id Tor) hT hP R hs hL β hev hcl
    (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom (Category.comp_id _) M (fun c => (I c).stack) (fun c => (I c).isDM) t (fun c => (I c).equivariant) ht₁ hcomp
    (fun c => isProperMorphismDMStacks_of_isClosedImmersion (I c).isDM hL _
      (isStackConnectedComponentInclusion_isClosedImmersion (hcomp c)))
    (fun c => (I c).proper) desc
    (fun c => (hd c).isRestricted _ rfl) x hterm z hz


end

end HodgeAtoms
