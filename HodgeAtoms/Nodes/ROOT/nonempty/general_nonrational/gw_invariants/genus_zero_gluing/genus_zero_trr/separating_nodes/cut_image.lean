module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.section_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_points
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_cancel
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed

/-! # The node of a gluing exists, and the nodes of a cut form a closed set -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver S₀} {x : StackOver.Hom Q M(Y,n₁,β₁)}
  {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}
/-- The node of a gluing at the object `z`, as a point of the glued curve over the test scheme. -/
local notation "node(" G "," T "," z ")" =>
  (stableMapCurveMark i₁ ((CoGrothendieck.map (Over.Hom.left x)).obj (CoGrothendieck.mk T z))).1 ≫
    OneNodeGlued.left (OneNodeCutGluing.glue G (CoGrothendieck.mk T z))

/-- **The node of a gluing at all objects.** A map to the universal curve is the node of a gluing if at every object
the section it defines is the point where the two pieces are glued. -/
theorem OneNodeCutGluing.isNode_of_values (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    {hM : IsDeligneMumford M(Y,k,β).X} (V : StableMapMarkedCotangentPresentation Y k β hM)
    (A : SectionStack (stableMapCurve Y k β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    [(degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (hA : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y k β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y k β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y k β).1) T g).obj
          (tautologicalCurvePoint Y k β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y k β).obj at(T,m) from s) ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1)
    (ν : StackInGroupoids.Hom Q.X V.U)
    (c : (show Q.X.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor from g.left) ≅ ν.vcomp V.π)
    (h : ∀ (T : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩),
      node(G,T,z) ≫ (stableMapCurve Y k β).map ((CoGrothendieck.ι _ T).map cell(c.hom,T,z)) =
        (A.point at(T,val(ν,T,z))).1) : G.IsNode V ν := by
  refine G.isNode_of_point V ν ⟨c.symm⟩ fun T z ξ hξ s hs hs' => ?_
  let r' : val(g.left,T.left,z) ≅ val(V.π,T.left,val(ν,T.left,z)) :=
    @asIso _ _ _ _ cell(c.hom,T.left,z) (((M(Y,k,β).X.isGroupoid _).all_isIso) _)
  obtain ⟨θ, hθ⟩ := stableMapCurve_map_of_heq hξ r' s node(G,T.left,z)
    (hs'.trans ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq (Category.assoc _ _ _).symm))) (h T.left z)
  exact (hA T.left T.hom ξ s hs _).2 ⟨θ, hθ⟩

/-- **The node of a gluing exists.** The points where two families of stable maps are glued define a map to the
universal curve. -/
theorem OneNodeCutGluing.exists_isNode (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    {hM : IsDeligneMumford M(Y,k,β).X} (V : StableMapMarkedCotangentPresentation Y k β hM) :
    ∃ ν : StackInGroupoids.Hom Q.X V.U, G.IsNode V ν := by
  have := degreeStableMapProperty_isClosed Y k β
  obtain ⟨A, hA⟩ := exists_presentation_sections_iff V
  obtain ⟨ν, c, h⟩ := A.exists_map_of_sections (F := Q.X)
    (show Q.X.toSchPseudofunctor ⟶ M(Y,k,β).X.toSchPseudofunctor from g.left)
    (fun z => node(G,z.base,z.fiber)) (fun z => G.node_base z.base z.fiber) (fun f => G.node_natural f)
  exact ⟨ν, G.isNode_of_values V A hA ν c h⟩

/-- **The nodes of a cut form a closed set.** The points of the universal curve that are nodes of the stable maps in a
cut form a closed set. -/
theorem OneNodeCut.isClosed_range_node (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e)
    {hM : IsDeligneMumford M(Y,k,β).X} {V : StableMapMarkedCotangentPresentation Y k β hM}
    (hU : IsSeparatedDMFiniteType U(V,M(Y,k,β)))
    {ν : StackInGroupoids.Hom (StackOver.twoFibreProduct C.test C.ι).X V.U} (h : C.glue.IsNode V ν) :
    @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology V.U) (Set.range (stackPointsMap ν)) := by
  let R := StackOver.twoFibreProduct C.test C.ι
  have hQ : IsSeparatedDMFiniteType R := twoFibreProduct_dmFiniteType C.matching_dm C.values_dm C.product_dm C.ι C.test
  obtain ⟨c⟩ := h.nonempty_iso
  have hp : C.p.left.vcomp M(Y,k,β).toBase = R.toBase := Over.w C.p
  have hb : ν.vcomp (V.π.vcomp M(Y,k,β).toBase) = R.toBase := by
    refine Eq.trans ?_ hp
    exact hom_schemeStack_eq_of_iso
      ((Bicategory.associator (B := SchPseudofunctor.{0}) ν V.π M(Y,k,β).toBase).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c M(Y,k,β).toBase)
  let n : StackOver.Hom R U(V,M(Y,k,β)) := Over.homMk ν hb
  let ρ : StackOver.Hom U(V,M(Y,k,β)) M(Y,k,β) := Over.homMk V.π rfl
  have p := isProper_of_comp hQ hU C.target_dm n ρ C.p ⟨c⟩ C.proper
  have q := isClosedMap_stackPointsMap_of_isProper hQ hU n p
  have r := q _ (@isClosed_univ _ (dmFiniteTypeProperStacks.pointsTopology R.X))
  rw [Set.image_univ] at r
  exact r

end HodgeAtoms
