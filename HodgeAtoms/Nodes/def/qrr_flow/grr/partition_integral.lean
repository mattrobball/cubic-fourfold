module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.clopen_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.partition_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- For a connected scheme mapping to a stack partitioned by closed immersions on connected tests, one pullback projects by a fibrewise equivalence and every other pullback has no points. -/
theorem qrrPartitionTest {I : Type*} {Y : StackInGroupoids.{0}}
    (X : I → StackInGroupoids.{0}) (p : ∀ i, StackInGroupoids.Hom (X i) Y)
    (hc : ∀ i, Stack.IsClosedImmersion (p i))
    (h : ∀ V : Scheme.{0}, ConnectedSpace V → ∀ w : Y.toSchPseudofunctor.obj ⟨op V⟩,
      ∃! i, ((p i).app ⟨op V⟩).toFunctor.essImage w)
    {T : Scheme.{0}} [ConnectedSpace T] {Z : StackInGroupoids.{0}}
    (he : Z = schemeStack T) (u : StackInGroupoids.Hom Z Y) :
    ∃ i, (show StackInGroupoids.Hom (twoFibreProductStack u (p i)) Z from
      TauCeti.Stack.twoFiberProduct.fst.{1,0} u (p i)).IsFiberwiseEquiv ∧
      ∀ j, j ≠ i → IsEmpty (StackPoints (twoFibreProductStack u (p j))) := by
  subst Z
  let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T)
  obtain ⟨i,⟨x,⟨k⟩⟩,_⟩ := h T inferInstance ((u.app ⟨op T⟩).toFunctor.obj idT)
  have lift (V : Scheme.{0}) (w : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩) :
      ((p i).app ⟨op V⟩).toFunctor.essImage ((u.app ⟨op V⟩).toFunctor.obj w) := by
    let g : V ⟶ T := Pseudofunctor.ofPresheaf.objEquiv (op V) w
    have ew : w = ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj idT := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      exact (Category.comp_id g).symm
    rw [ew]
    exact ⟨((X i).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x,
      ⟨(Cat.Hom.toNatIso ((p i).naturality g.op.toLoc)).app x ≪≫
        (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso k ≪≫
        ((Cat.Hom.toNatIso (u.naturality g.op.toLoc)).app idT).symm⟩⟩
  refine ⟨i, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr ?_, ?_⟩
  · intro V
    obtain ⟨hf,hu⟩ := isClosedImmersion_fibrewise_fullyFaithful (p i) (hc i) V
    change ((TauCeti.Stack.twoFiberProduct.fst.{1,0} u (p i)).app ⟨op V⟩).toFunctor.IsEquivalence
    refine { full := inferInstance, faithful := inferInstance, essSurj := ⟨?_⟩ }
    intro w
    obtain ⟨y,⟨a⟩⟩ := lift V w
    exact ⟨⟨w,y,a.symm⟩,⟨Iso.refl w⟩⟩
  · intro j hj
    refine ⟨fun z => ?_⟩
    obtain ⟨a,_⟩ := StackPoints.exists_rep z
    obtain ⟨hs,hn⟩ := isSpecOfField_subsingleton a.isSpecOfField
    apply hj
    exact (h a.S inferInstance ((u.app ⟨op a.S⟩).toFunctor.obj a.x.fst)).unique
      ⟨a.x.snd,⟨a.x.iso.symm⟩⟩ (lift _ _)

/-- A partition by finitely many proper closed immersions on connected tests gives flat maps of pure relative dimension zero and the integral test criterion for decomposing Chow groups. -/
theorem qrrPartitionIntegral {I : Type*} [Finite I] {Y : StackOver B₀}
    (X : I → StackOver B₀) (p : ∀ i, StackOver.Hom (X i) Y)
    (hc : ∀ i, Stack.IsClosedImmersion (p i).left)
    (h : ∀ V : Scheme.{0}, ConnectedSpace V → ∀ w : Y.X.toSchPseudofunctor.obj ⟨op V⟩,
      ∃! i, ((p i).left.app ⟨op V⟩).toFunctor.essImage w) :
    (∀ i, IsFlatMorphismDMStacks (p i).left ∧ IsPureRelativeDimensionDMStacks (p i).left 0) ∧
    ∀ Z : Over B₀, IsIntegral Z.left →
      ∀ u : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) Y,
      ∃ i, (StackOver.twoFibreProductFst u (p i)).left.IsFiberwiseEquiv ∧
        ∀ j, j ≠ i → IsEmpty (StackPoints (StackOver.twoFibreProduct u (p j)).X) := by
  refine ⟨fun i => representableOpenImmersion_flat_pure_zero _ (qrrPartitionStacks
    (fun j => (X j).X) (fun j => (p j).left) hc h i), ?_⟩
  intro Z hZ u
  have e : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X = schemeStack Z.left :=
    (StackOver.ofAlgSpace_toOver_left _).trans (ofAlgSpace_ofScheme_eq_schemeStack Z.left)
  exact qrrPartitionTest (fun j => (X j).X) (fun j => (p j).left) hc h e u.left

end HodgeAtoms
