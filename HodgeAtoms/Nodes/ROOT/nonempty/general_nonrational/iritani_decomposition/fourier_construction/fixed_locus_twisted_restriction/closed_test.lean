module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_relation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- A closed condition on points of test families, invariant under
isomorphisms and arbitrary pullback, is detected on rational objects. -/
theorem bigJFixed_closed_test {K : Type} [Field K] [IsAlgClosed K]
    (X : StackOver (Spec (.of K)))
    (A : SmoothAtlas X.X.toSchPseudofunctor) [LocallyOfFiniteType (X.atlasStr A)] :
    let S := Spec (.of K)
    let F := X.X.toSchPseudofunctor
    ∀ (P : ∀ U : Scheme.{0}, F.obj ⟨op U⟩ → Set U),
    (∀ U x, IsClosed (P U x)) →
    (∀ U x y, (x ≅ y) → P U x = P U y) →
    (∀ {U V : Scheme.{0}} (v : V ⟶ U) x, P V ((F.map v.op.toLoc).toFunctor.obj x) = v ⁻¹' P U x) →
    (∀ x, X.str x = 𝟙 S → IsLocalRing.closedPoint K ∈ P S x) →
    ∀ (U : Scheme.{0}) x (z : U), z ∈ P U x := by
  intro S F P cl inv res test
  let a := fun (U : Scheme.{0}) (f : U ⟶ A.U) =>
    (A.map.app ⟨op U⟩).toFunctor.obj (show ULift.{1} (Discrete (U ⟶ A.U)) from ⟨⟨f⟩⟩)
  have ha (U : Scheme.{0}) (f : U ⟶ A.U) : P U (a U f) = f ⁻¹' P A.U (a A.U (𝟙 _)) := by
    rw [← res]
    have e := (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
      (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 _⟩⟩)
    have h : a U (f ≫ 𝟙 _) ≅ (F.map f.op.toLoc).toFunctor.obj (a A.U (𝟙 _)) := e
    rw [Category.comp_id] at h
    exact inv U _ _ h
  have all (z : A.U) : z ∈ P A.U (a A.U (𝟙 _)) := by
    by_contra hn
    obtain ⟨f,hf,h⟩ := (cl A.U (a A.U (𝟙 _))).isOpen_compl.isLocallyClosed.exists_rationalPoint_mem
      (X.atlasStr A) ⟨z,hn⟩
    have m := test (a S f) ((StacksBridge.str_atlasMap X A S f).trans hf)
    rw [ha] at m
    exact h m
  intro U x z
  let L := AlgebraicClosure (U.residueField z)
  let t := Spec (.of L)
  let g : t ⟶ U := Spec.map (CommRingCat.ofHom (algebraMap (U.residueField z) L)) ≫
    U.fromSpecResidueField z
  obtain ⟨f,⟨e⟩⟩ := A.lift_geometricPoint L ((F.map g.op.toLoc).toFunctor.obj x)
  have h : P t (a t f) = g ⁻¹' P U x := (inv t _ _ e).trans (res g x)
  rw [ha] at h
  have m : IsLocalRing.closedPoint L ∈ g ⁻¹' P U x := by rw [← h]; exact all _
  change g (IsLocalRing.closedPoint L) ∈ P U x at m
  have eq : g (IsLocalRing.closedPoint L) = z := U.fromSpecResidueField_apply z _
  rw [eq] at m
  exact m
end HodgeAtoms
