module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.diagonal_stack_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.diagonal_field_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Pulling back the ambient diagonal complement removes precisely the target diagonal. -/
@[blueprint "evaluation_diagonal_complement"]
theorem evaluationDiagonalComplement
    {B : Scheme.{0}} {Y P : Over B} [IsSeparated P.hom]
    (i : Y ⟶ P) [IsClosedImmersion i.left] :
    let ambient := P.left
    let ambientToBase := P.hom
    let Prod : Scheme.{0} := pullback ambientToBase ambientToBase
    let ambientDiagonal : ambient ⟶ Prod := pullback.diagonal ambientToBase
    let ambientOpen : Prod.Opens := ⟨(Set.range ambientDiagonal)ᶜ,
      isOpen_compl_iff.mpr ambientDiagonal.isClosedEmbedding.isClosed_range⟩
    let embedding := i.left
    let hi := Over.w i
    let X2 := schemePower Y 2
    let i2 : X2.left ⟶ Prod :=
      pullback.lift
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding)
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding)
        ((Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) embedding ambientToBase).trans
          ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) hi).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
              ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
                ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) hi.symm).trans
                  (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) embedding
                    ambientToBase).symm)))))
    let diagX : Y.left ⟶ X2.left := (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left
    let UXX : X2.left.Opens := i2 ⁻¹ᵁ ambientOpen
    let X2Stack : StackOver B :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let UXXStack : StackOver B :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    Disjoint (UXX : Set X2.left) (Set.range diagX) ∧
    ∀ (M : StackOver B) (ev : StackOver.Hom M X2Stack),
      let U := StackOver.twoFibreProduct ev openMapXX
      let j := StackOver.twoFibreProductFst ev openMapXX
      (∃ (Z : ClosedSubstack M.X),
        let Zc := Z.openComplement M
        ∃ (eU : StackOver.Hom Zc.1 U),
          (∀ T : Scheme.{0}, (eU.left.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
          Nonempty
            ((show Zc.1.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from
                Pseudofunctor.StrongTrans.vcomp eU.left j.left) ≅ Zc.2.left) ∧
          ∀ (T : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
            Z.objects.prop ⟨op T⟩ x →
              ∃ p : T ⟶ Y.left,
                p ≫ diagX = pt (yoneda.obj X2.left) ((ev.left.app ⟨op T⟩).toFunctor.obj x)) ∧
      (∀ (K : Type) [Field K]
        (x : M.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        (¬ ∃ u : U.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩,
          Nonempty ((j.left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj u ≅ x)) →
        ∃ p : Spec (CommRingCat.of K) ⟶ Y.left,
          p ≫ diagX =
            pt (yoneda.obj X2.left)
              ((ev.left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj x)) := by
  let ambient := P.left
  let ambientToBase := P.hom
  let Prod : Scheme.{0} := pullback ambientToBase ambientToBase
  let ambientDiagonal : ambient ⟶ Prod := pullback.diagonal ambientToBase
  let ambientOpen : Prod.Opens := ⟨(Set.range ambientDiagonal)ᶜ,
    isOpen_compl_iff.mpr ambientDiagonal.isClosedEmbedding.isClosed_range⟩
  let embedding := i.left
  let hi := Over.w i
  let X2 := schemePower Y 2
  let i2 : X2.left ⟶ Prod :=
    pullback.lift
      (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding)
      (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding)
      ((Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) embedding ambientToBase).trans
        ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) hi).trans
          ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
              ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) hi.symm).trans
                (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) embedding
                  ambientToBase).symm)))))
  let diagX : Y.left ⟶ X2.left := (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left
  let UXX : X2.left.Opens := i2 ⁻¹ᵁ ambientOpen
  constructor
  · -- A point on Y's diagonal maps to the ambient diagonal under the immersion.
    rw [Set.disjoint_left]
    intro x hxU hxdiag
    obtain ⟨y, hy⟩ := Set.mem_range.mp hxdiag
    rw [← hy] at hxU
    apply hxU
    refine Set.mem_range.mpr ⟨embedding y, ?_⟩
    have hπ₀ : diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0 = 𝟙 Y.left := by
      change WidePullback.lift Y.hom (fun _ : Fin 2 => Over.Hom.left (𝟙 Y)) _ ≫
        WidePullback.π (fun _ : Fin 2 => Y.hom) 0 = 𝟙 Y.left
      rw [WidePullback.lift_π]
      simp
    have hπ₁ : diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1 = 𝟙 Y.left := by
      change WidePullback.lift Y.hom (fun _ : Fin 2 => Over.Hom.left (𝟙 Y)) _ ≫
        WidePullback.π (fun _ : Fin 2 => Y.hom) 1 = 𝟙 Y.left
      rw [WidePullback.lift_π]
      simp
    have hbase :
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding) ≫ ambientToBase =
          (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding) ≫ ambientToBase :=
      ((Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) embedding ambientToBase).trans
        ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) hi).trans
          ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
              ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) hi.symm).trans
                (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) embedding
                  ambientToBase).symm)))))
    have hfst : i2 ≫ pullback.fst ambientToBase ambientToBase =
        WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding := by
      dsimp [i2]
      exact pullback.lift_fst _ _ hbase
    have hsnd : i2 ≫ pullback.snd ambientToBase ambientToBase =
        WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding := by
      dsimp [i2]
      exact pullback.lift_snd _ _ hbase
    have hdiag : diagX ≫ i2 = embedding ≫ ambientDiagonal := by
      apply pullback.hom_ext
      · calc
          (diagX ≫ i2) ≫ pullback.fst ambientToBase ambientToBase =
              diagX ≫ (i2 ≫ pullback.fst ambientToBase ambientToBase) := Category.assoc _ _ _
          _ = diagX ≫ (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding) := by
            exact congrArg (fun f => diagX ≫ f) hfst
          _ = (diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0) ≫ embedding :=
            (Category.assoc _ _ _).symm
          _ = (𝟙 Y.left) ≫ embedding := by rw [hπ₀]
          _ = embedding := Category.id_comp _
          _ = embedding ≫ (𝟙 ambient) := (Category.comp_id _).symm
          _ = embedding ≫ (ambientDiagonal ≫ pullback.fst ambientToBase ambientToBase) := by
            rw [pullback.diagonal_fst]
          _ = (embedding ≫ ambientDiagonal) ≫ pullback.fst ambientToBase ambientToBase :=
            (Category.assoc _ _ _).symm
      · calc
          (diagX ≫ i2) ≫ pullback.snd ambientToBase ambientToBase =
              diagX ≫ (i2 ≫ pullback.snd ambientToBase ambientToBase) := Category.assoc _ _ _
          _ = diagX ≫ (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding) := by
            exact congrArg (fun f => diagX ≫ f) hsnd
          _ = (diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1) ≫ embedding :=
            (Category.assoc _ _ _).symm
          _ = (𝟙 Y.left) ≫ embedding := by rw [hπ₁]
          _ = embedding := Category.id_comp _
          _ = embedding ≫ (𝟙 ambient) := (Category.comp_id _).symm
          _ = embedding ≫ (ambientDiagonal ≫ pullback.snd ambientToBase ambientToBase) := by
            rw [pullback.diagonal_snd]
          _ = (embedding ≫ ambientDiagonal) ≫ pullback.snd ambientToBase ambientToBase :=
            (Category.assoc _ _ _).symm
    exact (congrArg (fun f : Y.left ⟶ Prod => f y) hdiag).symm
  · classical
    intro M ev
    dsimp
    constructor
    · exact evaluationDiagonalComplementStackClause i M ev
    · exact evaluationDiagonalComplementFieldClause i M ev

end HodgeAtoms
