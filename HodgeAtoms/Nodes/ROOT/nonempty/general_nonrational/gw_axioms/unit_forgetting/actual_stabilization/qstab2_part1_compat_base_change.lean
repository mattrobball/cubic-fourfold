module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.pullback_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fibre_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.FibrePowerBaseChange
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

@[blueprint "qstab2_part1_compat_base_change"]
theorem qstab2Part1CompatBaseChange
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hn : 0 < n)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hζ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
        ζ.obj.of.obj.curve.marking i)
    (hfiber : IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase) :
    (∀ (T : Over (Spec (.of ℂ))) (a : T ⟶ S),
      let ξT := ((HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).map
        a.op.toLoc).toFunctor.obj ξ
      let ζT := ((HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).map
        a.op.toLoc).toFunctor.obj ζ
      let r : ξT.obj.of.obj.curve.total ⟶ ζT.obj.of.obj.curve.total :=
        Limits.pullback.map ξ.obj.of.obj.curve.toBase a.left
          ζ.obj.of.obj.curve.toBase a.left ρ (𝟙 _) (𝟙 _)
          (by simpa using hbase.symm) (by simp)
      HodgeAtoms.Stack.homologicalDegreeSubstackCondition
        V.scheme V.structureMap (n - 1) T ζT.obj β ∧
      ∃ (hrbase : r ≫ ζT.obj.of.obj.curve.toBase = ξT.obj.of.obj.curve.toBase),
        r ≫ ζT.obj.of.obj.map = ξT.obj.of.obj.map ∧
        (∀ i : Fin (n - 1),
          ξT.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ r =
            ζT.obj.of.obj.curve.marking i) ∧
        IsForgottenMarkFiberContraction ξT.obj.of.obj ζT.obj.of.obj ⟨0, hn⟩ r hrbase) := by
  intro T a
  set ξT := ((HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).map
    a.op.toLoc).toFunctor.obj ξ with hξTdef
  set ζT := ((HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).map
    a.op.toLoc).toFunctor.obj ζ with hζTdef
  set τa : Limits.pullback (Limits.pullback.snd V.structureMap S.hom) a.left ⟶
      Limits.pullback V.structureMap T.hom :=
    Limits.pullback.map (Limits.pullback.snd V.structureMap S.hom) a.left
      V.structureMap T.hom (Limits.pullback.fst V.structureMap S.hom) (𝟙 _) S.hom
      (by simp [Limits.pullback.condition]) (by simp) with hτdef
  set r : ξT.obj.of.obj.curve.total ⟶ ζT.obj.of.obj.curve.total :=
    Limits.pullback.map ξ.obj.of.obj.curve.toBase a.left
      ζ.obj.of.obj.curve.toBase a.left ρ (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp) with hrdef
  have hξobj : ξT.obj.of.obj =
      (ξ.obj.of.obj.pullback a.left).postcomp τa (by simp [hτdef]) := rfl
  have hζobj : ζT.obj.of.obj =
      (ζ.obj.of.obj.pullback a.left).postcomp τa (by simp [hτdef]) := rfl
  have hξcurve : ξT.obj.of.obj.curve = ξ.obj.of.obj.curve.pullback a.left := by
    rw [hξobj]; simp
  have hζcurve : ζT.obj.of.obj.curve = ζ.obj.of.obj.curve.pullback a.left := by
    rw [hζobj]; simp
  have hξtoBase : ξT.obj.of.obj.curve.toBase =
      Limits.pullback.snd ξ.obj.of.obj.curve.toBase a.left := rfl
  have hζtoBase : ζT.obj.of.obj.curve.toBase =
      Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left := rfl
  have hξmap : ξT.obj.of.obj.map =
      (ξ.obj.of.obj.pullback a.left).map ≫ τa := rfl
  have hζmap : ζT.obj.of.obj.map =
      (ζ.obj.of.obj.pullback a.left).map ≫ τa := rfl
  have hξmark : ∀ j, ξT.obj.of.obj.curve.marking j =
      (ξ.obj.of.obj.curve.pullback a.left).marking j := fun j => rfl
  have hζmark : ∀ j, ζT.obj.of.obj.curve.marking j =
      (ζ.obj.of.obj.curve.pullback a.left).marking j := fun j => rfl
  -- Degree condition: transfer through the degree object property, closed under map.
  have : AlgebraicGeometry.IsGrothendieckProjective V.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  have hdegS : (HodgeAtoms.Stack.markedMapDegreeObjectProperty V.structureMap (n - 1) β).prop
      (LocallyDiscrete.mk (op S)) ζ.obj :=
    (HodgeAtoms.Stack.homologicalDegreeSubstackCondition_iff V.scheme V.structureMap (n - 1) S
      ζ.obj β).1 hζ
  obtain ⟨hPull, -, -, -⟩ := HodgeAtoms.Stack.homdeg_base_closure V (n - 1) β
  have hdegT : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap (n - 1) T ζT.obj β :=
    (HodgeAtoms.Stack.homologicalDegreeSubstackCondition_iff V.scheme V.structureMap (n - 1) T
      ζT.obj β).2 (hPull.map_obj hdegS a.op.toLoc)
  -- Base, map and shifted markings of the pulled-back contraction morphism.
  have hτfst : τa ≫ Limits.pullback.fst V.structureMap T.hom =
      Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left ≫
        Limits.pullback.fst V.structureMap S.hom := by
    rw [hτdef]; exact Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
  have hτsnd : τa ≫ Limits.pullback.snd V.structureMap T.hom =
      Limits.pullback.snd (Limits.pullback.snd V.structureMap S.hom) a.left := by
    rw [hτdef]
    simpa using (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _ :
      Limits.pullback.map (Limits.pullback.snd V.structureMap S.hom) a.left
        V.structureMap T.hom (Limits.pullback.fst V.structureMap S.hom) (𝟙 _) S.hom
        (by simp [Limits.pullback.condition]) (by simp) ≫
        Limits.pullback.snd V.structureMap T.hom =
        (𝟙 T.left) ≫ Limits.pullback.snd (Limits.pullback.snd V.structureMap S.hom) a.left)
  have hrfst : r ≫ Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left =
      Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫ ρ := by
    rw [hrdef]; exact Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
  have hrsnd : r ≫ Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left =
      Limits.pullback.snd ξ.obj.of.obj.curve.toBase a.left := by
    rw [hrdef]
    show Limits.pullback.map ξ.obj.of.obj.curve.toBase a.left
        ζ.obj.of.obj.curve.toBase a.left ρ (𝟙 _) (𝟙 _) (by simpa using hbase.symm) (by simp) ≫
        Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left =
      Limits.pullback.snd ξ.obj.of.obj.curve.toBase a.left
    simpa only [CategoryTheory.Category.comp_id] using
      (Stacks.CategoryTheory.Limits.pullback.map_snd ξ.obj.of.obj.curve.toBase a.left ζ.obj.of.obj.curve.toBase a.left
        ρ (𝟙 _) (𝟙 _) (by simp [hbase]) (by simp))
  have hpbfst : ∀ {m : ℕ} (F : PrestableMap (Limits.pullback.snd V.structureMap S.hom) m),
      (F.pullback a.left).map ≫
          Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left =
        Limits.pullback.fst F.curve.toBase a.left ≫ F.map :=
    fun F => F.pullback_map_fst a.left
  have hpbsnd : ∀ {m : ℕ} (F : PrestableMap (Limits.pullback.snd V.structureMap S.hom) m),
      (F.pullback a.left).map ≫
          Limits.pullback.snd (Limits.pullback.snd V.structureMap S.hom) a.left =
        Limits.pullback.snd F.curve.toBase a.left :=
    fun F => (F.pullback a.left).w
  have hmarkfst : ∀ {m : ℕ} (C : PointedPrestableFamily S.left m) (j : Fin m),
      (C.pullback a.left).marking j ≫ Limits.pullback.fst C.toBase a.left =
        a.left ≫ C.marking j :=
    fun C j => by exact C.pullback_marking_fst a.left j
  have hmarksnd : ∀ {m : ℕ} (C : PointedPrestableFamily S.left m) (j : Fin m),
      (C.pullback a.left).marking j ≫ Limits.pullback.snd C.toBase a.left =
        𝟙 T.left :=
    fun C j => by exact C.pullback_marking_snd a.left j
  have hrbase : r ≫ ζT.obj.of.obj.curve.toBase = ξT.obj.of.obj.curve.toBase := by
    rw [hζtoBase, hξtoBase]; exact hrsnd
  have hmapT : r ≫ ζT.obj.of.obj.map = ξT.obj.of.obj.map := by
    rw [hξmap, hζmap]
    apply Limits.pullback.hom_ext (f := V.structureMap) (g := T.hom)
    · have hL : (r ≫ (ζ.obj.of.obj.pullback a.left).map ≫ τa) ≫
          Limits.pullback.fst V.structureMap T.hom =
          Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
            ξ.obj.of.obj.map ≫ Limits.pullback.fst V.structureMap S.hom := by
        have s1 : (r ≫ (ζ.obj.of.obj.pullback a.left).map ≫ τa) ≫
              Limits.pullback.fst V.structureMap T.hom =
            r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.fst V.structureMap T.hom) :=
          (CategoryTheory.Category.assoc _ _ _).trans
            (congrArg (r ≫ ·) (CategoryTheory.Category.assoc _ _ _))
        have s2 : r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.fst V.structureMap T.hom) =
            r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              (Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left ≫
                Limits.pullback.fst V.structureMap S.hom) :=
          congrArg (r ≫ ·)
            (congrArg ((ζ.obj.of.obj.pullback a.left).map ≫ ·) hτfst)
        have s3 : r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              (Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left ≫
                Limits.pullback.fst V.structureMap S.hom) =
            r ≫ ((ζ.obj.of.obj.pullback a.left).map ≫
              Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left) ≫
              Limits.pullback.fst V.structureMap S.hom :=
          congrArg (r ≫ ·) (CategoryTheory.Category.assoc _ _ _).symm
        have s4 : r ≫ ((ζ.obj.of.obj.pullback a.left).map ≫
              Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left) ≫
              Limits.pullback.fst V.structureMap S.hom =
            r ≫ (Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left ≫
              ζ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom :=
          congrArg (r ≫ ·)
            (congrArg (· ≫ Limits.pullback.fst V.structureMap S.hom) (hpbfst ζ.obj.of.obj))
        have s5 : r ≫ (Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left ≫
              ζ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom =
            ((r ≫ Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left) ≫
              ζ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom :=
          (CategoryTheory.Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ Limits.pullback.fst V.structureMap S.hom)
              (CategoryTheory.Category.assoc _ _ _).symm)
        have s6 : ((r ≫ Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left) ≫
              ζ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom =
            ((Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫ ρ) ≫
              ζ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom :=
          congrArg (· ≫ Limits.pullback.fst V.structureMap S.hom)
            (congrArg (· ≫ ζ.obj.of.obj.map) hrfst)
        have s7 : ((Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫ ρ) ≫
              ζ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom =
            (Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
              ξ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom :=
          congrArg (· ≫ Limits.pullback.fst V.structureMap S.hom)
            ((CategoryTheory.Category.assoc _ _ _).trans
              (congrArg (Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫ ·) hmap))
        have s8 : (Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
              ξ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom =
            Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
              ξ.obj.of.obj.map ≫ Limits.pullback.fst V.structureMap S.hom :=
          CategoryTheory.Category.assoc _ _ _
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))
      have hR : ((ξ.obj.of.obj.pullback a.left).map ≫ τa) ≫
            Limits.pullback.fst V.structureMap T.hom =
          Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
            ξ.obj.of.obj.map ≫ Limits.pullback.fst V.structureMap S.hom := by
        have s1 : ((ξ.obj.of.obj.pullback a.left).map ≫ τa) ≫
              Limits.pullback.fst V.structureMap T.hom =
            (ξ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.fst V.structureMap T.hom) :=
          CategoryTheory.Category.assoc _ _ _
        have s2 : (ξ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.fst V.structureMap T.hom) =
            (ξ.obj.of.obj.pullback a.left).map ≫
              (Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left ≫
                Limits.pullback.fst V.structureMap S.hom) :=
          congrArg ((ξ.obj.of.obj.pullback a.left).map ≫ ·) hτfst
        have s3 : (ξ.obj.of.obj.pullback a.left).map ≫
              (Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left ≫
                Limits.pullback.fst V.structureMap S.hom) =
            ((ξ.obj.of.obj.pullback a.left).map ≫
              Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left) ≫
              Limits.pullback.fst V.structureMap S.hom :=
          (CategoryTheory.Category.assoc _ _ _).symm
        have s4 : ((ξ.obj.of.obj.pullback a.left).map ≫
              Limits.pullback.fst (Limits.pullback.snd V.structureMap S.hom) a.left) ≫
              Limits.pullback.fst V.structureMap S.hom =
            (Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
              ξ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom :=
          congrArg (· ≫ Limits.pullback.fst V.structureMap S.hom) (hpbfst ξ.obj.of.obj)
        have s5 : (Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
              ξ.obj.of.obj.map) ≫ Limits.pullback.fst V.structureMap S.hom =
            Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫
              ξ.obj.of.obj.map ≫ Limits.pullback.fst V.structureMap S.hom :=
          CategoryTheory.Category.assoc _ _ _
        exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
      exact hL.trans hR.symm
    · have hL : (r ≫ (ζ.obj.of.obj.pullback a.left).map ≫ τa) ≫
          Limits.pullback.snd V.structureMap T.hom =
          Limits.pullback.snd ξ.obj.of.obj.curve.toBase a.left := by
        have s1 : (r ≫ (ζ.obj.of.obj.pullback a.left).map ≫ τa) ≫
              Limits.pullback.snd V.structureMap T.hom =
            r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.snd V.structureMap T.hom) :=
          (CategoryTheory.Category.assoc _ _ _).trans
            (congrArg (r ≫ ·) (CategoryTheory.Category.assoc _ _ _))
        have s2 : r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.snd V.structureMap T.hom) =
            r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              Limits.pullback.snd (Limits.pullback.snd V.structureMap S.hom) a.left :=
          congrArg (r ≫ ·)
            (congrArg ((ζ.obj.of.obj.pullback a.left).map ≫ ·) hτsnd)
        have s3 : r ≫ (ζ.obj.of.obj.pullback a.left).map ≫
              Limits.pullback.snd (Limits.pullback.snd V.structureMap S.hom) a.left =
            r ≫ Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left :=
          congrArg (r ≫ ·) (hpbsnd ζ.obj.of.obj)
        exact s1.trans (s2.trans (s3.trans hrsnd))
      have hR : ((ξ.obj.of.obj.pullback a.left).map ≫ τa) ≫
            Limits.pullback.snd V.structureMap T.hom =
          Limits.pullback.snd ξ.obj.of.obj.curve.toBase a.left := by
        have s1 : ((ξ.obj.of.obj.pullback a.left).map ≫ τa) ≫
              Limits.pullback.snd V.structureMap T.hom =
            (ξ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.snd V.structureMap T.hom) :=
          CategoryTheory.Category.assoc _ _ _
        have s2 : (ξ.obj.of.obj.pullback a.left).map ≫
              (τa ≫ Limits.pullback.snd V.structureMap T.hom) =
            (ξ.obj.of.obj.pullback a.left).map ≫
              Limits.pullback.snd (Limits.pullback.snd V.structureMap S.hom) a.left :=
          congrArg ((ξ.obj.of.obj.pullback a.left).map ≫ ·) hτsnd
        exact s1.trans (s2.trans (hpbsnd ξ.obj.of.obj))
      exact hL.trans hR.symm
  have hmarksT : ∀ i : Fin (n - 1),
      ξT.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ r =
        ζT.obj.of.obj.curve.marking i := by
    intro i
    rw [hξmark, hζmark]
    apply Limits.pullback.hom_ext (f := ζ.obj.of.obj.curve.toBase) (g := a.left)
    · have hm1 : ((ξ.obj.of.obj.curve.pullback a.left).marking
            (Fin.cast (by omega) i.succ) ≫ r) ≫
          Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left =
          (ζ.obj.of.obj.curve.pullback a.left).marking i ≫
            Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left := by
        have s1 : ((ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫ r) ≫
              Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left =
            (ξ.obj.of.obj.curve.pullback a.left).marking
                (Fin.cast (by omega) i.succ) ≫
              (r ≫ Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left) :=
          CategoryTheory.Category.assoc _ _ _
        have s2 : (ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫
              (r ≫ Limits.pullback.fst ζ.obj.of.obj.curve.toBase a.left) =
            (ξ.obj.of.obj.curve.pullback a.left).marking
                (Fin.cast (by omega) i.succ) ≫
              (Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫ ρ) :=
          congrArg
            ((ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫ ·) hrfst
        have s3 : (ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫
              (Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left ≫ ρ) =
            ((ξ.obj.of.obj.curve.pullback a.left).marking
                (Fin.cast (by omega) i.succ) ≫
              Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left) ≫ ρ :=
          (CategoryTheory.Category.assoc _ _ _).symm
        have s4 : ((ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫
              Limits.pullback.fst ξ.obj.of.obj.curve.toBase a.left) ≫ ρ =
            (a.left ≫ ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ)) ≫ ρ :=
          congrArg (· ≫ ρ) (hmarkfst ξ.obj.of.obj.curve _)
        have s5 : (a.left ≫ ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ)) ≫ ρ =
            a.left ≫ (ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ) :=
          CategoryTheory.Category.assoc _ _ _
        have s6 : a.left ≫ (ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ) =
            a.left ≫ ζ.obj.of.obj.curve.marking i :=
          congrArg (a.left ≫ ·) (hmarks i)
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans
          (s6.trans (hmarkfst ζ.obj.of.obj.curve i).symm)))))
      exact hm1
    · have hm2 : ((ξ.obj.of.obj.curve.pullback a.left).marking
            (Fin.cast (by omega) i.succ) ≫ r) ≫
          Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left =
          (ζ.obj.of.obj.curve.pullback a.left).marking i ≫
            Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left := by
        have s1 : ((ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫ r) ≫
              Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left =
            (ξ.obj.of.obj.curve.pullback a.left).marking
                (Fin.cast (by omega) i.succ) ≫
              (r ≫ Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left) :=
          CategoryTheory.Category.assoc _ _ _
        have s2 : (ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫
              (r ≫ Limits.pullback.snd ζ.obj.of.obj.curve.toBase a.left) =
            (ξ.obj.of.obj.curve.pullback a.left).marking
                (Fin.cast (by omega) i.succ) ≫
              Limits.pullback.snd ξ.obj.of.obj.curve.toBase a.left :=
          congrArg
            ((ξ.obj.of.obj.curve.pullback a.left).marking
              (Fin.cast (by omega) i.succ) ≫ ·) hrsnd
        exact s1.trans (s2.trans ((hmarksnd ξ.obj.of.obj.curve _).trans
          (hmarksnd ζ.obj.of.obj.curve i).symm))
      exact hm2
  have hτiso : IsIso τa := by
    have hw : a.left ≫ S.hom = T.hom := Over.w a
    have heq : τa = (pullbackLeftPullbackSndIso V.structureMap S.hom a.left).hom ≫
        (Limits.pullback.congrHom rfl hw).hom := by
      apply Limits.pullback.hom_ext <;> simp [hτdef]
    rw [heq]
    infer_instance
  have hfiberT : IsForgottenMarkFiberContraction ξT.obj.of.obj ζT.obj.of.obj ⟨0, hn⟩ r hrbase :=
    isForgottenMarkFiberContraction_pullback_postcomp ⟨0, hn⟩ hfiber a.left τa
      (by simp [hτdef])
  exact ⟨hdegT, hrbase, hmapT, hmarksT, hfiberT⟩

end HodgeAtoms
