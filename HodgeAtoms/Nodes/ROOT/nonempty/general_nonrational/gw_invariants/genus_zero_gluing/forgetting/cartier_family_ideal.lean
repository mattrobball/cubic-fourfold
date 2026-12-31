module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_collision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.sliceExtension_mk_pull_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.contraction_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_regular_chart
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import Mathlib.CategoryTheory.Comma.Arrow
open CategoryTheory
public section
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


private theorem forgettingCartier_regularSection
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hN : IsSeparatedDMFiniteType (stableMapDMRealization Y (n+1) β))
    (s : ForgettingMarkedSection Y n β hStable i) :
    IsStackRegularClosedImmersionOfCodimension 1 s.hom.left := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  have hx (j : Fin n) : Nonempty (ForgettingMarkedSection Y n β hStable j) := by
    obtain ⟨σ, f, a, b⟩ := forgettingMarkedSection_exists Y n β hStable j
    exact ⟨⟨f, σ, a, b⟩⟩
  let v := Function.update (fun j => (hx j).some) i s
  have hv : v i = s := Function.update_self _ _ _
  have ht := (forgettingSectionDivisors Y n β hStable v hM hN).2.1 i
  change IsStackRegularClosedImmersionOfCodimension 1 (v i).hom.left at ht
  rw [hv] at ht
  exact ht

open scoped Bicategory in
private theorem forgettingCartier_chart_value
    {B S T : Scheme.{0}} (P : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (q : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension P)
    (g : S ⟶ B) (η : P.obj ⟨op (Over.mk g)⟩)
    (e : (q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ SliceExtension.mk (F := P) g η)
    (z : T ⟶ S) :
    let f : Over.mk (z ≫ g) ⟶ Over.mk g := Over.homMk z rfl
    Nonempty ((q.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩ ≅
      (inclFibre (F := P) T (z ≫ g)).obj ((P.map f.op.toLoc).toFunctor.obj η)) := by
  intro f
  have t := (Cat.Hom.toNatIso (q.naturality z.op.toLoc)).app ⟨⟨𝟙 S⟩⟩
  have a : (q.app ⟨op T⟩).toFunctor.obj ⟨⟨z ≫ 𝟙 S⟩⟩ ≅
      (SliceExtension.pull (F := P) z).obj (SliceExtension.mk g η) := by
    exact t ≪≫ (SliceExtension.pull (F := P) z).mapIso e
  rw [Category.comp_id] at a
  exact ⟨a ≪≫ (sliceExtension_mk_pull_iso P g z η).symm⟩

private theorem forgettingCartier_collision_baseChange
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    ∀ (S T : Over (Spec (.of ℂ))) (z : T ⟶ S) (η : N.obj ⟨op S⟩),
    let η' := (N.map z.op.toLoc).toFunctor.obj η
    let F := η.obj.of.obj
    let G := ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
    let F' := η'.obj.of.obj
    let G' := ((d.1.app ⟨op T⟩).toFunctor.obj η').obj.of.obj
    F'.curve.marking 0 ≫ d.2.2.2 T η' = G'.curve.marking i ↔
      z.left ≫ F.curve.marking 0 ≫ d.2.2.2 S η = z.left ≫ G.curve.marking i := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro d N S T z η η' F G F' G'
  let := degreeStableMapProperty_isClosed Y (n+1-1) β
  obtain ⟨fib, bc⟩ := actualStabilizationStableRange_naturality Y n β hStable
  let e := Cat.Hom.toNatIso (d.1.naturality z.op.toLoc)
  have he := (bc.compatible_iff S T z e).mpr rfl η
  let l : G'.curve.total ⟶ Limits.pullback G.curve.toBase z.left :=
    (e.app η).hom.hom.iso.hom.hom.curve.hom
  have : IsIso l := inferInstanceAs (IsIso (e.app η).hom.hom.iso.hom.hom.curve.hom)
  let k := l ≫ Limits.pullback.fst G.curve.toBase z.left
  obtain ⟨sq, marks⟩ := curve_marking_ker_of_pullback_iso G.curve G'.curve z.left l
    (e.app η).hom.hom.iso.hom.hom.curve.hom_comp_toBase
    (fun j => (e.app η).hom.hom.iso.hom.hom.curve.marking_comp_hom j)
  have hk : d.2.2.2 T η' ≫ k =
      Limits.pullback.fst F.curve.toBase z.left ≫ d.2.2.2 S η := by
    unfold k
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun m => m ≫ Limits.pullback.fst G.curve.toBase z.left) he).trans ?_
    exact Limits.pullback.lift_fst _ _ _
  have hm : F'.curve.marking 0 ≫ Limits.pullback.fst F.curve.toBase z.left =
      z.left ≫ F.curve.marking 0 := PointedPrestableFamily.pullback_marking_fst F.curve z.left 0
  have a : (F'.curve.marking 0 ≫ d.2.2.2 T η') ≫ k = z.left ≫ F.curve.marking 0 ≫ d.2.2.2 S η := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (F'.curve.marking 0 ≫ ·) hk).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d.2.2.2 S η) hm).trans (Category.assoc _ _ _))
  have b : G'.curve.marking i ≫ k = z.left ≫ G.curve.marking i := (marks i).1
  rw [← a, ← b]
  refine ⟨fun h => congrArg (· ≫ k) h, fun h => sq.hom_ext h ?_⟩
  obtain ⟨hb, -⟩ := fib.fiber T η'
  rw [Category.assoc, hb, F'.curve.marking_comp_toBase, G'.curve.marking_comp_toBase]

theorem forgettingCartier_chart_incidence
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let Mn1 := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    ∀ (S : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack S) (stableMapDMRealization Y (n+1) β).X)
      (g : S ⟶ Spec (.of ℂ)) (η : Mn1.obj ⟨op (Over.mk g)⟩),
      Nonempty ((q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ SliceExtension.mk (F := Mn1) g η) →
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op (Over.mk g)⟩).toFunctor.obj η).obj.of.obj
      let a := d.2.2.2 (Over.mk g) η
      ∀ (s : ForgettingMarkedSection Y n β hStable i),
      ∀ (T : Scheme.{0}) (z : T ⟶ S),
        (s.hom.left.app ⟨op T⟩).toFunctor.essImage
          ((q.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩) ↔
          z ≫ F.curve.marking 0 ≫ a = z ≫ G.curve.marking i := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro d Mn1 S q g η hη F G a s T z
  let f : Over.mk (z ≫ g) ⟶ Over.mk g := Over.homMk z rfl
  obtain ⟨e⟩ := forgettingCartier_chart_value Mn1 q g η hη.some z
  refine Iff.trans ?_ ((forgettingCartier_collision_iff Y n β hStable i s T (z ≫ g)
    ((Mn1.map f.op.toLoc).toFunctor.obj η)).trans
      (forgettingCartier_collision_baseChange Y n β hStable i _ _ f η))
  constructor
  · rintro ⟨x, ⟨c⟩⟩
    exact ⟨x, ⟨c ≪≫ e⟩⟩
  · rintro ⟨x, ⟨c⟩⟩
    exact ⟨x, ⟨c ≪≫ e.symm⟩⟩

/-- On a scheme étale over the moduli stack, the contracted extra point meets the surviving marking along an effective Cartier divisor. Its functor of points is the marked bubble section. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_family_ideal"]
theorem forgettingCartier_family_ideal
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hN : IsSeparatedDMFiniteType (stableMapDMRealization Y (n+1) β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let Mn1 := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    ∀ (S : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack S) (stableMapDMRealization Y (n+1) β).X)
      (g : S ⟶ Spec (.of ℂ)) (η : Mn1.obj ⟨op (Over.mk g)⟩),
      Nonempty ((q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ SliceExtension.mk (F := Mn1) g η) →
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op (Over.mk g)⟩).toFunctor.obj η).obj.of.obj
      let a := d.2.2.2 (Over.mk g) η
      ∀ (s : ForgettingMarkedSection Y n β hStable i),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      ((G.curve.marking i).ker.comap (F.curve.marking 0 ≫ a)).IsEffectiveCartier ∧
      ∀ (T : Scheme.{0}) (z : T ⟶ S),
        (s.hom.left.app ⟨op T⟩).toFunctor.essImage
          ((q.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩) ↔
          z ≫ F.curve.marking 0 ≫ a = z ≫ G.curve.marking i := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro d Mn1 S q g η hη F G a s hq
  have ht := forgettingCartier_chart_incidence Y n β hStable i S q g η hη s
  let := degreeStableMapProperty_isClosed Y (n+1-1) β
  obtain ⟨hb, -⟩ := (actualStabilizationStableRange_naturality Y n β hStable).choose.fiber (Over.mk g) η
  exact ⟨forgettingCartier_regularChart (forgettingCartier_regularSection Y n β hStable i hM hN s)
    q hq G.curve.toBase (F.curve.marking 0 ≫ a) (G.curve.marking i)
    (by rw [Category.assoc, hb, F.curve.marking_comp_toBase]; rfl) (G.curve.marking_comp_toBase i) ht, ht⟩

end HodgeAtoms.Stack
