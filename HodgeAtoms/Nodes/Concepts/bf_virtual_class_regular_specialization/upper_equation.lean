module

public import TauCeti.AlgebraicGeometry.NormalCone.Pullback

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The native comparison of cones evaluates pulled conormal sections
also for a nonflat Cartesian square. -/
theorem regularSpecialization_coneSectionMap {U U' P P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U}
    {r : P' ⟶ P} [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (sq : IsPullback i' g r i) :
    ∃ q : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase,
      q.left = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ ∧
      ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase) (w : Γ(i.conormal.obj, ⊤)),
        normalConeSectionValue i ((Over.map g).obj T) ((Over.map g).map c ≫ q) w =
          normalConeSectionValue i' T c
            (Scheme.Modules.Hom.app (conormalCartesianMap sq) ⊤ (g.pullbackSections i.conormal.obj ⊤ w)) := by
  let q : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase :=
    Over.homMk (Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _) (by
      change (Scheme.Hom.normalConeToPullback sq ≫ pullback.fst i.normalConeToBase g) ≫
        i.normalConeToBase = i'.normalConeToBase ≫ g
      rw [Category.assoc, pullback.condition, ← Category.assoc, Scheme.Hom.normalConeToPullback_snd])
  refine ⟨q, rfl, fun T c w => ?_⟩
  have h1 := normalConeNativeCartesianCompatibility sq q rfl T c
  dsimp only at h1
  have hu : (Scheme.Modules.pullbackObjUnitIso (T.hom ≫ g)).inv ≫
      (Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ U.Modules) ≫
        (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom =
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
      ((Category.assoc _ _ _).trans (Scheme.Modules.pullbackObjUnitIso_comp T.hom g)))
  have h2 : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj T)
        (((Over.map g).map c ≫ q) ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
            (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) := by
    refine (cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).inv).mp ?_
    refine (congrArg (_ ≫ ·) hu.symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans h1).trans ?_
    simp only [Category.assoc]
  rw [normalConeSectionValue_def, normalConeSectionValue_def, conePointSectionValue_eq, conePointSectionValue_eq, h2]
  refine (congrArg (fun a => (relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
      (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver)).app ⊤
      (((Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq)).app ⊤ a))
      (Scheme.Hom.pullbackSections_comp g i.conormal.obj ⊤ T.hom w)).trans ?_
  exact congrArg (fun a => (relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
      (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver)).app ⊤ a)
      (Scheme.Hom.pullbackSections_naturality T.hom _ ⊤ (conormalCartesianMap sq)
        (g.pullbackSections i.conormal.obj ⊤ w))

open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)



variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

variable {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- In a Cartesian chart the upper equation uses precisely the lower
coordinates restricted to points of the upper normal cone. -/
theorem regularSpecialization_upperEquation {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) {n : ℕ}
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier) (s : Fin n → N.carrier.val.obj (op W.point))
    {x : X'.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ W'.point)
    (m : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x))) :
    ConePointEquationAt W' (fun k => sq.conormalSection (w k)) (stackFiniteLocallyFree_pullbackMap g δ)
      (N := stackFiniteLocallyFree_pullback g N) (fun k => N.carrier.val.map sq.pointMap.op (s k)) φ m ↔
    letI := W.isClosedImmersion
    letI := W'.isClosedImmersion
    let y := (Pseudofunctor.CoGrothendieck.map g).obj x
    let ψ := (Pseudofunctor.CoGrothendieck.map g).map φ ≫ sq.pointMap
    ∃ (ν : Over.mk (W'.pointBase φ) ⟶ Over.mk W'.i.normalConeToBase) (a : N₀.carrier.val.obj (op y)),
      δ.val.app (op y) a = -(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid)).obj.obj (op y) from normalConeSectionValue W'.i (Over.mk (W'.pointBase φ)) ν
          (sq.conormalSection (w k))) •
            (show N.carrier.val.obj (op y) from N.carrier.val.map ψ.op (s k))) - m := by
  let := W.isClosedImmersion
  let := W'.isClosedImmersion
  have hδ : ∀ a : N₀.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)),
      ((stackFiniteLocallyFree_pullbackMap g δ).val.app (op x) a :
        N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x))) = δ.val.app
          (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) a := by
    intro a
    exact congrArg (fun f : (stackFiniteLocallyFree_pullback g N₀).carrier.val ⟶
      (stackFiniteLocallyFree_pullback g N).carrier.val => f.app (op x) a) (stackFiniteLocallyFree_pullbackMap_val g δ)
  refine (conePointEquationAt_iff W' _ (N := stackFiniteLocallyFree_pullback g N) _ _ φ m).trans ?_
  refine exists_congr fun ν => exists_congr fun a => ?_
  refine iff_of_eq (congrArg₂ Eq (hδ a) ?_)
  refine congrArg (fun t : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) =>
    -t - m) (Finset.sum_congr rfl fun k _ => ?_)
  exact congrArg (fun v : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) =>
    (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
      (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) from
      normalConeSectionValue W'.i (Over.mk (W'.pointBase φ)) ν (sq.conormalSection (w k))) • v)
    (PresheafOfModules.map_comp_apply N.carrier.val sq.pointMap.op
      ((Pseudofunctor.CoGrothendieck.map g).map φ).op (s k)).symm

end HodgeAtoms.Stack
