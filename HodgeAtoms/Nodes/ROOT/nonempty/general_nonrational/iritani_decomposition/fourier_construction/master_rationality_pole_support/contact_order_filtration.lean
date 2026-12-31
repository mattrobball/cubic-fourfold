module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_exact_sample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

public section

open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Retain the action comparison at each section of a receiving torsor. -/
theorem contact_order_filtration_chart
    (Y : SmoothProjectiveComplexVariety) (hG : IsSplitTorusOver G) [ModObj (G).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (idx : Fin n) (D : Y.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hact : ∀ (V : Over S) (g : (yonedaGrp.obj G).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj G Y.over).act V g).hom ≫
        pullback.fst Y.over.hom V.hom) = D.comap (pullback.fst Y.over.hom V.hom)) :
    let X := stableMapEquivariantChowStack Y G hG n β (𝟙 G)
    let M := StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2
    let Q := stackActionQuotient G X.stack X.action
    ∃ (k : StackInGroupoids.Hom M.X Q.X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (G).X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k M.toBase (stackActionQuotientForget G X.stack X.action).left t ∧
      (∀ (T : Scheme.{0}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (G).X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (G).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      ContactAtlasLift G X.stack X.action k ∧
      letI := dmFiniteTypeProperStacks.pointsTopology Q.X
      ∃ C : ℕ → Set (dmFiniteTypeProperStacks.points Q.X),
        (∀ j, IsClosed (C j)) ∧ Antitone C ∧
        NoetherianSpace (dmFiniteTypeProperStacks.points Q.X) ∧
        (∀ j (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) (x : U),
          let v := z.1
          let m := v.fiber.obj.of.obj
          stackPointsMap k (StackPoints.ofObj z x) ∈ C j ↔
            HasContactOrderGe m.curve idx (m.map ≫ pullback.fst Y.over.hom v.base.hom)
              D j (eqToHom z.2.symm x)) ∧
        ∀ j, (C j \ C (j+1)).Nonempty →
      letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
      ∃ F : GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)),
        let m := F.toStableMap.obj.of.obj
        let J := D.comap (m.map ≫ pullback.fst Y.over.hom (𝟙 S))
        let H := fun r : ℕ => ∃ Ω : m.curve.total.Opens,
          Set.range (m.curve.marking idx) ⊆ (Ω : Set m.curve.total) ∧
          ∀ W : m.curve.total.affineOpens, W.val ≤ Ω →
            J.ideal W ≤ ((m.curve.marking idx).ker ^ r).ideal W
        H j ∧ ¬ H (j+1) := by
  intro X M Q
  have : IsAffineHom (G).X.hom := splitTorus_isAffineHom 1
  have : Flat (G).X.hom := splitTorus_flat 1
  have : LocallyOfFinitePresentation (G).X.hom := splitTorus_locallyOfFinitePresentation 1
  have : Smooth (G).X.hom := splitTorus_smooth 1
  obtain ⟨k, t, sq, ht, chart, h⟩ := stableMap_contact_closed_chart Y hG n β idx D hD hact
  obtain ⟨hk, _, hs⟩ := stackActionQuotient_unit_points_continuous_open_surjective
    G X.stack X.action X.isDM.1 k t sq ht
  choose C hc spec using h
  refine ⟨k, t, sq, ht, chart, C, hc, ?_, ?_, spec, ?_⟩
  · intro i j hij y hy
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨_, A, _, _⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp X.isDM.2.2
    obtain ⟨u, rfl⟩ := (points_atlas_and_space_agreement.2 A).2.2 x
    let z := (A.map.app ⟨op A.U⟩).toFunctor.obj
      (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    have he : StackPoints.ofObj z u = dmFiniteTypeProperStacks.pointOfScheme M.X A.U A.map u :=
      StackPoints.ofObj_app_schemeMap A.map (𝟙 A.U) u
    rw [← he] at hy ⊢
    have hj := (spec j A.U z u).mp hy
    apply (spec i A.U z u).mpr
    rw [HasContactOrderGe_def] at hj ⊢
    obtain ⟨Ω, hΩ, hle⟩ := hj
    refine ⟨Ω, hΩ, fun W hw => (hle W hw).trans ?_⟩
    simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_pow_right hij
  · exact stackActionQuotient_points_noetherian G X.stack X.action X.isDM.1 X.isDM.2.2
  · intro j
    exact contact_exact_sample Y hG n β idx D hD j k hs hk C hc spec

set_option backward.isDefEq.respectTransparency false in
/-- The closed order loci form a Noetherian filtration whose nonempty exact
strata are detected by stable maps over the complex numbers. -/
theorem contact_order_filtration
    (Y : SmoothProjectiveComplexVariety) (hG : IsSplitTorusOver G) [ModObj (G).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (idx : Fin n) (D : Y.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hact : ∀ (V : Over S) (g : (yonedaGrp.obj G).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj G Y.over).act V g).hom ≫
        pullback.fst Y.over.hom V.hom) = D.comap (pullback.fst Y.over.hom V.hom)) :
    let X := stableMapEquivariantChowStack Y G hG n β (𝟙 G)
    let M := StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2
    let Q := stackActionQuotient G X.stack X.action
    ∃ (k : StackInGroupoids.Hom M.X Q.X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (G).X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k M.toBase (stackActionQuotientForget G X.stack X.action).left t ∧
      (∀ (T : Scheme.{0}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (G).X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (G).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      letI := dmFiniteTypeProperStacks.pointsTopology Q.X
      ∃ C : ℕ → Set (dmFiniteTypeProperStacks.points Q.X),
        (∀ j, IsClosed (C j)) ∧ Antitone C ∧
        NoetherianSpace (dmFiniteTypeProperStacks.points Q.X) ∧
        (∀ j (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) (x : U),
          let v := z.1
          let m := v.fiber.obj.of.obj
          stackPointsMap k (StackPoints.ofObj z x) ∈ C j ↔
            HasContactOrderGe m.curve idx (m.map ≫ pullback.fst Y.over.hom v.base.hom)
              D j (eqToHom z.2.symm x)) ∧
        ∀ j, (C j \ C (j+1)).Nonempty →
      letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
      ∃ F : GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)),
        let m := F.toStableMap.obj.of.obj
        let J := D.comap (m.map ≫ pullback.fst Y.over.hom (𝟙 S))
        let H := fun r : ℕ => ∃ Ω : m.curve.total.Opens,
          Set.range (m.curve.marking idx) ⊆ (Ω : Set m.curve.total) ∧
          ∀ W : m.curve.total.affineOpens, W.val ≤ Ω →
            J.ideal W ≤ ((m.curve.marking idx).ker ^ r).ideal W
        H j ∧ ¬ H (j+1) := by
  obtain ⟨k, t, sq, ht, _, h⟩ := contact_order_filtration_chart Y hG n β idx D hD hact
  exact ⟨k, t, sq, ht, h⟩

end HodgeAtoms.Stack
