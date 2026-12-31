module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_quotient_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_field_dichotomy
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_field_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stalk_order

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A nonempty difference of closed subsets on a finite type stack has a complex point. -/
theorem exists_complex_stack_sample (M : StackOver S)
    (hM : dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (C D : Set (dmFiniteTypeProperStacks.points M.X))
    (hC : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology M.X) C)
    (hD : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology M.X) D)
    (hne : (C \ D).Nonempty) :
    ∃ z : M.X.toSchPseudofunctor.obj ⟨op S⟩, M.str z = 𝟙 S ∧
      ∀ s : S, StackPoints.ofObj z s ∈ C \ D := by
  let := dmFiniteTypeProperStacks.pointsTopology M.X
  obtain ⟨_, A, _, hft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp hM
  obtain ⟨hc, _, hs⟩ := points_atlas_and_space_agreement.2 A
  let p := dmFiniteTypeProperStacks.pointOfScheme M.X A.U A.map
  let Z : TopologicalSpace.Closeds A.U := ⟨p ⁻¹' C, hC.preimage hc⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hr : Set.range I.subschemeι = p ⁻¹' C :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
  obtain ⟨x, hx, hd⟩ := hne
  obtain ⟨u, rfl⟩ := hs x
  obtain ⟨v, hv⟩ := (show u ∈ Set.range I.subschemeι by rw [hr]; exact hx)
  have hop : IsOpen (I.subschemeι ⁻¹' (p ⁻¹' Dᶜ)) :=
    (hD.isOpen_compl.preimage hc).preimage I.subschemeι.continuous
  obtain ⟨y, hy, hy'⟩ := exists_complex_point_in_open (I.subschemeι ≫ M.atlasStr A)
    hop ⟨v, by change p (I.subschemeι v) ∉ D; rw [hv]; exact hd⟩
  let k := y ≫ I.subschemeι
  refine ⟨(A.map.app ⟨op S⟩).toFunctor.obj ⟨⟨k⟩⟩, ?_, ?_⟩
  · have h1 : (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨k⟩⟩) =
        ((schemeStack A.U).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
          (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) :=
      congrArg (fun f : S ⟶ A.U => (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨f⟩⟩))
        (Category.comp_id k).symm
    refine (congrArg (fun t => M.str ((A.map.app ⟨op S⟩).toFunctor.obj t)) h1).trans ?_
    have hnat := (Cat.Hom.toNatIso ((A.map.vcomp M.toBase).naturality k.op.toLoc)).hom.app
      (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S) hnat).trans
      ((Category.assoc y I.subschemeι (M.atlasStr A)).trans hy)
  intro s
  rw [StackPoints.ofObj_app_schemeMap A.map k s]
  change p (I.subschemeι (y s)) ∈ C \ D
  exact ⟨(show I.subschemeι (y s) ∈ p ⁻¹' C by rw [← hr]; exact ⟨_, rfl⟩), hy' s⟩

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false in
/-- An inhabited exact-order stratum on the quotient is attained by a complex stable map
of the specified homology class. -/
theorem contact_exact_sample
    (Y : SmoothProjectiveComplexVariety) (hG : IsSplitTorusOver G) [ModObj (G).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (idx : Fin n) (D : Y.over.left.IdealSheafData) (hD : D.IsEffectiveCartier) (j : ℕ) :
    let X := stableMapEquivariantChowStack Y G hG n β (𝟙 G)
    let M := StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2
    let Q := stackActionQuotient G X.stack X.action
    ∀ (k : StackInGroupoids.Hom M.X Q.X), Function.Surjective (stackPointsMap k) →
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology M.X)
        (dmFiniteTypeProperStacks.pointsTopology Q.X) (stackPointsMap k) →
      ∀ C : ℕ → Set (dmFiniteTypeProperStacks.points Q.X),
      (∀ r, @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) (C r)) →
      (∀ r (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) (x : U),
          let v := z.1
          let m := v.fiber.obj.of.obj
          stackPointsMap k (StackPoints.ofObj z x) ∈ C r ↔
            HasContactOrderGe m.curve idx (m.map ≫ pullback.fst Y.over.hom v.base.hom)
              D r (eqToHom z.2.symm x)) →
      (C j \ C (j+1)).Nonempty →
      letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
      ∃ F : GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)),
        let m := F.toStableMap.obj.of.obj
        let J := D.comap (m.map ≫ pullback.fst Y.over.hom (𝟙 S))
        let H := fun r : ℕ => ∃ Ω : m.curve.total.Opens,
          Set.range (m.curve.marking idx) ⊆ (Ω : Set m.curve.total) ∧
          ∀ W : m.curve.total.affineOpens, W.val ≤ Ω →
            J.ideal W ≤ ((m.curve.marking idx).ker ^ r).ideal W
        H j ∧ ¬ H (j+1) := by
  intro X M Q k hs hk C hc ht hn
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let := dmFiniteTypeProperStacks.pointsTopology M.X
  let := dmFiniteTypeProperStacks.pointsTopology Q.X
  obtain ⟨x, hx, hx'⟩ := hn
  obtain ⟨u, rfl⟩ := hs x
  obtain ⟨z, hz, hp⟩ := exists_complex_stack_sample M X.isDM.2.2
    (stackPointsMap k ⁻¹' C j) (stackPointsMap k ⁻¹' C (j+1))
    ((hc j).preimage hk)
    ((hc (j+1)).preimage hk) ⟨u, hx, hx'⟩
  obtain ⟨w, hw⟩ : ∃ w : X.stack.val.obj ⟨op (Over.mk (𝟙 S))⟩,
      SliceExtension.mk (F := X.stack.val) (𝟙 S) w = z :=
    ⟨_, SliceExtension.mk_eta' (F := X.stack.val) z hz⟩
  subst z
  let := Y.isIntegral
  let := Y.smooth
  let := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let F : GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)) :=
    ⟨⟨w.obj, degreeStableMapProperty_stable (Y := Y) (β := β) w.property⟩,
      markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n _ w.obj β
        (degreeStableMapProperty_degree (Y := Y) w.property)⟩
  let m := w.obj.of.obj
  let f := m.map ≫ pullback.fst Y.over.hom (𝟙 S)
  have he (r : ℕ) := (HasContactOrderGe_iff_stalkIdeal m.curve idx f D hD r).trans
    (pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow m.curve idx f D hD r).symm
  have h := hp (IsLocalRing.closedPoint ℂ)
  exact ⟨F, (he j).mp ((ht j _ _ _).mp h.1),
    fun hj => h.2 ((ht (j+1) _ _ _).mpr ((he (j+1)).mpr hj))⟩

end HodgeAtoms
