module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import StacksFrontier.AlgebraicGeometry.Constructions.ProjToSpecZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.exists_summand_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id
import Oka.AlgebraicGeometry.Modules.QuasicoherentSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.translation_section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.torus_section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiCompact
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import Hironaka.Algebra.SymmetricAlgebra.Away
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.DualClosedPoints
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification
import StacksFrontier.AlgebraicGeometry.Variety.Projective.ProjectiveSpectrumSurjection
import StacksFrontier.LinearAlgebra.SymmetricPower.BaseChange
import TauCeti.RingTheory.TensorProduct.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

public section

namespace HodgeAtoms



local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- Evaluation at a closed chart point lying over a closed point with residue field `K'`,
for sections carrying the `K'`-action through the `K'`-algebra structure on chart functions:
there is a `K'`-linear functional on chart sections whose nonvanishing at a section detects
exactly the degree-one symmetric-algebra elements outside the homogeneous prime of the chart
point. -/
theorem exists_evalLinearForm_chart
    {K' : Type} [Field K'] [IsAlgClosed K'] {X : Scheme} {E : X.Modules}
    [E.IsQuasicoherent]
    (U : X.affineOpens) (q : affineProjectiveBundle Γ(X, U) Γ(E, U))
    [Algebra K' Γ(X, U)] [Module K' Γ(E, U)] [IsScalarTower K' Γ(X, U) Γ(E, U)]
    [Module.Finite Γ(X, U) Γ(E, U)]
    (hqclosed : IsClosed ({q} : Set (affineProjectiveBundle Γ(X, U) Γ(E, U))))
    (ev : Γ(X, U) →+* K') (hmax : (RingHom.ker ev).IsMaximal)
    (hev : ∀ k : K', ev (algebraMap K' Γ(X, U) k) = k)
    (hqev : (affineProjectiveBundle.π Γ(X, U) Γ(E, U)) q =
      (⟨RingHom.ker ev, hmax.isPrime⟩ : PrimeSpectrum Γ(X, U))) :
    ∃ ℓ : Γ(E, U) →ₗ[K'] K', ∀ w : Γ(E, U),
      ℓ w ≠ 0 ↔ SymmetricAlgebra.ι Γ(X, U) Γ(E, U) w ∉ q.asHomogeneousIdeal.toIdeal := by
  classical
  letI : Algebra Γ(X, U) K' := ev.toAlgebra
  let f : Γ(E, U) →ₛₗ[ev] (K' ⊗[Γ(X, U)] Γ(E, U)) :=
    { toFun := fun w => (1 : K') ⊗ₜ[Γ(X, U)] w
      map_add' := fun x y => TensorProduct.tmul_add _ _ _
      map_smul' := fun a w => by
        show (1 : K') ⊗ₜ[Γ(X, U)] (a • w) = ev a • ((1 : K') ⊗ₜ[Γ(X, U)] w)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.id_apply, mul_one] }
  let g : Γ(E, U) →ₗ[K'] (K' ⊗[Γ(X, U)] Γ(E, U)) :=
    { toFun := fun w => (1 : K') ⊗ₜ[Γ(X, U)] w
      map_add' := fun x y => TensorProduct.tmul_add _ _ _
      map_smul' := fun k w => by
        show (1 : K') ⊗ₜ[Γ(X, U)] (k • w) = k • ((1 : K') ⊗ₜ[Γ(X, U)] w)
        rw [← IsScalarTower.algebraMap_smul Γ(X, U) k w, ← TensorProduct.smul_tmul,
          TensorProduct.smul_tmul']
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.id_apply, mul_one,
          hev k] }
  have hfg : ∀ w, f w = (1 : K') ⊗ₜ[Γ(X, U)] w := fun w => rfl
  have hgg : ∀ w, g w = (1 : K') ⊗ₜ[Γ(X, U)] w := fun w => rfl
  have hspan : Submodule.span K' (Set.range f) = ⊤ := by
    have hall : ∀ t : K' ⊗[Γ(X, U)] Γ(E, U), t ∈ Submodule.span K' (Set.range f) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul k w =>
          have hkw : k ⊗ₜ[Γ(X, U)] w = k • f w := by
            rw [hfg w]; simp [TensorProduct.smul_tmul']
          rw [hkw]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
      | add x y hx hy => exact add_mem hx hy
    exact eq_top_iff.mpr (fun t _ => hall t)
  let Φr : SymmetricAlgebra Γ(X, U) Γ(E, U) →+*
      SymmetricAlgebra K' (K' ⊗[Γ(X, U)] Γ(E, U)) :=
    Stacks.SymmetricAlgebra.mapₛₗ ev f
  let Φ : SymmetricAlgebra.grading Γ(X, U) Γ(E, U) →+*ᵍ
      SymmetricAlgebra.grading K' (K' ⊗[Γ(X, U)] Γ(E, U)) :=
    { toRingHom := Φr
      map_mem := fun {n x} hx => Stacks.SymmetricAlgebra.mapₛₗ_mem_symmetricPower ev f n hx }
  have hΦιr : ∀ w, Φr (SymmetricAlgebra.ι Γ(X, U) Γ(E, U) w) =
      SymmetricAlgebra.ι K' (K' ⊗[Γ(X, U)] Γ(E, U)) (f w) :=
    fun w => Stacks.SymmetricAlgebra.mapₛₗ_ι ev f w
  have hΦalgr : ∀ a, Φr (algebraMap Γ(X, U) _ a) =
      algebraMap K' (SymmetricAlgebra K' (K' ⊗[Γ(X, U)] Γ(E, U))) (ev a) :=
    fun a => Stacks.SymmetricAlgebra.mapₛₗ_algebraMap ev f a
  have hsurj : Function.Surjective Φr := by
    intro s'
    induction s' using SymmetricAlgebra.induction with
    | algebraMap k =>
        refine ⟨algebraMap Γ(X, U) _ (algebraMap K' Γ(X, U) k), ?_⟩
        rw [hΦalgr, hev k]
    | mul a b ha hb =>
        obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
        exact ⟨x * y, by rw [map_mul, hx, hy]⟩
    | add a b ha hb =>
        obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
        exact ⟨x + y, by rw [map_add, hx, hy]⟩
    | _ n =>
        induction n using TensorProduct.inductionOn with
        | tmul k w =>
            refine ⟨algebraMap Γ(X, U) _ (algebraMap K' Γ(X, U) k) *
              SymmetricAlgebra.ι Γ(X, U) Γ(E, U) w, ?_⟩
            rw [map_mul, hΦalgr, hev k, hΦιr, hfg w]
            have hkw : k ⊗ₜ[Γ(X, U)] w = k • ((1 : K') ⊗ₜ[Γ(X, U)] w) := by
              simp [TensorProduct.smul_tmul']
            rw [hkw, LinearMap.map_smul, Algebra.smul_def]
        | add x y hx hy =>
            obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
            exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  have hirr : HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading K' (K' ⊗[Γ(X, U)] Γ(E, U))) ≤
      (HomogeneousIdeal.irrelevant (SymmetricAlgebra.grading Γ(X, U) Γ(E, U))).map Φ := by
    rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
    refine SymmetricAlgebra.irrelevant_le_span_ι.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨n, rfl⟩
    have hn : n ∈ Submodule.span K' (Set.range f) := by
      rw [hspan]; exact Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem n hn =>
        obtain ⟨w, rfl⟩ := hn
        rw [← hΦιr w]
        exact Ideal.mem_map_of_mem Φr (HomogeneousIdeal.mem_iff.mpr
          (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
            (SymmetricAlgebra.ι_mem_grading_one w)))
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c n _ hn =>
        have e1 : SymmetricAlgebra.ι K' (K' ⊗[Γ(X, U)] Γ(E, U)) (c • n) =
            algebraMap K' (SymmetricAlgebra K' (K' ⊗[Γ(X, U)] Γ(E, U))) c *
              SymmetricAlgebra.ι K' (K' ⊗[Γ(X, U)] Γ(E, U)) n := by
          rw [LinearMap.map_smul, Algebra.smul_def]
        rw [e1]
        have e2 : algebraMap K' (SymmetricAlgebra K' (K' ⊗[Γ(X, U)] Γ(E, U))) c =
            Φr (algebraMap Γ(X, U) _ (algebraMap K' Γ(X, U) c)) := by
          rw [hΦalgr, hev c]
        rw [e2]
        exact Ideal.mul_mem_left _ _ hn
  have hπq : (affineProjectiveBundle.π Γ(X, U) Γ(E, U)) q =
      PrimeSpectrum.comap (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(E, U)))
        ⟨q.asHomogeneousIdeal.toIdeal, q.isPrime⟩ := by
    unfold affineProjectiveBundle.π
    rw [Scheme.Hom.comp_apply]
    show PrimeSpectrum.comap
        (SymmetricAlgebra.gradingZeroEquiv Γ(X, U) Γ(E, U)).toCommRingCatIso.hom.hom
        (AlgebraicGeometry.Proj.toSpecZero _ q) = _
    rw [Stacks.AlgebraicGeometry.ProjToSpecZero.toSpecZero_apply]
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
    ext a
    simp only [Ideal.mem_comap]
    simp only [SymmetricAlgebra.gradingZeroEquiv, RingEquiv.toCommRingCatIso, CommRingCat.hom_ofHom]
    exact Iff.rfl
  have hcontr : Ideal.comap (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(E, U)))
      q.asHomogeneousIdeal.toIdeal = RingHom.ker ev := by
    have h := congrArg PrimeSpectrum.asIdeal hqev
    rw [hπq, PrimeSpectrum.comap_asIdeal] at h
    exact h
  have hker : RingHom.ker Φr ≤ q.asHomogeneousIdeal.toIdeal := by
    have heq : (Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange Γ(X, U) K' Γ(E, U)).toRingHom.comp Φr =
        Algebra.TensorProduct.includeRight.toRingHom := by
      apply Stacks.SymmetricAlgebra.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply]
        rw [hΦalgr a]
        simp [Algebra.TensorProduct.algebraMap_apply, RingHom.algebraMap_toAlgebra]
      · intro w
        simp only [RingHom.comp_apply]
        rw [hΦιr w, hfg w]
        exact Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange_ι Γ(X, U) K' Γ(E, U) w
    have hkerΦ : RingHom.ker Φr =
        RingHom.ker (Algebra.TensorProduct.includeRight (R := Γ(X, U)) (A := K')
          (B := SymmetricAlgebra Γ(X, U) Γ(E, U))).toRingHom := by
      have h := RingHom.ker_comp_of_injective Φr
        (f := (Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange Γ(X, U) K' Γ(E, U)).toRingHom)
        (AlgEquiv.injective _)
      rw [heq] at h
      exact h.symm
    rw [hkerΦ, Algebra.TensorProduct.ker_includeRight_of_surjective]
    · have hka : RingHom.ker (algebraMap Γ(X, U) K') = RingHom.ker ev := by
        rw [RingHom.algebraMap_toAlgebra]
      rw [hka, Ideal.map_le_iff_le_comap, hcontr]
    · intro k
      exact ⟨algebraMap K' Γ(X, U) k, by rw [RingHom.algebraMap_toAlgebra]; exact hev k⟩
  obtain ⟨y, hy⟩ := (HodgeAtoms.mem_range_proj_map_iff Φ hirr hsurj q).mpr
    (fun a ha => hker ha)
  haveI : AlgebraicGeometry.IsClosedImmersion (AlgebraicGeometry.Proj.map Φ hirr) :=
    AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective Φ hirr hsurj
  have hemb := AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
    (AlgebraicGeometry.Proj.map Φ hirr)
  have hinj : Function.Injective (AlgebraicGeometry.Proj.map Φ hirr).base :=
    hemb.isEmbedding.injective
  have hyclosed : IsClosed
      ({y} : Set (affineProjectiveBundle K' (K' ⊗[Γ(X, U)] Γ(E, U)))) := by
    have hpre : ({y} : Set (affineProjectiveBundle K' (K' ⊗[Γ(X, U)] Γ(E, U)))) =
        ⇑(AlgebraicGeometry.Proj.map Φ hirr) ⁻¹' {q} := by
      ext t
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · intro ht; rw [ht]; exact hy
      · intro ht; exact hinj (ht.trans hy.symm)
    rw [hpre]
    exact hqclosed.preimage (AlgebraicGeometry.Proj.map Φ hirr).continuous
  obtain ⟨v, _hv0, hvι, -⟩ :=
    Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.exists_dual_of_closedPoint K'
      (K' ⊗[Γ(X, U)] Γ(E, U)) ⟨y, hyclosed⟩
  have hmap : (show ProjectiveSpectrum (SymmetricAlgebra.grading Γ(X, U) Γ(E, U)) from q) =
      AlgebraicGeometry.ProjectiveSpectrum.comap Φ hirr
        (show ProjectiveSpectrum (SymmetricAlgebra.grading K' (K' ⊗[Γ(X, U)] Γ(E, U))) from y) :=
    hy.symm
  have hqideal : q.asHomogeneousIdeal.toIdeal =
      Ideal.comap Φr y.asHomogeneousIdeal.toIdeal := by
    have h := congrArg
      (fun z : ProjectiveSpectrum (SymmetricAlgebra.grading Γ(X, U) Γ(E, U)) =>
        z.asHomogeneousIdeal.toIdeal) hmap
    rwa [Stacks.AlgebraicGeometry.ProjectiveSpectrum.comap_asHomogeneousIdeal,
      HomogeneousIdeal.toIdeal_comap] at h
  refine ⟨v.comp g, fun w => ?_⟩
  have hmem : SymmetricAlgebra.ι Γ(X, U) Γ(E, U) w ∈ q.asHomogeneousIdeal.toIdeal ↔
      (v.comp g) w = 0 := by
    rw [hqideal, Ideal.mem_comap, LinearMap.comp_apply, hΦιr w, hfg w, ← hgg w]
    exact HomogeneousIdeal.mem_iff.trans (hvι (g w))
  exact not_congr hmem.symm

end HodgeAtoms
