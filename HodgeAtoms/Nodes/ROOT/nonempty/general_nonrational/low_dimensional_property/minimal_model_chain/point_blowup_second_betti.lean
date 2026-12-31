module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness_rawQ
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Hironaka.Scheme.Smooth.BlowUpSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open AlgebraicGeometry CategoryTheory

attribute [local irreducible] HodgeAtoms.masterExceptionalProj

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain.point_blowup_second_betti"]
theorem pointBlowupSecondBetti
    (S' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (hS' : topologicalKrullDim S'.scheme = 2)
    (Z : S'.scheme.IdealSheafData)
    (hpoint : Nonempty (Z.subscheme ≅ Spec (.of ℂ)))
    (S : Over (Spec ↧ℂ))
    (e : S.left ≅ Z.blowUp)
    (π : S.left ⟶ S'.scheme)
    (hπ : π = e.hom ≫ Z.blowUpπ)
    (hπC : π ≫ S'.structureMap = S.hom) :
    FiniteDimensional ℚ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2).obj
          (Opposite.op (AlgebraicGeometry.complexAnalytification.obj S'.over))) ∧
    FiniteDimensional ℚ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2).obj
          (Opposite.op (AlgebraicGeometry.complexAnalytification.obj S))) ∧
      Module.finrank ℚ
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2).obj
            (Opposite.op (AlgebraicGeometry.complexAnalytification.obj S))) =
        Module.finrank ℚ
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2).obj
              (Opposite.op (AlgebraicGeometry.complexAnalytification.obj S'.over))) + 1 := by
  classical
  have hfinite (X : Over (Spec ↧ℂ)) [IsProjective X.hom] [Smooth X.hom] :
      FiniteDimensional ℚ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2).obj (Opposite.op (complexAnalytification.obj X))) :=
    ((TopCat.of (ComplexPoint X)).finite_singularCohomology_iff 2).mpr
      (HodgeAtoms.finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ X 2)
  refine ⟨hfinite S'.over, ?_⟩
  let B : Over (Spec ↧ℂ) := Over.mk (Z.blowUpπ ≫ S'.structureMap)
  let eB : S ≅ B := Over.isoMk e (by
    change e.hom ≫ Z.blowUpπ ≫ S'.structureMap = S.hom
    rw [← Category.assoc, ← hπ, hπC])
  let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2
  let eH := (H.mapIso (complexAnalytification.mapIso eB).op).toLinearEquiv
  let YZ : Over (Spec ↧ℂ) := Over.mk (Z.subschemeι ≫ S'.structureMap)
  obtain ⟨p⟩ := hpoint
  let : AlgebraicGeometry.IsIntegral Z.subscheme := IsIntegral.of_isIso p.inv
  let : Subsingleton Z.subscheme :=
    ⟨fun x y => p.hom.homeomorph.injective (Subsingleton.elim _ _)⟩
  let : LocallyOfFiniteType YZ.hom :=
    inferInstanceAs (LocallyOfFiniteType (Z.subschemeι ≫ S'.structureMap))
  -- A rational section covers the one-point reduced center, so it is an isomorphism.
  let z := p.inv (IsLocalRing.closedPoint ℂ)
  have hz : IsClosed ({z} : Set Z.subscheme) := by
    have heq : ({z} : Set Z.subscheme) = Set.univ :=
      Set.eq_univ_of_forall fun y => Set.mem_singleton_iff.mpr (Subsingleton.elim y z)
    rw [heq]
    exact isClosed_univ
  let s : Spec ↧ℂ ⟶ Z.subscheme := pointOfClosedPoint YZ.hom z hz
  have hs : s ≫ YZ.hom = 𝟙 _ := pointOfClosedPoint_comp YZ.hom z hz
  let : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id YZ.hom s hs
  let : Surjective s := ⟨fun y => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  let : IsIso s := isIso_of_isClosedImmersion_of_surjective s
  let : IsIso (Z.subschemeι ≫ S'.structureMap) := by
    change IsIso YZ.hom
    rw [← IsIso.inv_eq_of_hom_inv_id hs]
    infer_instance
  let : IsIso YZ.hom := inferInstanceAs (IsIso (Z.subschemeι ≫ S'.structureMap))
  let : SmoothOfRelativeDimension 0 (Z.subschemeι ≫ S'.structureMap) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  let : SmoothOfRelativeDimension 2 S'.structureMap :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
      S'.structureMap (by simpa using hS')
  have codim : topologicalKrullDim S'.scheme = topologicalKrullDim Z.subscheme + (2 : ℕ) := by
    rw [hS', TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr
      (inferInstance : Subsingleton Z.subscheme)]
    norm_num
  let : SmoothOfRelativeDimension 2 B.hom :=
    smoothOfRelativeDimension_blowUpπ_comp S'.structureMap 2 2 Z le_rfl
  let : Smooth B.hom := SmoothOfRelativeDimension.smooth 2 _
  let : IsProjective B.hom := (HodgeAtoms.blowup_projectivity (X := S'.over) Z).2
  let := hfinite B
  refine ⟨Module.Finite.equiv eH, ?_⟩
  let D : Over (Spec ↧ℂ) :=
    Over.mk (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ S'.structureMap)
  let : SmoothOfRelativeDimension 1 D.hom :=
    smoothOfRelativeDimension_exceptional S'.structureMap 2 2 Z le_rfl
  let : IsProjective D.hom :=
    HodgeAtoms.closedSubscheme_isProjective ℂ B.hom Z.exceptionalDivisor.subschemeι
  let : T2Space (ComplexPoint D) := IsProjective.complexPoint_t2Space
  let : T2Space (ComplexPoint B) := IsProjective.complexPoint_t2Space
  let : CompactSpace (ComplexPoint D) := IsProjective.complexPoint_compactSpace
  let : CompactSpace (ComplexPoint B) := IsProjective.complexPoint_compactSpace
  let : SecondCountableTopology (ComplexPoint D) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 1 → ℂ) _
  obtain ⟨cD, oD, _⟩ := HodgeAtoms.complexChartTauOrientation 1 (ComplexPoint D)
  obtain ⟨cB, oB, _⟩ := HodgeAtoms.complexChartTauOrientation 2 (ComplexPoint B)
  -- Specialize the rational degreewise blow-up formula to dimension and codimension two.
  have hdec := (HodgeAtoms.underlying_q_bijection_v1 S'.structureMap 2 2 Z le_rfl le_rfl
    codim inferInstance inferInstance inferInstance cD oD inferInstance inferInstance cB oB 2).1
  let T (Y : Over (Spec ↧ℂ)) := TopCat.of (ComplexPoint Y)
  let U (Y : Over (Spec ↧ℂ)) (k : ℕ) := AlgebraicTopology.Singular.Cohomology ℚ (T Y) k
  let A (l : Fin 1) := if _h : 2 * l.val + 2 ≤ 2 then (U YZ (2 - 2 * l.val - 2) : Type) else PUnit
  -- The single exceptional term in degree two comes from degree zero on the center.
  let input : (U S'.over 2 × U YZ 0) ≃ (U S'.over 2 × ((l : Fin 1) → A l)) :=
    (Equiv.refl _).prodCongr (Equiv.piUnique A).symm
  let φ : B ⟶ S'.over := Over.homMk Z.blowUpπ rfl
  let j : D ⟶ B := Over.homMk Z.exceptionalDivisor.subschemeι rfl
  let ρ : D ⟶ YZ := HodgeAtoms.masterExceptionalProj S'.over Z
  have uniqueToCenter {X : Over (Spec ↧ℂ)} (f g : X ⟶ YZ) : f = g := by
    apply Over.OverMorphism.ext
    apply (cancel_mono YZ.hom).mp
    exact (Over.w f).trans (Over.w g).symm
  let base : U S'.over 2 →ₗ[ℚ] U B 2 :=
    AlgebraicTopology.Singular.cohomologyMap ℚ 2 (complexAnalytification.map φ)
  let center : U YZ 0 →ₗ[ℚ] U D 0 :=
    AlgebraicTopology.Singular.cohomologyMap ℚ 0 (complexAnalytification.map ρ)
  let := cD
  let := cB
  let gys : U D 0 →ₗ[ℚ] U B 2 := HodgeAtoms.complexOrientedGysinPushforward
    ℚ 2 4 (ComplexPoint D) (ComplexPoint B) oD oB (complexAnalytification.map j) 0
  let F : (U S'.over 2 × U YZ 0) →ₗ[ℚ] U B 2 := base.coprod (gys.comp center)
  have hF : Function.Bijective F := by
    convert hdec.comp input.bijective using 1
    funext ⟨a, b⟩
    change base a + gys (center b) = base a + ∑ _ : Fin 1, _
    have hρ (f : D ⟶ YZ) :
        center b = AlgebraicTopology.Singular.cohomologyMap ℚ 0 (complexAnalytification.map f) b := by
      rw [← uniqueToCenter ρ f]
      rfl
    rw [Fin.sum_univ_one]
    exact congrArg (fun v => base a + gys v) (hρ _)
  let split := LinearEquiv.ofBijective F hF
  let cmp (Y : Over (Spec ↧ℂ)) (k : ℕ) :=
    (HodgeAtoms.cochainModelComparison ℚ (T Y) k).toLinearEquiv
  let point : ComplexPoint YZ := Over.homMk s hs
  let : PathConnectedSpace (ComplexPoint YZ) :=
    ⟨⟨point⟩, fun x y => uniqueToCenter x y ▸ Joined.refl x⟩
  let ev : U YZ 0 ≃ₗ[ℚ] ℚ := (cmp YZ 0).trans (TauCeti.singularCohomologyZeroEvalEquiv point)
  let : Module.Finite ℚ ((T S'.over).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) 2) := hfinite S'.over
  let : Module.Finite ℚ (U S'.over 2) := Module.Finite.equiv (cmp S'.over 2).symm
  let : Module.Finite ℚ (U YZ 0) := Module.Finite.equiv ev.symm
  calc
    _ = Module.finrank ℚ (U B 2) := ((cmp B 2).trans eH).symm.finrank_eq
    _ = Module.finrank ℚ (U S'.over 2 × U YZ 0) := split.symm.finrank_eq
    _ = _ := by
      rw [Module.finrank_prod, (cmp S'.over 2).finrank_eq, ev.finrank_eq, Module.finrank_self]
      rfl
