module
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_chern_pairing
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.support_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_closed
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.coarse_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.component_shift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.cap_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.betti_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.base.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chern_class_lof
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


theorem bigJFixed_euler_chern (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (tf : ∀ (t : ℂˣ) (v : ComplexPoint F.over), t • v = v)
    {Y : Over S} (i : F.over ⟶ Y) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (StackOver.ofSlice H.val H.property.1 H.property.2))
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur) :
    let Fc := trivialEquivariantDMStack H hH 1
    let G := Fc.toStackOver
    ∀ (f : StackOver.Hom G (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y)))
      (w : StackOver.Hom (StackOver.mk (schemeStack F.scheme) (schemeStackMap F.structureMap)) G)
      (_ : w.left.IsFiberwiseEquiv)
      (_ : ∀ (Z : Scheme.{0}) (k : Z ⟶ F.scheme),
        (((w.left.vcomp f.left).app ⟨op Z⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left)
      (ddesc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) H H
        (trivialCoherentAction (yonedaGrp.obj T) H.val) (𝟙 _) ddesc)
      (B : Wt → StackFiniteLocallyFreeModule G.X)
      (_ : ∀ j, Nonempty (((stackFiniteLocallyFree_pullback w.left (B j)).pullback
          ⟨F.scheme, ⟨⟨𝟙 F.scheme⟩⟩⟩).obj ≅ (V j).obj)),
        ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G hH.1 hH.2.1 hH.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
        let ev := cmp.symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH π hc f).val).hom
        ∀ (r : ContinuousMap A (ComplexPoint F.over))
          (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
          ev = (Point.continuousMap i).comp r →
          ∀ (j : Wt) (i : ℕ) (hi : i ≤ (V j).rank (genericPoint F.scheme)) (zz : LocalizedEquivariantChow Fc)
      (s : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
          (localizedEquivariantChowCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
            (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i)) zz))
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
              s)))).coeff k =
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff zz)
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (s * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
                ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
                  ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                  OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))).coeff k := by
  intro Fc G f w hwEquiv hwPoint ddesc hdesc B hBiso proper U π hc A p cmp ev rsec hrsec hev
  letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  have htransport : ∀ (v : ℕ) (zA : Homology ℚ A v) (s : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A
        (DirectSum.of (fun u => Laur ⊗[ℚ] (Homology ℚ A u : Type)) v ((1 : Laur) ⊗ₜ[ℚ] zA))
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf s)))).coeff k =
      (bigJFixed_componentScalar (TopCat.of (ComplexPoint F.over))
        (DirectSum.of (fun u => Laur ⊗[ℚ]
            (Homology ℚ (TopCat.of (ComplexPoint F.over)) u : Type)) v
          ((1 : Laur) ⊗ₜ[ℚ] (homologyMap ℚ v (TopCat.ofHom rsec) zA))) s).coeff k := by
    intro v zA s k
    rw [bigJFixed_single_scalar, bigJFixed_single_scalar]
    induction s using Polynomial.induction_on' with
    | add p q hp hq =>
      have hadd (a b : OrdinaryCohomologyRing A ℂ) : (a + b) v = a v + b v := rfl
      have haddF (a b : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
          (a + b) v = a v + b v := rfl
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hadd, haddF,
        LinearMap.add_apply, hp, hq]
    | monomial i y =>
      have hx : (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf Polynomial.X)) =
          Polynomial.X := by
        apply (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm_apply_eq.mpr
        rw [show borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf Polynomial.X = _
            from (borelTrivialActionPolynomialEquiv_spec _ tf).2,
          show borelTrivialActionPolynomialEquiv A (fun _ _ => rfl) Polynomial.X = _
            from (borelTrivialActionPolynomialEquiv_spec _ (fun _ _ => rfl)).2]
        exact borelCohomologyRingPullback_lambda _ hrsec
      have hy : (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (Polynomial.C y))) =
          Polynomial.C (DirectSum.lmap (fun nn =>
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom rsec) nn).hom) y) := by
        apply (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm_apply_eq.mpr
        rw [show borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (Polynomial.C y) = _
            from (borelTrivialActionPolynomialEquiv_spec _ tf).1 y,
          show borelTrivialActionPolynomialEquiv A (fun _ _ => rfl) (Polynomial.C _) = _
            from (borelTrivialActionPolynomialEquiv_spec _ (fun _ _ => rfl)).1 _]
        exact bigJFixed_ordinary_pull (fun _ _ => rfl) tf rsec hrsec y
      rw [← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf),
        map_mul (borelCohomologyRingPullback (R := ℂ) rsec hrsec),
        map_mul (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm,
        map_pow (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf),
        map_pow (borelCohomologyRingPullback (R := ℂ) rsec hrsec),
        map_pow (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm, hx, hy,
        Polynomial.toLaurent_C_mul_X_pow, Polynomial.toLaurent_C_mul_X_pow,
        LaurentPolynomial.coeff_C_mul_T, LaurentPolynomial.coeff_C_mul_T]
      split
      · rw [DirectSum.lmap_apply]
        exact mixedKroneckerPairing_naturality ℂ (TopCat.ofHom rsec) v _ zA
      · simp
  letI : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  letI : LocallyOfFiniteType (F.over.left ↘ S) := inferInstanceAs (LocallyOfFiniteType F.over.hom)
  letI : F.scheme.Over S := ⟨F.structureMap⟩
  letI : LocallyOfFiniteType (F.scheme ↘ S) := inferInstanceAs (LocallyOfFiniteType F.over.hom)
  have htransF : ∀ (dd : ℕ) (bF : rationalChowGroup (schemeStack F.scheme) (dd : ℤ)),
      homologyMap ℚ (2 * dd) (TopCat.ofHom rsec)
        (properDMStackBettiCycleClass hH proper π hc dd
          (chowProperPushforward ℂ (dd : ℤ) (schemeStackOver_dm_ft F.over) hH w
            (properDMStack_hom_isProper (schemeStackOver_dm_ft F.over) hH
              (schemeStackOver_isProper F.over) w) bF)) =
      projectiveCycleClass F.over (dd : ℤ)
        ((LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ F.over.left (dd : ℤ)).toIntLinearMap) bF) := by
    intro dd bF
    obtain ⟨g, hg⟩ := bigJFixed_euler_coarse_map π F.over w
    have hsec := bigJFixed_coarse_section hH π hc i f rsec hev w hwPoint g hg
    rw [properDMStackBettiCycleClass_pushforward hH proper π hc dd F.over w g hg bF,
      ← LinearMap.comp_apply, ← homologyMap_comp, hsec, homologyMap_id, LinearMap.id_apply]
  have haF : ∀ (dd : ℕ)
      (a : rationalChowGroup (StackOver.ofSlice H.val H.property.1 H.property.2).X (dd : ℤ)),
      ∃ bF : rationalChowGroup (schemeStack F.scheme) (dd : ℤ),
        chowProperPushforward ℂ (dd : ℤ) (schemeStackOver_dm_ft F.over) hH w
          (properDMStack_hom_isProper (schemeStackOver_dm_ft F.over) hH
            (schemeStackOver_isProper F.over) w) bF = a := by
    intro dd
    exact (chowProperPushforward_bijective_of_fiberwiseEquiv
      (schemeStackOver_dm_ft F.over) hH w hwEquiv dd).2
  let Z : StackOver S := ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
  let E := fun j => stackFiniteLocallyFree_pullback w.left (B j)
  have hBrank : ∀ (j : Wt) (x : (schemeStack F.scheme).toSchPseudofunctor.CoGrothendieck)
      (pt : x.base), ((E j).pullback x).rank pt = (V j).rank (genericPoint F.scheme) := by
    rintro j ⟨U, ⟨⟨p⟩⟩⟩ pt
    obtain ⟨a, _⟩ := exists_schemeStack_arrow p (𝟙 F.scheme) p (Category.comp_id p)
    refine (stackFiniteLocallyFree_rank_hom (E j) a pt).trans ?_
    have h := FiniteLocallyFreeSheaf.rank_eq_of_iso
      (E := (E j).pullback ⟨F.scheme, ⟨⟨𝟙 F.scheme⟩⟩⟩) (F := V j) (hBiso j).some
    exact (congrArg (fun r : LocallyConstant F.scheme ℕ => r (a.base pt)) h).trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff (V j) _).mp (isConstantRank_rank_genericPoint (V j)) _)
  let hw := properDMStack_hom_isProper (schemeStackOver_dm_ft F.over) hH
    (schemeStackOver_isProper F.over) w
  let push := fun m => chowProperPushforward ℂ m (schemeStackOver_dm_ft F.over) hH w hw
  let pair := fun (m : ℤ) (b : rationalChowGroup (schemeStack F.scheme) m)
      (s : Polynomial (CohomologyRing F)) (k : ℤ) =>
    totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint F.over)) (s.toLaurent.coeff k)
      (projectiveCycleClassTotal F.over m
        (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ F.over.left m).toIntLinearMap b))
  have htotal : ∀ (desc : _) (hd : IsTorsorQuotientCoconeEvaluation
        (𝟙 T) H H (trivialCoherentAction (yonedaGrp.obj T) H.val) (𝟙 _) desc)
      (m : ℤ) (b : rationalChowGroup (schemeStack F.scheme) m)
      (s : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
        (localizedHomogeneousChowClass Fc m (trivialEquivariantChowLift 1 H hH hd m (push m b))))
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf s)))).coeff k =
      pair m b s k := by
    intro desc hd m b s k
    unfold pair
    cases m with
    | ofNat d =>
      erw [localizedTrivialActionBettiCycleClass_lift 1 H hH proper π hc coeff hd d,
        htransport, htransF d b, bigJFixed_single_scalar, (projectiveCycleClassTotal_apply F.over).1 d,
        totalMixedKroneckerPairing_lof_snd]
      rfl
    | negSucc d =>
      have hz : b = 0 := (rationalChowGroup_subsingleton_of_neg _ _ (by omega)).elim _ _
      subst b
      obtain ⟨P, hp⟩ := bigJFixed_component_linear A
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf s)))
      rw [← hp, map_zero, map_zero, localizedHomogeneousChowClass_eq, map_zero,
        LocalizedEquivariantChow.tmul_zero, map_zero, map_zero, (projectiveCycleClassTotal_apply F.over).2,
        map_zero]
      rfl
  have hcaplift : ∀ (j : Wt) (i : ℕ) (desc : _) (hdesc' : IsTorsorQuotientCoconeEvaluation
        (𝟙 T) H H (trivialCoherentAction (yonedaGrp.obj T) H.val) (𝟙 _) desc) (v : ℤ)
      (a : rationalChowGroup (StackOver.ofSlice H.val H.property.1 H.property.2).X v),
      localizedEquivariantChowCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
          (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i))
        (localizedHomogeneousChowClass Fc v (trivialEquivariantChowLift 1 H hH hdesc' v a)) =
      localizedHomogeneousChowClass Fc (v - (i : ℤ))
        (trivialEquivariantChowLift 1 H hH hdesc' (v - (i : ℤ))
          (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
            (StackOver.ofSlice H.val H.property.1 H.property.2) hH (B j) i v a)) := by
    intro j i desc hdesc' v a
    exact bigJFixed_euler_cap_lift F V H hH ddesc hdesc B j i desc hdesc' v a
  intro j i hi zz
  have hmem : ∀ zz ∈ Submodule.span (Localization (equivariantChowDenominators.{0} 1))
      (Set.range (fun p : LocalizedTrivialActionBettiIndex 1 H =>
        localizedHomogeneousChowClass Fc (p.2.1 : ℤ)
          (trivialEquivariantChowLift 1 H hH p.1.2 p.2.1 p.2.2))),
      ∀ (s : Polynomial (CohomologyRing F)),
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
          (localizedEquivariantChowCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
            (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i)) zz))
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
              s)))) =
      (bigJFixed_componentScalar A (localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff zz)
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (s * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
              ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
                ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))) := by
    apply Submodule.span_induction
    · rintro _ ⟨⟨⟨desc, hd⟩, dd, a⟩, rfl⟩ s
      obtain ⟨b, rfl⟩ := haF dd a
      apply LaurentPolynomial.ext
      intro k
      have hpush := LinearMap.congr_fun
        ((Classical.choose_spec (equivariantChernOperations_compatible (K := ℂ))).2.1
          Z G (schemeStackOver_dm_ft F.over) hH (B j) i dd w hw) b
      simp only [LinearMap.comp_apply] at hpush
      erw [hcaplift j i desc hd, hpush, htotal desc hd, htotal desc hd]
      unfold pair
      rw [map_mul, Polynomial.toLaurent_C, ← LaurentPolynomial.single_eq_C,
        AddMonoidAlgebra.coeff_mul_single_zero]
      erw [(Classical.choose_spec (equivariantChernOperations_compatible (K := ℂ))).1
        Z (schemeStackOver_dm_ft F.over) (E j) i dd _ (hBrank j)]
      exact bigJFixed_scheme_chern_pairing F (V j) (E j) _ (hBrank j)
        ((FiniteLocallyFreeSheaf.isConstantRank_iff (V j) _).mp (isConstantRank_rank_genericPoint (V j)))
        (hBiso j).some (s.toLaurent.coeff k) i hi dd (schemeStackOver_dm_ft F.over) b
    · intro s
      obtain ⟨P1, hP1⟩ := bigJFixed_component_linear A
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
              s)))
      obtain ⟨P2, hP2⟩ := bigJFixed_component_linear A
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (s * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
              ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
                ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))
      rw [← hP1, ← hP2]
      simp
    · intro x y _ _ ihx ihy s
      obtain ⟨P1, hP1⟩ := bigJFixed_component_linear A
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
              s)))
      obtain ⟨P2, hP2⟩ := bigJFixed_component_linear A
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (s * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
              ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
                ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))
      have ihx' := ihx s
      have ihy' := ihy s
      rw [← hP1, ← hP2] at ihx' ihy' ⊢
      simp only [map_add, ihx', ihy']
    · intro t x _ ih s
      obtain ⟨P1, hP1⟩ := bigJFixed_component_linear A
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
              s)))
      obtain ⟨P2, hP2⟩ := bigJFixed_component_linear A
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) rsec hrsec
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf (s * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
              ((algebraicBundleSingularChernCharacter F.over ((V j).rank (genericPoint F.scheme))
                ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i) :
                OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)))))
      have ih' := ih s
      rw [← hP1, ← hP2] at ih' ⊢
      have h1 : localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
          (localizedEquivariantChowCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
            (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i)) (t • x)) =
        coeff t • localizedTrivialActionBettiCycleClass 1 H hH proper π hc coeff
          (localizedEquivariantChowCap Fc (equivariantChowHomogeneousOperation Fc (i : ℤ)
            (equivariantChowChernClass Fc (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection T H ddesc hdesc).left (B j)) i)) x) := by
        rw [map_smul, Stack.localizedTrivialActionBettiCycleClass_smul]
      rw [h1, Stack.localizedTrivialActionBettiCycleClass_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, ih']
  intro s k
  exact congrArg (fun w : Laur => w.coeff k) (hmem zz (by
    rw [localizedTrivialActionBettiGeneration 1 H hH proper]
    exact Submodule.mem_top) s)

end HodgeAtoms
