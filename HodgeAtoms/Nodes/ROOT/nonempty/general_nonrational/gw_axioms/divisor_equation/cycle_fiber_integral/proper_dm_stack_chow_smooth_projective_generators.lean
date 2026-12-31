module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.AlgebraicGeometry.Curves.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.exists_finite_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.pushforward_surjective
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_proper_of_stack_proper
import StacksFrontier.AlgebraicGeometry.Chow.TameSymbol.OrderMinimalPrimes
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.DevissageChow
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Every rational Chow class is a finite rational linear combination of the classes of
integral closed substacks of the given dimension. -/
private theorem rationalChowGroup_eq_sum_integralGenerators {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) (y : rationalChowGroup X.X k) :
    ∃ (m : ℕ) (c : Fin m → ℚ)
      (W : Fin m → {W : IntegralSubstack.IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      y = ∑ i : Fin m, c i •
        (rationalChowQuotientComparison X hX k).exists.choose
          (Submodule.Quotient.mk (Finsupp.single (W i) (1 : ℚ))) := by
  classical
  set e := (rationalChowQuotientComparison X hX k).exists.choose with he
  have key : ∀ α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k,
      ∃ (m : ℕ) (c : Fin m → ℚ)
        (W : Fin m → {W : IntegralSubstack.IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        e ((rationalEquivalenceSubspace K X hX k).mkQ α) = ∑ i : Fin m, c i •
          e (Submodule.Quotient.mk (Finsupp.single (W i) (1 : ℚ))) := by
    intro α
    induction α using Finsupp.induction with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | single_add W₀ b f _ _ ih =>
      obtain ⟨m, c, W, hW⟩ := ih
      have hsingle : e ((rationalEquivalenceSubspace K X hX k).mkQ (Finsupp.single W₀ b)) =
          b • e (Submodule.Quotient.mk (Finsupp.single W₀ (1 : ℚ))) := by
        have h1 : Finsupp.single W₀ b = b • Finsupp.single W₀ (1 : ℚ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        simp only [h1, map_smul, Submodule.mkQ_apply]
      refine ⟨m + 1, Fin.lastCases b c, Fin.lastCases W₀ W, ?_⟩
      rw [map_add, map_add, hsingle, hW, Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [add_comm]
  obtain ⟨α, hα⟩ := (rationalEquivalenceSubspace K X hX k).mkQ_surjective (e.symm y)
  obtain ⟨m, c, W, hW⟩ := key α
  refine ⟨m, c, W, ?_⟩
  rw [← hW, hα]
  exact (e.apply_symm_apply y).symm

/-- Every rational Chow class on a separated finite-type Deligne–Mumford stack over `ℂ`
is a finite rational linear combination of proper pushforwards, along a finite surjective
scheme cover, of the classes of integral closed substacks of the cover. -/
private theorem properDMStackChow_eq_cover_integralGenerators
    (M : StackOver (Spec (.of ℂ)))
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (d : ℕ) (a : rationalChowGroup M.X (d : ℤ)) :
    ∃ (Z : Over (Spec (.of ℂ)))
      (p : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) M)
      (hZ : IsDeligneMumford
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) )
      (hp : IsProperMorphismDMStacks hZ hM p)
      (m : ℕ) (c : Fin m → ℚ)
      (D : Fin m → {D : IntegralSubstack.IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) //
        D.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)}),
      a = ∑ i : Fin m, c i • chowProperPushforward ℂ (d : ℤ) hZ hM p hp
        ((rationalChowQuotientComparison
            (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) hZ
            (d : ℤ)).exists.choose
          (Submodule.Quotient.mk (Finsupp.single (D i) (1 : ℚ)))) := by
  classical
  obtain ⟨Z, p, hcover⟩ := finiteSchemeCoverExists M hM
  obtain ⟨hZ, hp, hsurj⟩ := finiteSchemeCoverPushforwardSurjective M hM Z p hcover
  obtain ⟨hsub, hsurj'⟩ := hsurj (d : ℤ)
  obtain ⟨z, hz⟩ := hsurj' a
  obtain ⟨α, hα⟩ := (rationalEquivalenceSubspace ℂ
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) hZ
      (d : ℤ)).mkQ_surjective
    ((rationalChowQuotientComparison
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) hZ
      (d : ℤ)).exists.choose.symm z)
  have haz : chowProperPushforward ℂ (d : ℤ) hZ hM p hp z = a := by
    have hzα : z = (rationalChowQuotientComparison
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) hZ
        (d : ℤ)).exists.choose (Submodule.Quotient.mk α) := by
      simp only [← Submodule.mkQ_apply, hα, LinearEquiv.apply_symm_apply]
    rw [hzα, chowProperPushforward_cycleClass hZ hM p hp (d : ℤ) α]
    have h2 := hz
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
    rw [← hα] at h2
    simp only [Submodule.mkQ_apply] at h2
    rw [Submodule.mapQ_apply] at h2
    exact h2
  obtain ⟨m, c, D, hD⟩ := rationalChowGroup_eq_sum_integralGenerators _ hZ (d : ℤ) z
  refine ⟨Z, p, hZ, hp, m, c, D, ?_⟩
  rw [← haz, hD, map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_smul _ _ _)

/-- A morphism that restricts to an isomorphism between dense opens sends generic point to
generic point, with trivial residue field extension. -/
private theorem genericPoint_and_residueDegree_of_partialIso {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (r : X ⟶ Y)
    (p : Scheme.PartialIso X Y) (hp : p.iso.hom ≫ p.target.ι = p.source.ι ≫ r) :
    r (genericPoint X) = genericPoint Y ∧ r.residueDegree (genericPoint X) = 1 := by
  have : Nonempty (p.source : Scheme) := p.dense_source.nonempty.to_subtype
  have : IsDominant p.target.ι := ⟨by
    rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
    exact p.dense_target.closure_eq⟩
  have : IsDominant (p.source.ι ≫ r) := hp ▸ inferInstance
  have : IsDominant r := IsDominant.of_comp p.source.ι r
  refine ⟨isDominant_iff_genericPoint_eq.mp inferInstance, ?_⟩
  obtain ⟨x, hx⟩ : genericPoint X ∈ Set.range p.source.ι := by
    rw [Scheme.Opens.range_ι]
    exact Scheme.genericPoint_mem p.source
  have h1 : (p.source.ι ≫ r).residueDegree x = 1 := by
    rw [← hp]
    exact Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks _ _
  rw [Scheme.Hom.residueDegree_comp, hx,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks p.source.ι x] at h1
  simpa using h1

/-- Every point `x` of dimension `d` of a proper complex variety is the image of the generic
point of a smooth integral projective variety of dimension `d`, under a proper morphism whose
residue degree at the generic point is one. -/
private theorem exists_smooth_projective_over_point_of_proper
    (X : Over (Spec (.of ℂ))) [IsLocallyNoetherian X.left] [IsProper X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    (d : ℕ) (x : X.left) (hx : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.left (d : ℤ)) :
    ∃ (T : Over (Spec (.of ℂ))) (_ : AlgebraicGeometry.IsIntegral T.left)
      (_ : IsProjective T.hom) (_ : SmoothOfRelativeDimension d T.hom)
      (_ : IsLocallyNoetherian T.left),
      ∃ g : T.left ⟶ X.left, IsProper g ∧ g ≫ X.hom = T.hom ∧
        g (genericPoint T.left) = x ∧ g.residueDegree (genericPoint T.left) = 1 ∧
        topologicalKrullDim T.left = (d : WithBot ℕ∞) := by
  classical
  -- The reduced closure `V` of `x`, an integral closed subscheme of dimension `d`.
  set V := AlgebraicGeometry.cycleComponent X.left x with hVdef
  set iV : V ⟶ X.left := AlgebraicGeometry.cycleComponentι X.left x with hiVdef
  haveI : AlgebraicGeometry.IsIntegral V := inferInstance
  haveI : AlgebraicGeometry.IsClosedImmersion iV := inferInstance
  obtain ⟨n, hnx, hnk⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hx
  have hnd : n = d := by exact_mod_cast hnk
  rw [hnd] at hnx
  have hVdim : topologicalKrullDim V = (d : WithBot ℕ∞) := by
    rw [AlgebraicGeometry.topologicalKrullDim_cycleComponent, hnx]
    rfl
  have hgenV : iV (genericPoint V) = x :=
    HodgeAtoms.Chow.cycleComponentι_genericPoint x
  -- Chow's lemma for `V → Spec ℂ`.
  set fV : V ⟶ Spec (.of ℂ) := iV ≫ X.hom with hfVdef
  haveI : IsProper fV := inferInstance
  obtain ⟨X', π, U, hπprop, _hπsurj, hπproj, hUdense, hπiso⟩ :=
    Stacks.AlgebraicGeometry.exists_isProjectiveMorphism_denseChowModification fV
  haveI : IsProper π := hπprop
  haveI : CategoryTheory.IsIso (π ∣_ U) := hπiso
  have : Nonempty (U : Scheme) := hUdense.nonempty.to_subtype
  have hηU : genericPoint V ∈ U := Scheme.genericPoint_mem U
  set ηU : (U : Scheme) := ⟨genericPoint V, hηU⟩ with hηUdef
  set W0 : X'.Opens := π ⁻¹ᵁ U with hW0def
  set ξU : (W0 : Scheme) := (asIso (π ∣_ U)).inv ηU with hξUdef
  set ξ' : X' := W0.ι ξU with hξ'def
  have hcompπ : W0.ι ≫ π = (π ∣_ U) ≫ U.ι :=
    (AlgebraicGeometry.morphismRestrict_ι π U).symm
  have hπξU : (π ∣_ U) ξU = ηU := by simp [hξUdef]
  have hπξ : π ξ' = genericPoint V := by
    have h1 : π ξ' = ((π ∣_ U) ≫ U.ι) ξU := by
      rw [← hcompπ]; rfl
    rw [h1, Scheme.Hom.comp_apply, hπξU]; rfl
  -- The reduced closure `V'` of `ξ'` in `X'`.
  set V' := AlgebraicGeometry.cycleComponent X' ξ' with hV'def
  set ι' : V' ⟶ X' := AlgebraicGeometry.cycleComponentι X' ξ' with hι'def
  haveI : AlgebraicGeometry.IsIntegral V' := inferInstance
  haveI : AlgebraicGeometry.IsClosedImmersion ι' := inferInstance
  set π' : V' ⟶ V := ι' ≫ π with hπ'def
  haveI : IsProper π' := inferInstance
  set f' : V' ⟶ Spec (.of ℂ) := π' ≫ fV with hf'def
  have hι'gen : ι' (genericPoint V') = ξ' :=
    HodgeAtoms.Chow.cycleComponentι_genericPoint ξ'
  have hπ'gen : π' (genericPoint V') = genericPoint V := by
    rw [hπ'def, Scheme.Hom.comp_apply, hι'gen, hπξ]
  have hV'dim : topologicalKrullDim V' = (d : WithBot ℕ∞) := by
    have hheight : Order.height ξ' = (d : ℕ∞) := by
      have hη : Order.height (genericPoint V) = (d : ℕ∞) := by
        have h := IsGenericPoint.height_eq_topologicalKrullDim (genericPoint_spec V)
        rw [hVdim] at h
        exact_mod_cast h
      haveI : IsOpenImmersion (π ∣_ U) := inferInstance
      letI : V.Over (Spec (.of ℂ)) := ⟨fV⟩
      haveI : LocallyOfFiniteType (V ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType fV)
      letI : (U : Scheme).Over (Spec (.of ℂ)) := ⟨U.ι ≫ fV⟩
      haveI : LocallyOfFiniteType ((U : Scheme) ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (U.ι ≫ fV))
      have h1 : Order.height ηU = (d : ℕ∞) := by
        have h := TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion ℂ U.ι ηU
        have hιη : U.ι ηU = genericPoint V := rfl
        rw [hιη, hη] at h
        exact h.symm
      have h2 : Order.height ξU = (d : ℕ∞) := by
        have h := TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion ℂ (π ∣_ U) ξU
        rw [hπξU, h1] at h
        exact h.symm
      letI : X'.Over (Spec (.of ℂ)) := ⟨π ≫ fV⟩
      haveI : LocallyOfFiniteType (X' ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (π ≫ fV))
      have h3 := TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion ℂ W0.ι ξU
      rw [h2] at h3
      exact h3
    rw [AlgebraicGeometry.topologicalKrullDim_cycleComponent, hheight]; rfl
  have hπ'res : π'.residueDegree (genericPoint V') = 1 := by
    haveI : IsOpenImmersion (π ∣_ U) := inferInstance
    rw [hπ'def, Scheme.Hom.residueDegree_comp, hι'gen,
      Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion ι' (genericPoint V'), mul_one]
    have e1 : (W0.ι ≫ π).residueDegree ξU = ((π ∣_ U) ≫ U.ι).residueDegree ξU := by
      rw [hcompπ]
    rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks W0.ι ξU,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks U.ι ((π ∣_ U) ξU),
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (π ∣_ U) ξU] at e1
    simpa [hξ'def] using e1
  have hProj' : IsProjective f' := by
    obtain ⟨n, iX, hiXclosed, hiXeq⟩ := hπproj
    have hiXeq' : iX ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (.of ℂ)) = π ≫ fV :=
      hiXeq
    have hcompι : AlgebraicGeometry.IsClosedImmersion (ι' ≫ iX) := by
      let _ := (inferInstance : AlgebraicGeometry.IsClosedImmersion ι')
      let _ := hiXclosed
      infer_instance
    refine ⟨⟨@ProjectiveSpace.Presentation.mk _ _ f' n (ι' ≫ iX) hcompι ?_⟩⟩
    refine (CategoryTheory.Category.assoc ι' iX _).trans ?_
    rw [hiXeq']
    simp only [hf'def, hπ'def, CategoryTheory.Category.assoc]
  -- Hironaka resolution of the integral projective variety `V'`.
  obtain ⟨T, r, ⟨hTint, hTproj⟩, hTsmooth, _hTconn, hTdim, hrproj, ⟨pT, hpT⟩, _⟩ :=
    projective_resolution_of_integral_variety V' f' ⟨inferInstance, hProj'⟩ d hV'dim
  haveI : AlgebraicGeometry.IsIntegral T := hTint
  haveI : IsProjective r := hrproj
  obtain ⟨h1, h2⟩ := genericPoint_and_residueDegree_of_partialIso r pT hpT
  refine ⟨Over.mk (r ≫ f'), hTint, hTproj, hTsmooth,
    LocallyOfFiniteType.isLocallyNoetherian (r ≫ f'), r ≫ π' ≫ iV,
    inferInstance, by
      show (r ≫ π' ≫ iV) ≫ X.hom = r ≫ f'
      simp only [hf'def, hfVdef, hπ'def, CategoryTheory.Category.assoc], ?_, ?_,
    hTdim⟩
  · change (r ≫ π' ≫ iV) (genericPoint T) = x
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h1, hπ'gen, hgenV]
  · change (r ≫ π' ≫ iV).residueDegree (genericPoint T) = 1
    rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp, h1, h2, hπ'gen, hπ'res,
      Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion iV (genericPoint V)]

open Classical in
/-- The identity closed-subscheme cycle of an integral scheme of dimension `d` is the single
generic point. -/
private theorem closedSubschemeCycle_id_eq_single_of_isIntegral {T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral T] [IsLocallyNoetherian T] {d : ℕ}
    (hd : genericPoint T ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T (d : ℤ)) :
    HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T) (d : ℤ) =
      ⟨Function.locallyFinsuppWithin.single (genericPoint T) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hd⟩ := by
  classical
  apply Subtype.ext
  ext y
  by_cases hy : y = genericPoint T
  · subst hy
    have hm : genericPoint T ∈ genericPoints T := by
      rw [genericPoints_eq_singleton]; rfl
    have h := HodgeAtoms.Chow.closedSubschemeCycle_apply_of_generic (𝟙 T) (d : ℤ)
      (genericPoint T) hm hd
    have hid : (𝟙 T) (genericPoint T) = genericPoint T := rfl
    rw [hid] at h
    rw [h]
    rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl]
    have hlen : Module.length (T.presheaf.stalk (genericPoint T))
        (T.presheaf.stalk (genericPoint T)) = 1 := by
      have h : IsField (T.presheaf.stalk (genericPoint T)) :=
        AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents T _
          (by simp [irreducibleComponents_eq_singleton])
      exact Stacks.Chow.length_self_eq_one_of_isField h
    rw [hlen]; rfl
  · have hny : y ∉ genericPoints T := by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton_iff.not.mpr hy
    have h0 : (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T) (d : ℤ) :
        AlgebraicGeometry.AlgebraicCycle T ℤ) y = 0 := by
      by_contra hne
      obtain ⟨z, hz, hzy⟩ :=
        HodgeAtoms.Chow.closedSubschemeCycle_exists_genericPoint_of_ne_zero (𝟙 T) (d : ℤ) y hne
      have hzy' : z = y := hzy
      exact hny (hzy' ▸ hz)
    rw [h0, Function.locallyFinsuppWithin.single_apply, if_neg hy]

open Classical in
/-- A rational Chow class on a quasi-compact locally Noetherian complex scheme is a finite
rational linear combination of single-point cycles of dimension `d`. -/
private theorem rationalTensor_eq_sum_single {Z : Scheme.{0}} [IsLocallyNoetherian Z]
    [CompactSpace Z] {d : ℕ}
    (w : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup Z (d : ℤ)) :
    ∃ (m : ℕ) (c : Fin m → ℚ) (x : Fin m → Z)
      (hx : ∀ i, x i ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z (d : ℤ)),
      w = ∑ i : Fin m, c i • ((1 : ℚ) ⊗ₜ[ℤ]
        TauCeti.AlgebraicGeometry.Chow.cycleClass
          ⟨Function.locallyFinsuppWithin.single (x i) (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension (hx i)⟩) := by
  classical
  have hterm : ∀ (c : ℚ) (k : ℤ) (t : TauCeti.AlgebraicGeometry.Chow.ChowGroup Z (d : ℤ)),
      c ⊗ₜ[ℤ] (k • t) = (c * (k : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] t) := by
    intro c k t
    calc c ⊗ₜ[ℤ] (k • t) = k • (c ⊗ₜ[ℤ] t) := by rw [TensorProduct.tmul_smul]
      _ = (k • c) ⊗ₜ[ℤ] t := by rw [TensorProduct.smul_tmul']
      _ = (((k : ℚ) * c) • (1 : ℚ)) ⊗ₜ[ℤ] t := by rw [zsmul_eq_mul, smul_eq_mul, mul_one]
      _ = ((k : ℚ) * c) • ((1 : ℚ) ⊗ₜ[ℤ] t) := TensorProduct.smul_tmul' _ _ _
      _ = (c * (k : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] t) := by rw [mul_comm]
  have key : ∀ w : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup Z (d : ℤ),
      ∃ (m : ℕ) (c : Fin m → ℚ) (x : Fin m → Z)
        (hx : ∀ i, x i ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z (d : ℤ)),
        w = ∑ i : Fin m, c i • ((1 : ℚ) ⊗ₜ[ℤ]
          TauCeti.AlgebraicGeometry.Chow.cycleClass
            ⟨Function.locallyFinsuppWithin.single (x i) (1 : ℤ),
              HodgeAtoms.Chow.single_mem_cyclesOfDimension (hx i)⟩) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
    | tmul q a =>
      obtain ⟨β, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective a
      have hloc : LocallyFiniteSupport (β : Z → ℤ) := by
        intro y
        obtain ⟨u, hu, hfin⟩ := β.val.supportLocallyFiniteWithinDomain y (Set.mem_univ y)
        exact ⟨u, hu, hfin⟩
      have hfin : (Function.support (β : Z → ℤ)).Finite := by
        have h := hloc.finite_inter_support_of_isCompact (W := Set.univ) isCompact_univ
        rwa [Set.univ_inter] at h
      set s : Finset Z := hfin.toFinset with hsdef
      have hpt : ∀ y ∈ s, y ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z (d : ℤ) := by
        intro y hy
        have hy0 : (β : Z → ℤ) y ≠ 0 := by
          rw [hsdef, Set.Finite.mem_toFinset] at hy
          exact hy
        exact TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mp β.2 hy0
      have hval : β.val = ∑ y ∈ s.attach, (β.val y.val) •
          Function.locallyFinsuppWithin.single y.val (1 : ℤ) := by
        have h := Function.locallyFinsuppWithin.sum_apply_smul_single_eq_self_on_univ
          (D := β.val) hfin
        calc β.val = ∑ z ∈ s, Function.locallyFinsuppWithin.single z (β.val z) := by
              conv_lhs => rw [← h, ← hsdef]
          _ = ∑ y ∈ s.attach, (β.val y.val) •
              Function.locallyFinsuppWithin.single y.val (1 : ℤ) :=
              (Finset.sum_congr rfl fun y _ => by
                ext z
                by_cases h : y = z
                · subst h
                  simp [Function.locallyFinsuppWithin.single_apply]
                · simp [h, Ne.symm h, Function.locallyFinsuppWithin.single_apply]).trans
                ((Finset.sum_coe_sort s (fun y : Z => (β.val y) •
                  Function.locallyFinsuppWithin.single y (1 : ℤ))).symm.trans
                  (Finset.sum_coe_sort_eq_attach s (fun y : s => (β.val y.val) •
                    Function.locallyFinsuppWithin.single y.val (1 : ℤ))))
      have hβ : β = ∑ y ∈ s.attach, (β.val y) •
          (⟨Function.locallyFinsuppWithin.single y.val (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension (hpt y.val y.2)⟩ :
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z (d : ℤ)) := by
        apply Subtype.ext
        conv_lhs => rw [hval]
        symm
        exact map_sum (AddSubgroup.subtype
          (TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z (d : ℤ))) _ _
      have hexpand : q ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β =
          ∑ y ∈ s.attach, (q * (β.val y.val : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ]
            TauCeti.AlgebraicGeometry.Chow.cycleClass
              ⟨Function.locallyFinsuppWithin.single y.val (1 : ℤ),
                HodgeAtoms.Chow.single_mem_cyclesOfDimension (hpt y.val y.2)⟩) := by
        conv_lhs => rw [hβ]
        rw [map_sum, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [map_zsmul, hterm]
      refine ⟨s.card, fun i => q * ((β.val (s.equivFin.symm i).val : ℚ)),
        fun i => (s.equivFin.symm i).val, fun i => hpt _ (s.equivFin.symm i).2, ?_⟩
      rw [hexpand, ← Finset.sum_coe_sort_eq_attach, ← Equiv.sum_comp s.equivFin.symm]
    | add w1 w2 ih1 ih2 =>
      obtain ⟨m1, c1, x1, hx1, hw1⟩ := ih1
      obtain ⟨m2, c2, x2, hx2, hw2⟩ := ih2
      refine ⟨m1 + m2, Fin.append c1 c2, Fin.append x1 x2, ?_, ?_⟩
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          exact hx1 j
        · intro j
          rw [Fin.append_right]
          exact hx2 j
      · rw [hw1, hw2, Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
  exact key w

/-- Every rational `d`-dimensional Chow class on a proper separated Deligne–Mumford stack of
finite type over `ℂ` is a finite `ℚ`-linear combination of pushforwards of fundamental classes
from smooth integral projective varieties of dimension `d` mapping to the stack. -/
@[blueprint "proper_dm_stack_chow_smooth_projective_generators"]
theorem properDMStackChow_smoothProjective_generators
    (M : StackOver (Spec (.of ℂ)))
    (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hMprop : dmFiniteTypeProperStacks.IsProperStack M)
    (d : ℕ) (a : rationalChowGroup M.X (d : ℤ)) :
    ∃ (m : ℕ) (c : Fin m → ℚ) (T : Fin m → Over (Spec (.of ℂ)))
      (_hInt : ∀ i, AlgebraicGeometry.IsIntegral (T i).left)
      (hNoeth : ∀ i, IsLocallyNoetherian (T i).left)
      (hProj : ∀ i, IsProjective (T i).hom)
      (_hSmooth : ∀ i, SmoothOfRelativeDimension d (T i).hom)
      (f : ∀ i, StackOver.Hom ⟨schemeStack (T i).left, schemeStackMap (T i).hom⟩ M)
      (t : ∀ i, rationalChowGroup (schemeStack (T i).left) (d : ℤ)),
      (∀ i,
        letI : IsLocallyNoetherian (T i).left := hNoeth i
        letI : IsProjective (T i).hom := hProj i
        letI : (T i).left.Over (Spec (.of ℂ)) := ⟨(T i).hom⟩
        letI : LocallyOfFiniteType ((T i).left ↘ Spec (.of ℂ)) :=
          inferInstanceAs (LocallyOfFiniteType (T i).hom)
        LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (T i).left (d : ℤ)).toIntLinearMap (t i) =
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (T i).left) (d : ℤ))) ∧
      a = ∑ i : Fin m,
        letI : IsProjective (T i).hom := hProj i
        c i • chowProperPushforward ℂ (d : ℤ)
          (schemeStackOver_dm_ft (T i)) hM (f i)
          (properDMStack_hom_isProper (schemeStackOver_dm_ft (T i)) hM
            (schemeStackOver_isProper (T i)) (f i))
          (t i) := by
  classical
  obtain ⟨Z, p, hcover⟩ := finiteSchemeCoverExists M hM
  obtain ⟨hZ, hp, hsurj⟩ := finiteSchemeCoverPushforwardSurjective M hM Z p hcover
  obtain ⟨hsub, hsurj'⟩ := hsurj (d : ℤ)
  obtain ⟨z, hz⟩ := hsurj' a
  obtain ⟨α, hα⟩ := (rationalEquivalenceSubspace ℂ
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) hZ
      (d : ℤ)).mkQ_surjective
    ((rationalChowQuotientComparison
      (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) hZ
      (d : ℤ)).exists.choose.symm z)
  have haz : chowProperPushforward ℂ (d : ℤ) hZ hM p hp z = a := by
    have hzα : z = (rationalChowQuotientComparison
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map (Over.hom Z)))) hZ
        (d : ℤ)).exists.choose (Submodule.Quotient.mk α) := by
      simp only [← Submodule.mkQ_apply, hα, LinearEquiv.apply_symm_apply]
    rw [hzα, chowProperPushforward_cycleClass hZ hM p hp (d : ℤ) α]
    have h2 := hz
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
    rw [← hα] at h2
    simp only [Submodule.mkQ_apply] at h2
    rw [Submodule.mapQ_apply] at h2
    exact h2
  -- `Z → Spec ℂ` is proper, hence finite type and locally Noetherian; `Z` is quasi-compact.
  haveI : IsSeparated Z.hom := hcover.2.2.2.1
  haveI : LocallyOfFiniteType Z.hom := hcover.2.2.2.2.1
  haveI : QuasiCompact Z.hom := hcover.2.2.2.2.2.1
  haveI : IsProper Z.hom := by
    letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    haveI : IsSeparated (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (IsSeparated (𝟙 (Spec (.of ℂ))))
    haveI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    haveI : QuasiCompact (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
    have hTspec : IsDeligneMumford
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
            (𝟙 (Spec (.of ℂ)))))).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
            (𝟙 (Spec (.of ℂ)))))) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
            (𝟙 (Spec (.of ℂ)))))) :=
      schemeStackOver_dm_ft (Over.mk (𝟙 (Spec (.of ℂ))))
    set hMbase : StackOver.Hom M
        (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
          (𝟙 (Spec (.of ℂ)))))) :=
      Over.homMk M.toBase (by
        simp only [StackOver.toOver, Over.mk_hom]
        apply strongTrans_eq_of_pt
        intro T x
        rfl) with hMbasedef
    have hMbase_proper : IsProperMorphismDMStacks hM hTspec hMbase :=
      properDMStack_hom_isProper hM hTspec hMprop hMbase
    have hfC : IsProperMorphismDMStacks hZ hTspec
        (show (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
            (Over.hom Z)))).toOver ⟶
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
            (𝟙 (Spec (.of ℂ)))))).toOver from p ≫ hMbase) :=
      dmStackProperComposition hZ hM hTspec p hMbase hp hMbase_proper
    have hf_eq : (show (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
            (Over.hom Z)))).toOver ⟶
          (StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map
            (𝟙 (Spec (.of ℂ)))))).toOver from p ≫ hMbase).left =
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map Z.hom) := by
      change p.left ≫ M.toBase = _
      exact Over.w p
    exact schemeProper_of_stackProper Z.hom hZ hTspec _ hf_eq hfC
  haveI : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  haveI : CompactSpace Z.left := (AlgebraicGeometry.quasiCompact_iff_compactSpace Z.hom).mp inferInstance
  letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
  letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Z.hom)
  -- The scheme-stack form of `Z`, its DM-ft hypothesis, and `p` in that form.
  set ZS : StackOver (Spec (.of ℂ)) := ⟨schemeStack Z.left, schemeStackMap Z.hom⟩ with hZSdef
  have hZS : IsDeligneMumford ZS.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ZS ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ZS := hZ
  set pz : StackOver.Hom ZS M := p with hpzdef
  -- The scheme comparison for `Z` and expansion of the image of `z`.
  set eZ := (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (d : ℤ)).choose with heZdef
  have heZ := (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (d : ℤ)).choose_spec
  obtain ⟨m, c, x, hxmem, hw⟩ := rationalTensor_eq_sum_single
    (LinearMap.lTensor ℚ eZ.toAddMonoidHom.toIntLinearMap z)
  -- For each `i`, a smooth projective model over the point `x i`.
  have hpoint : ∀ i, ∃ (T : Over (Spec (.of ℂ))) (_ : AlgebraicGeometry.IsIntegral T.left)
      (_ : IsProjective T.hom) (_ : SmoothOfRelativeDimension d T.hom)
      (_ : IsLocallyNoetherian T.left),
      ∃ g : T.left ⟶ Z.left, IsProper g ∧ g ≫ Z.hom = T.hom ∧
        g (genericPoint T.left) = x i ∧ g.residueDegree (genericPoint T.left) = 1 ∧
        topologicalKrullDim T.left = (d : WithBot ℕ∞) :=
    fun i => exists_smooth_projective_over_point_of_proper Z d (x i) (hxmem i)
  choose T hTint hTproj hTsmooth hTnoeth g hg using hpoint
  haveI : ∀ i, IsProjective (T i).hom := hTproj
  -- Fundamental classes `t i` on the `T i`, and their counterparts `zi i` on `Z`.
  have htdef : ∀ i, ∃ t : rationalChowGroup (schemeStack (T i).left) (d : ℤ),
      letI : IsLocallyNoetherian (T i).left := hTnoeth i
      letI : (T i).left.Over (Spec (.of ℂ)) := ⟨(T i).hom⟩
      letI : LocallyOfFiniteType ((T i).left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (T i).hom)
      LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (T i).left (d : ℤ)).toIntLinearMap t =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (T i).left) (d : ℤ)) := by
    intro i
    letI : IsLocallyNoetherian (T i).left := hTnoeth i
    letI : (T i).left.Over (Spec (.of ℂ)) := ⟨(T i).hom⟩
    letI : LocallyOfFiniteType ((T i).left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (T i).hom)
    set e := (exists_addEquiv_chowGroup_schemeStack ℂ (T i).left (d : ℤ)).choose with hedef
    have he := (exists_addEquiv_chowGroup_schemeStack ℂ (T i).left (d : ℤ)).choose_spec
    have hhom : chowGroupSchemeStackHom ℂ (T i).left (d : ℤ) = e.toAddMonoidHom :=
      (chowGroupSchemeStackHom_eq_of_compat ℂ (T i).left (d : ℤ) e.toAddMonoidHom he).symm
    refine ⟨LinearMap.lTensor ℚ e.symm.toAddMonoidHom.toIntLinearMap
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (T i).left) (d : ℤ))), ?_⟩
    have hcomp : e.toAddMonoidHom.toIntLinearMap.comp
        e.symm.toAddMonoidHom.toIntLinearMap = LinearMap.id := by
      ext y
      simp
    show LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (T i).left (d : ℤ)).toIntLinearMap
        (LinearMap.lTensor ℚ e.symm.toAddMonoidHom.toIntLinearMap
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (T i).left) (d : ℤ)))) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (T i).left) (d : ℤ))
    rw [hhom, ← LinearMap.lTensor_comp_apply, hcomp]
    simp
  choose t ht using htdef
  have hzdef : ∀ i, ∃ zi : rationalChowGroup (schemeStack Z.left) (d : ℤ),
      LinearMap.lTensor ℚ eZ.toAddMonoidHom.toIntLinearMap zi =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          ⟨Function.locallyFinsuppWithin.single (x i) (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension (hxmem i)⟩ := by
    intro i
    refine ⟨LinearMap.lTensor ℚ eZ.symm.toAddMonoidHom.toIntLinearMap
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single (x i) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hxmem i)⟩), ?_⟩
    have hcomp : eZ.toAddMonoidHom.toIntLinearMap.comp
        eZ.symm.toAddMonoidHom.toIntLinearMap = LinearMap.id := by
      ext y
      simp
    rw [← LinearMap.lTensor_comp_apply, hcomp]
    simp
  choose zi hzi using hzdef
  have hinjZ : Function.Injective
      (LinearMap.lTensor ℚ eZ.toAddMonoidHom.toIntLinearMap) := by
    apply Function.LeftInverse.injective
      (g := LinearMap.lTensor ℚ eZ.symm.toAddMonoidHom.toIntLinearMap)
    intro u
    have hcomp : eZ.symm.toAddMonoidHom.toIntLinearMap.comp
        eZ.toAddMonoidHom.toIntLinearMap = LinearMap.id := by
      ext y
      simp
    rw [← LinearMap.lTensor_comp_apply, hcomp]
    simp
  have hsmul : ∀ (c : ℚ) (u : rationalChowGroup (schemeStack Z.left) (d : ℤ)),
      LinearMap.lTensor ℚ eZ.toAddMonoidHom.toIntLinearMap (c • u) =
        c • LinearMap.lTensor ℚ eZ.toAddMonoidHom.toIntLinearMap u := by
    intro c u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul q m =>
      rw [show c • (q ⊗ₜ[ℤ] m) = (c • q) ⊗ₜ[ℤ] m from
          (TensorProduct.smul_tmul' c q m).symm,
        LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        show c • (q ⊗ₜ[ℤ] (eZ.toAddMonoidHom.toIntLinearMap m)) =
          (c • q) ⊗ₜ[ℤ] (eZ.toAddMonoidHom.toIntLinearMap m) from
          (TensorProduct.smul_tmul' c q _).symm]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  have hzexpand : z = ∑ i : Fin m, c i • zi i := by
    apply hinjZ
    rw [hw, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hsmul, hzi])
  -- Stack maps `q i : h_{T i} → h_Z` induced by `g i`.
  have hqdef : ∀ i, ∃ q : StackOver.Hom
      ⟨schemeStack (T i).left, schemeStackMap (T i).hom⟩ ZS,
      q.left = schemeStackMap (g i) := by
    intro i
    refine ⟨Over.homMk (schemeStackMap (g i)) ?_, rfl⟩
    show (schemeStackMap (g i)).vcomp (schemeStackMap Z.hom) =
      schemeStackMap (T i).hom
    rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, (hg i).2.1]
  choose q hq using hqdef
  have hT : ∀ i, IsDeligneMumford
        (⟨schemeStack (T i).left, schemeStackMap (T i).hom⟩ : StackOver (Spec (.of ℂ))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (⟨schemeStack (T i).left, schemeStackMap (T i).hom⟩ : StackOver (Spec (.of ℂ))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (⟨schemeStack (T i).left, schemeStackMap (T i).hom⟩ : StackOver (Spec (.of ℂ))) := by
    intro i
    haveI : IsProjective (T i).hom := hTproj i
    exact schemeStackOver_dm_ft (T i)
  have hqproper : ∀ i, IsProperMorphismDMStacks (hT i) hZS (q i) := by
    intro i
    haveI : IsProjective (T i).hom := hTproj i
    haveI : IsProper (T i).hom := inferInstance
    exact properDMStack_hom_isProper (hT i) hZS (schemeStackOver_isProper (T i)) (q i)
  -- The key computation: pushforward along `q i` sends `t i` to `zi i`.
  have hkey : ∀ i, chowProperPushforward ℂ (d : ℤ) (hT i) hZS (q i) (hqproper i) (t i) =
      zi i := by
    intro i
    haveI : AlgebraicGeometry.IsIntegral (T i).left := hTint i
    haveI : IsProjective (T i).hom := hTproj i
    haveI : IsLocallyNoetherian (T i).left := hTnoeth i
    haveI : SmoothOfRelativeDimension d (T i).hom := hTsmooth i
    letI : (T i).left.Over (Spec (.of ℂ)) := ⟨(T i).hom⟩
    letI : LocallyOfFiniteType ((T i).left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (T i).hom)
    haveI : IsProper (g i) := (hg i).1
    haveI : IsProper ((Over.homMk (g i) (hg i).2.1).left) := (hg i).1
    have hgenmem : genericPoint (T i).left ∈
        TauCeti.AlgebraicGeometry.Chow.pointsOfDimension (T i).left (d : ℤ) :=
      HodgeAtoms.genericPoint_mem_pointsOfDimension_of_smooth (T i) d
    have ht' : LinearMap.lTensor ℚ
          ((exists_addEquiv_chowGroup_schemeStack ℂ (T i).left (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap)
          (t i) =
        (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (T i).left) (d : ℤ)) := by
      have hhom : chowGroupSchemeStackHom ℂ (T i).left (d : ℤ) =
          (exists_addEquiv_chowGroup_schemeStack ℂ (T i).left (d : ℤ)).choose.toAddMonoidHom :=
        (chowGroupSchemeStackHom_eq_of_compat ℂ (T i).left (d : ℤ) _
          (exists_addEquiv_chowGroup_schemeStack ℂ (T i).left (d : ℤ)).choose_spec).symm
      rw [← hhom]
      exact ht i
    have h := schemeStack_chowProperPushforward ℂ (T i) Z
      (Over.homMk (g i) (hg i).2.1) (d : ℤ) (hT i) hZS (q i) (hq i) (hqproper i) (t i)
    have hfund : TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (T i).left) (d : ℤ)) =
        TauCeti.AlgebraicGeometry.Chow.cycleClass
          ⟨Function.locallyFinsuppWithin.single (genericPoint (T i).left) (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hgenmem⟩ :=
      congrArg _ (closedSubschemeCycle_id_eq_single_of_isIntegral hgenmem)
    have hmap := HodgeAtoms.chowMap_point (Over.homMk (g i) (hg i).2.1) hgenmem (hxmem i)
      (hg i).2.2.1 (hg i).2.2.2.1
    apply hinjZ
    rw [h, hzi i, ht', LinearMap.lTensor_tmul, hfund]
    exact congrArg _ hmap
  refine ⟨m, c, T, hTint, hTnoeth, hTproj, hTsmooth, fun i => (q i ≫ pz : (⟨schemeStack (T i).left, schemeStackMap (T i).hom⟩ : StackOver (Spec (.of ℂ))).toOver ⟶ M.toOver), t, ?_, ?_⟩
  · intro i
    exact ht i
  · rw [← haz, hzexpand]
    trans (∑ i, c i • chowProperPushforward ℂ (d : ℤ) hZ hM p hp (zi i))
    · exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hkey i]
      have hcomp := (chowProperPushforward_comp ℂ (d : ℤ) (hT i) hZS hM (q i) pz
        (hqproper i) hp).2
      have hpt := LinearMap.congr_fun hcomp (t i)
      simp only [LinearMap.comp_apply] at hpt
      exact congrArg (fun u => c i • u) hpt.symm

end HodgeAtoms.Stack
