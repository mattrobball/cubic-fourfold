module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.uniqueness.api

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induction_comparison.chern
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induction_comparison.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.chern_commute
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedAssociativity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_induced.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback_indep_aux
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap
import HodgeAtoms.Nodes.«def».chow.equivariant_op_cap_maps_piece
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient T (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

open scoped DirectSum
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i
local notation "C" => Classical.choose (equivariantChernOperations_compatible (K := ℂ))

/-- The induced test triangle identifies the two pullbacks. -/
theorem bigJFixed_induced_bundle (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1)
    (d : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action)
    (hd : IsTorsorQuotientCoconeEvaluationId T X.stack (stackActionQuotientSliceStack T X.stack X.action)
      X.action d (𝟙 _))
    (B : StackFiniteLocallyFreeModule (Q X).X)
    (B' : StackFiniteLocallyFreeModule (Q (X.restrictGroup ρ)).X)
    (hB : Nonempty (B'.carrier ≅ (stackFiniteLocallyFree_pullback
      (stackActionQuotientChangeGroupMap T ρ X.stack X.action d).left B).carrier))
    (j : ℤ)
    (a : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (Q w.source) (a.mixed (qMap (X.restrictGroup ρ))))
    (hi : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a w e) :
  let Z := X.restrictGroup ρ
  let g := EquivariantChowTest.mk Z (𝟙 Z.action.action)
  let W := w.source
  let _M := a.mixed (qMap Z)
  let p := (a.toQuotient (qMap Z)).left
  let u := (stackActionQuotientMap T Z.stack Z.stack Z.action Z.action g.hom).left
  let _q := (stackActionQuotientChangeGroupMap T ρ X.stack X.action d).left
  let G := stackFiniteLocallyFree_pullback (p.vcomp u) B'
  Nonempty ((stackFiniteLocallyFree_pullback e.left G).carrier ≅
      (stackFiniteLocallyFree_pullback
        (stackActionQuotientMap T W.stack X.stack W.action X.action w.hom).left B).carrier) := by
    intro Z g W M p u q G
    obtain ⟨tri⟩ := equivariantChowInducedTest_triangle ρ X j d hd a w e hi
    obtain ⟨sid⟩ := stackActionQuotientMap_id_iso T Z.stack Z.action
    let p₀ : M.X.toSchPseudofunctor ⟶ (Q Z).X.toSchPseudofunctor := p
    let cell := (p₀ ◁ᵢ sid) ≪≫ (ρ_ p₀)
    have su : Nonempty ((stackFiniteLocallyFree_pullback (p.vcomp u) B').carrier ≅
        (stackFiniteLocallyFree_pullback p B').carrier) :=
      ⟨(stackFiniteLocallyFree_pullbackCompIso p u B').symm ≪≫
        (stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso p u p
          cell B').some⟩
    exact ⟨stackFiniteLocallyFree_pullbackCarrierIsoAux e.left (su.some ≪≫
      stackFiniteLocallyFree_pullbackCarrierIsoAux p hB.some ≪≫
      stackFiniteLocallyFree_pullbackCompIso p q B) ≪≫
      (stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso e.left (p.vcomp q) _ tri B).some⟩

/-- Chern cap on two consecutive components of the same induction test. -/
theorem bigJFixed_induced_chern (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1)
    (d : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action)
    (hd : IsTorsorQuotientCoconeEvaluationId T X.stack (stackActionQuotientSliceStack T X.stack X.action)
      X.action d (𝟙 _))
    (B : StackFiniteLocallyFreeModule (Q X).X)
    (B' : StackFiniteLocallyFreeModule (Q (X.restrictGroup ρ)).X)
    (hB : Nonempty (B'.carrier ≅ (stackFiniteLocallyFree_pullback
      (stackActionQuotientChangeGroupMap T ρ X.stack X.action d).left B).carrier))
    (j : ℤ)
    (a : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (Q w.source) (a.mixed (qMap (X.restrictGroup ρ))))
    (hi : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a w e)
    (hY : Nonempty (GeometricPoint (X.restrictGroup ρ).toStackOver.X))
    (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (he : ∀ U : Scheme.{0}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (ha : (X.restrictGroup ρ).toStackOver.chowDimension - (j - 1) < (a.codim : ℤ))
    (c : equivariantOperationalChowRing X) (c' : equivariantOperationalChowRing (X.restrictGroup ρ))
    (hc : c.val = (equivariantChowChernClass X B 1).val)
    (hc' : c'.val = (equivariantChowChernClass (X.restrictGroup ρ) B' 1).val)
    (vρ : EquivariantChowGroup (X.restrictGroup ρ) j) :
  let Z := X.restrictGroup ρ
  let g := EquivariantChowTest.mk Z (𝟙 Z.action.action)
  let y := c.val
  let t := c'.val g
  let incl := DirectSum.of (fun j : ℤ => EquivariantChowGroup Z j)
  let a' : EdidinGrahamStablePair (K := ℂ) 1 (j - 1) Z.toStackOver.chowDimension :=
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
  let F := equivariantChowInducedTestComparison Z w.source j a hY hW e he
  let F' := equivariantChowInducedTestComparison Z w.source (j - 1) a' hY hW e he
  let I := DirectSum.of (fun i : ℤ => EquivariantChowGroup w.source i)
  let D := fun m : ℤ => m + a.pair.dimension - (1 : ℕ) + (1 : ℕ)
  ∃ out : EquivariantChowGroup Z (j-1), t (incl j vρ) = incl (j-1) out ∧
    y w (I (D j) (F vρ)) = I (D (j-1)) (F' out) := by
  intro Z g y t incl a' F F' I D
  let W := w.source
  let M := a.mixed (qMap Z)
  let hM := (Z.comparisons j).mixedDM a
  let p := (a.toQuotient (qMap Z)).left
  let u := (stackActionQuotientMap T Z.stack Z.stack Z.action Z.action g.hom).left
  let q := (stackActionQuotientChangeGroupMap T ρ X.stack X.action d).left
  let G := stackFiniteLocallyFree_pullback (p.vcomp u) B'
  have hG := bigJFixed_induced_bundle ρ X d hd B B' hB j a w e hi
  dsimp only at hG
  let k := j + a.pair.dimension - (1 : ℕ)
  let z : rationalChowGroup M.X k := equivariantChowEval Z j hY a vρ
  have hn : k - 1 = j - 1 + a.pair.dimension - (1 : ℕ) := by dsimp [k]; omega
  let z' := rationalChowReindex hn (C M hM G 1 k z)
  let L := equivariantChowEval Z (j - 1) hY a'
  let out := L.symm z'
  have hz : t (incl j vρ) = incl (j-1) out := by
    dsimp only [t]
    rw [hc']
    exact equivariantChowChernClass_apply_lof_of_rank_one B' g j hY a ha vρ
  have hw : y w (I (D j) (F vρ)) = I (D (j-1)) (F' out) := by
    let A := fun i => Classical.choose (equivariantChowTorsorComparison_exists W M hM hW e he i)
    have hre : ∀ {i i' : ℤ} (hi : i = i') (t : rationalChowGroup M.X i),
        inc[W, i + (1 : ℕ)] (A i t) = inc[W, i' + (1 : ℕ)] (A i' (rationalChowReindex hi t)) := by
      intro i i' hi t
      subst i'
      rw [rationalChowReindex_rfl]
    have ht : F vρ = A k z := equivariantChowInducedTestComparison_apply Z W j a hY hW e he vρ
    dsimp only [y]
    rw [hc, ht]
    refine (torsorComparison_chern w M hM hW e he B G hG k z).trans ?_
    refine (hre hn (C M hM G 1 k z)).trans ?_
    have ht' : F' (L.symm z') = A (j - 1 + a.pair.dimension - (1 : ℕ)) (L (L.symm z')) :=
      equivariantChowInducedTestComparison_apply Z W (j - 1) a' hY hW e he (L.symm z')
    exact congrArg (I (D (j-1))) (ht'.trans
      (congrArg (A (j - 1 + a.pair.dimension - (1 : ℕ))) (L.apply_symm_apply z'))).symm
  exact ⟨out, hz, hw⟩

/-- The comparison realizes restriction as total flat pullback on a summand. -/
theorem bigJFixed_induced_flat (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1)
    (j : ℤ)
    (a : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (Q w.source) (a.mixed (qMap (X.restrictGroup ρ))))
    (hi : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a w e)
    (hY : Nonempty (GeometricPoint (X.restrictGroup ρ).toStackOver.X))
    (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (he : ∀ U : Scheme.{0}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (v : EquivariantChowGroup X j) :
    let f := (coherentActionUnderlyingMap T w.source.stack w.source.action X.stack X.action w.hom).left
    ∃ (hf : IsFlatMorphismDMStacks f) (hd : IsPureRelativeDimensionDMStacks f a.pair.dimension),
      inc[w.source, j + a.pair.dimension - (1 : ℕ) + (1 : ℕ)]
        (equivariantChowInducedTestComparison (X.restrictGroup ρ) w.source j a hY hW e he
          (equivariantChowHomologicalRestriction ρ X j v)) =
        equivariantChowTotalFlat w.source X w.hom hf a.pair.dimension hd (inc[X, j] v) := by
  intro f
  obtain ⟨hf, hdim, h₁⟩ := bigJFixed_induced_eq ρ X j a hY w hW e he hi
  refine ⟨hf, hdim, ?_⟩
  let Z := X.restrictGroup ρ
  let vj := inc[X, j] v
  let π := w.hom
  let m := a.pair.dimension
  let F := equivariantChowInducedTestComparison Z w.source j a hY hW e he
  let P := equivariantChowTotalFlat w.source X π hf m hdim
  let I := DirectSum.of (fun i : ℤ => EquivariantChowGroup w.source i)
  let D := fun m : ℤ => m + a.pair.dimension - (1 : ℕ) + (1 : ℕ)
  have hD (m : ℤ) : D m = m + (a.pair.dimension : ℤ) := by unfold D; omega
  let vρ := equivariantChowHomologicalRestriction ρ X j v
  have hF : I (D j) (F vρ) = P vj :=
    (Stacks.Chow.directSum_of_eq_of_heq (E := fun i : ℤ => EquivariantChowGroup w.source i)
      (hD j) (F vρ) (equivariantChowFlatPullback w.source X π hf m hdim j v)
      ((h₁ v _).mp rfl)).trans (equivariantChowTotalFlat_lof w.source X π hf m hdim j v).symm
  exact hF

/-- At a flat test the value is determined on pullbacks by the identity test. -/
theorem bigJFixed_opCap_flat (X : AffineEquivariantDMStack ℂ 1) (w : EquivariantChowTest X)
    (c : equivariantOperationalChowRing X)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap T w.source.stack w.source.action X.stack X.action w.hom).left)
    (m : ℕ) (hdim : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap T w.source.stack w.source.action X.stack X.action w.hom).left m)
    (x : equivariantChowTotalModule X) :
    let P := equivariantChowTotalFlat w.source X w.hom hf m hdim
    c.val w (P x) = P (equivariantOpCap X c x) := by
  intro P
  have hnat : EquivariantChowTestMap X c.val := equivariantOperationalChow_isNatural X c
  rw [equivariantOpCap_apply_operatorAt]
  have hwmap : c.val w = c.val (EquivariantChowTest.mk w.source (w.hom ≫ 𝟙 X.action.action)) :=
    hnat.1 w.source w.hom _ ⟨(ρ_ w.hom).symm⟩
  rw [hwmap]
  exact hnat.2.2.1 w.source X w.hom hf m hdim (𝟙 X.action.action) x

/-- A degreewise cap comparison extends additively to total Chow. -/
theorem bigJFixed_opCap_total (X Z : AffineEquivariantDMStack ℂ 1)
    (c : equivariantOperationalChowRing X) (c' : equivariantOperationalChowRing Z)
    (hp : c.val ∈ EquivariantOperationalChowClass X 1)
    (r : ∀ j : ℤ, EquivariantChowGroup X j →ₗ[ℚ] EquivariantChowGroup Z j)
    (E : equivariantChowTotalModule X ≃+ equivariantChowTotalModule Z)
    (hE : ∀ (j : ℤ) (z : EquivariantChowGroup X j), E (inc[X, j] z) = inc[Z, j] (r j z))
    (h : ∀ (j : ℤ) (v : EquivariantChowGroup X j) (v' : EquivariantChowGroup X (j-1)),
      equivariantOpCap X c (inc[X, j] v) = inc[X, j-1] v' →
      equivariantOpCap Z c' (inc[Z, j] (r j v)) = inc[Z, j-1] (r (j-1) v'))
    (x : equivariantChowTotalModule X) :
    E (equivariantOpCap X c x) = equivariantOpCap Z c' (E x) := by
  let u := equivariantOpCap X c
  let t := equivariantOpCap Z c'
  refine DirectSum.induction_on (β := fun i => EquivariantChowGroup X i)
    (motive := fun v => E (u v) = t (E v)) x ?_ ?_ ?_
  · exact ((congrArg E (map_zero u)).trans (map_zero E)).trans
      ((congrArg t (map_zero E)).trans (map_zero t)).symm
  · intro j v
    change E (u (inc[X, j] v)) = t (E (inc[X, j] v))
    obtain ⟨v', hv'⟩ := equivariantOpCap_of_mem_class_maps_piece X c hp (i := j)
      ⟨inc[X, j] v, v, rfl⟩
    have hout : u (inc[X, j] v) = inc[X, j-1] v' := hv'.symm
    exact (congrArg E hout).trans ((hE _ v').trans
      ((h j v v' hout).symm.trans (congrArg t (hE j v).symm)))
  · intro v w hv hw
    exact ((congrArg E (map_add u v w)).trans (map_add E _ _)).trans
      ((congrArg₂ (· + ·) hv hw).trans
        ((congrArg t (map_add E v w)).trans (map_add t _ _)).symm)

set_option cleanup.letToHave false
/-- Chern cap commutes with homological restriction on each homogeneous component. -/
theorem bigJFixed_chern_generator (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1)
    (d : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action)
    (hd : IsTorsorQuotientCoconeEvaluationId T X.stack (stackActionQuotientSliceStack T X.stack X.action)
      X.action d (𝟙 _))
    (B : StackFiniteLocallyFreeModule (Q X).X)
    (B' : StackFiniteLocallyFreeModule (Q (X.restrictGroup ρ)).X)
    (hB : Nonempty (B'.carrier ≅ (stackFiniteLocallyFree_pullback
      (stackActionQuotientChangeGroupMap T ρ X.stack X.action d).left B).carrier))
    (c : equivariantOperationalChowRing X) (c' : equivariantOperationalChowRing (X.restrictGroup ρ))
    (hc : c.val = (equivariantChowChernClass X B 1).val)
    (hc' : c'.val = (equivariantChowChernClass (X.restrictGroup ρ) B' 1).val)
    (hY : Nonempty (GeometricPoint (X.restrictGroup ρ).toStackOver.X))
    (j : ℤ) (v : EquivariantChowGroup X j) (v' : EquivariantChowGroup X (j-1))
    (a : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest X)
    (e : StackOver.Hom (Q w.source) (a.mixed (qMap (X.restrictGroup ρ))))
    (hi : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) a w e)
    (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (he : ∀ U : Scheme.{0}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (ha : (X.restrictGroup ρ).toStackOver.chowDimension - (j - 1) < (a.codim : ℤ))
    (hout : equivariantOpCap X c (inc[X, j] v) = inc[X, j-1] v') :
    equivariantOpCap (X.restrictGroup ρ) c' (inc[(X.restrictGroup ρ), j] (equivariantChowHomologicalRestriction ρ X j v)) =
      inc[(X.restrictGroup ρ), j-1] (equivariantChowHomologicalRestriction ρ X (j-1) v') := by
  refine (equivariantOpCap_apply_operatorAt (X.restrictGroup ρ) c'
    (inc[X.restrictGroup ρ, j] (equivariantChowHomologicalRestriction ρ X j v))).trans ?_
  let g := EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)
  let f := 𝟙 X.action.action
  let y := c.val
  let t := c'.val g
  let vj := DirectSum.of (fun i : ℤ => EquivariantChowGroup X i) j v
  let a' : EdidinGrahamStablePair (K := ℂ) 1 (j - 1) (X.restrictGroup ρ).toStackOver.chowDimension :=
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
  have hi' : IsEquivariantChowInducedTest ρ g a' w e := hi
  obtain ⟨hf, hdim, hF⟩ := bigJFixed_induced_flat ρ X j a w e hi hY hW he v
  obtain ⟨_, _, hF'⟩ := bigJFixed_induced_flat ρ X (j-1) a' w e hi' hY hW he v'
  let π := w.hom
  let m := a.pair.dimension
  let F := equivariantChowInducedTestComparison (X.restrictGroup ρ) w.source j a hY hW e he
  let F' := equivariantChowInducedTestComparison (X.restrictGroup ρ) w.source (j - 1) a' hY hW e he
  let P := equivariantChowTotalFlat w.source X π hf m hdim
  let I := DirectSum.of (fun i : ℤ => EquivariantChowGroup w.source i)
  let D := fun m : ℤ => m + a.pair.dimension - (1 : ℕ) + (1 : ℕ)
  let vρ := equivariantChowHomologicalRestriction ρ X j v
  let vρ' := equivariantChowHomologicalRestriction ρ X (j - 1) v'
  obtain ⟨out, hz, hw⟩ := bigJFixed_induced_chern ρ X d hd B B' hB j a w e hi hY hW he ha c c' hc hc' vρ
  have hz' : out = vρ' := by
    apply F'.injective
    apply DirectSum.of_injective (β := fun i : ℤ => EquivariantChowGroup w.source i) (D (j - 1))
    have hcomm := bigJFixed_opCap_flat X w c hf m hdim vj
    exact hw.symm.trans ((congrArg (y w) hF).trans (hcomm.trans
      ((congrArg P hout).trans hF'.symm)))
  subst out
  exact hz

/-- Homological restriction commutes with the first Chern operation of a bundle
pulled back along the change of group map. -/
theorem bigJFixed_chern_base_change (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1)
    (d : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action)
    (hd : IsTorsorQuotientCoconeEvaluationId T X.stack (stackActionQuotientSliceStack T X.stack X.action)
      X.action d (𝟙 _))
    (B : StackFiniteLocallyFreeModule (Q X).X)
    (B' : StackFiniteLocallyFreeModule (Q (X.restrictGroup ρ)).X)
    (hB : Nonempty (B'.carrier ≅ (stackFiniteLocallyFree_pullback
      (stackActionQuotientChangeGroupMap T ρ X.stack X.action d).left B).carrier))
    (c : equivariantOperationalChowRing X) (c' : equivariantOperationalChowRing (X.restrictGroup ρ))
    (hc : c.val = (equivariantChowChernClass X B 1).val)
    (hc' : c'.val = (equivariantChowChernClass (X.restrictGroup ρ) B' 1).val)
    (E : equivariantChowTotalModule X ≃+ equivariantChowTotalModule (X.restrictGroup ρ))
    (hE : ∀ (j l : ℤ) (z : EquivariantChowGroup X j) (w : EquivariantChowGroup (X.restrictGroup ρ) l),
      l = j → HEq (equivariantChowHomologicalRestriction ρ X j z) w →
      E (inc[X, j] z) = inc[X.restrictGroup ρ, l] w) (x : equivariantChowTotalModule X) :
    E (equivariantOpCap X c x) = equivariantOpCap (X.restrictGroup ρ) c' (E x) := by
  by_cases hY : Nonempty (GeometricPoint (X.restrictGroup ρ).toStackOver.X)
  swap
  · exact (equivariantChowTotalModule_subsingleton (X.restrictGroup ρ) hY).elim _ _
  have hp : c.val ∈ EquivariantOperationalChowClass X 1 := by
    rw [hc]
    exact (equivariantChowChernClass X B 1).property
  have gen (j : ℤ) (v : EquivariantChowGroup X j) (v' : EquivariantChowGroup X (j-1))
      (hout : equivariantOpCap X c (inc[X, j] v) = inc[X, j-1] v') :
      equivariantOpCap (X.restrictGroup ρ) c'
        (inc[X.restrictGroup ρ, j] (equivariantChowHomologicalRestriction ρ X j v)) =
        inc[X.restrictGroup ρ, j-1] (equivariantChowHomologicalRestriction ρ X (j-1) v') := by
    obtain ⟨a, ha₀⟩ := exists_stablePair_codim_gt (k := ℂ) (r := 1) j
      (X.restrictGroup ρ).toStackOver.chowDimension
      (max 0 ((X.restrictGroup ρ).toStackOver.chowDimension - (j - 1)))
    have ha := lt_of_le_of_lt (le_max_right _ _) ha₀
    have pos := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) ha₀)
    obtain ⟨w, hW, e, he, hi⟩ := exists_inducedTest_of_pos_codim ρ X
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) j a hY pos
    exact bigJFixed_chern_generator ρ X d hd B B' hB c c' hc hc' hY j v v' a w e hi hW he ha hout
  exact bigJFixed_opCap_total X (X.restrictGroup ρ) c c' hp (equivariantChowHomologicalRestriction ρ X) E
    (fun j v => hE j j v (equivariantChowHomologicalRestriction ρ X j v) rfl HEq.rfl) gen x

end HodgeAtoms
