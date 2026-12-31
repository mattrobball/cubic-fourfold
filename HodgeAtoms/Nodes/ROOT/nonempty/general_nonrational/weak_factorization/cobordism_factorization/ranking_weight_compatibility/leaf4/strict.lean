module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.occurring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.chart_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.sections_decomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.weight_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Modules.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- FILE 2: the least and greatest occurring weights at a nonfixed point are
strict. -/
theorem occurringWeights_strict_of_nonfixed
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (x : closedPoints V)
    (hx : letI := ClosedPointAction.action v
      x ∉ MulAction.fixedPoints Kˣ (closedPoints V)) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization C.actionX₂_trivial
    let j : Over.mk v ⟶ Over.mk C.compactification.p :=
      Over.homMk C.compactification.j C.compactification.obj.ι_π
    ∃ b₀ bInf : ℤ,
      IsLeast (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((j ≫ C.projectiveEmbedding).left x.val)) b₀ ∧
      IsGreatest (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((j ≫ C.projectiveEmbedding).left x.val)) bInf ∧ b₀ < bInf := by
  classical
  intro C D j
  let _ := ClosedPointAction.action v
  let _ := C.actionX₂
  have : SheafOfModules.IsCoherent C.E := C.isCoherentE
  have : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  have : SheafOfModules.IsFiniteType C.E := SheafOfModules.IsCoherent.isFiniteType C.E
  set pt := (j ≫ C.projectiveEmbedding).left x.val with hptdef
  obtain ⟨b₀, bInf, hl, hg⟩ := exists_isLeast_isGreatest_occurringCharacterWeights x₂ C.E
    C.linearization C.actionX₂_trivial D pt
  refine ⟨b₀, bInf, hl, hg, ?_⟩
  by_contra hnot
  have hEq : b₀ = bInf := le_antisymm (hg.2 hl.1) (not_lt.mp hnot)
  have hsing : ∀ c ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D pt,
      c = b₀ := by
    intro c hc
    have h1 : c ≤ bInf := hg.2 hc
    rw [← hEq] at h1
    exact le_antisymm h1 (hl.2 hc)
  -- Chart setup at `pt`.
  obtain ⟨U, hUmem⟩ := Stacks.Divisors.exists_affineOpens_mem (C.E.projectiveBundleπ pt)
  have hbase : C.E.projectiveBundleπ pt ∈ Set.range (X₂.directedAffineCover.f U) :=
    ⟨⟨C.E.projectiveBundleπ pt, hUmem⟩, rfl⟩
  obtain ⟨q, hq⟩ := projectiveBundle_chartRep U pt hbase
  have hxclosed : IsClosed ({x.val} : Set V) := mem_closedPoints_iff.mp x.property
  set zs : 𝐒 ⟶ V := AlgebraicGeometry.pointOfClosedPoint v x.val hxclosed with hzsdef
  have hzsv : zs (IsLocalRing.closedPoint K) = x.val :=
    AlgebraicGeometry.pointOfClosedPoint_apply v x.val hxclosed _
  have hzscomp : zs ≫ v = 𝟙 𝐒 := AlgebraicGeometry.pointOfClosedPoint_comp v x.val hxclosed
  set zsOver : 𝟙_ (Over 𝐒) ⟶ Over.mk v := Over.homMk zs (by
    show zs ≫ (Over.mk v).hom = (𝟙_ (Over 𝐒)).hom
    exact hzscomp) with hzsOverdef
  set ξ : closedPoints C.compactification.Xbar :=
    ClosedPointAction.closedPointEquiv C.compactification.p (zsOver ≫ j) with hξdef
  have hξval : ξ.val = C.compactification.j x.val := by
    rw [hξdef, ClosedPointAction.closedPointEquiv_val]
    show j.left (zsOver.left (IsLocalRing.closedPoint K)) = C.compactification.j x.val
    have h2 : zsOver.left (IsLocalRing.closedPoint K) = x.val := hzsv
    rw [h2]
    rfl
  have hptclosed : IsClosed ({pt} : Set C.E.projectiveBundle) := by
    have h1 : IsClosed ({ξ.val} : Set C.compactification.Xbar) :=
      mem_closedPoints_iff.mp ξ.property
    have h2 := C.projectiveEmbedding_closedImmersion.isClosedEmbedding.isClosedMap _ h1
    rw [Set.image_singleton] at h2
    have h3 : pt = C.projectiveEmbedding.left ξ.val := by
      rw [hptdef, hξval]
      rfl
    rwa [h3]
  have : IsProper C.E.projectiveBundleπ := Scheme.Modules.isProper_projectiveBundleπ C.E
  have hqpt : IsClosed
      ({(projectiveBundleGluingData C.E).cover.f U q} : Set C.E.projectiveBundle) := by
    rw [hq]
    exact hptclosed
  let _ : X₂.Over 𝐒 := ⟨x₂⟩
  have : LocallyOfFiniteType (X₂ ↘ 𝐒) := ‹LocallyOfFiniteType x₂›
  let _ : Module K Γ(C.E, U) := Scheme.Modules.sectionsBaseModule K C.E U.1
  let _ : Algebra K Γ(X₂, U) :=
    RingHom.toAlgebra ((X₂.baseRingToStructurePresheaf K).app (Opposite.op U.1)).hom
  have : IsScalarTower K Γ(X₂, U) Γ(C.E, U) :=
    IsScalarTower.of_algebraMap_smul fun r x => rfl
  have : Module.Finite Γ(X₂, U) Γ(C.E, U) :=
    (affine_finite_generation (U : X₂.Opens) U.2 C.E (Or.inl C.isCoherentE)).1
  obtain ⟨ev, ℓ, hevev, hℓA, hℓdet, hker⟩ := exists_chart_weightForm (K := K) U (fun k => rfl) q hqpt
  let gW : Γ(C.E, U) →+ Polynomial K :=
    (AddMonoidHom.mulRight Polynomial.X).comp
      ((Polynomial.C : K →+* Polynomial K).toAddMonoidHom.comp ℓ.toAddMonoidHom)
  have hgW : ∀ (a : Γ(X₂, U)) (w : Γ(C.E, U)),
      gW (a • w) = (Polynomial.C.comp ev) a * gW w :=
    weightMap_semilinear ev ℓ.toAddMonoidHom hℓA
  let Ψ : SymmetricAlgebra Γ(X₂, U) Γ(C.E, U) →+* Polynomial K :=
    SymmetricAlgebra.liftₛₗ (Polynomial.C.comp ev) gW hgW
  have hΨa : ∀ a, Ψ (algebraMap Γ(X₂, U) (SymmetricAlgebra Γ(X₂, U) Γ(C.E, U)) a) =
      Polynomial.C (ev a) := SymmetricAlgebra.liftₛₗ_algebraMap (Polynomial.C.comp ev) gW hgW
  have hΨι : ∀ w, Ψ (SymmetricAlgebra.ι Γ(X₂, U) Γ(C.E, U) w) =
      Polynomial.C (ℓ w) * Polynomial.X := fun w => by
    rw [SymmetricAlgebra.liftₛₗ_ι]
    rfl
  have hqideal : q.asHomogeneousIdeal.toIdeal = RingHom.ker Ψ := hker Ψ hΨa hΨι
  -- The diagonal torus action on chart sections.
  let _ := C.actionBundle
  have hpbC : (Over.forget 𝐒).map (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂))) ≫
        C.E.projectiveBundleπ =
      (Over.forget 𝐒).map (𝐆 ◁ (Over.homMk C.E.projectiveBundleπ rfl :
        Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)) ≫
        (Over.forget 𝐒).map (snd 𝐆 (Over.mk x₂)) := by
    change (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂)) ≫
        (Over.homMk C.E.projectiveBundleπ rfl :
          Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)).left =
      (((𝐆) ◁ (Over.homMk C.E.projectiveBundleπ rfl :
        Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)) ≫ snd 𝐆 (Over.mk x₂)).left
    rw [whiskerLeft_snd]
  obtain ⟨T, hTeigen, hTmap⟩ := exists_chartEigenAction_mapHom_eq_general x₂ C.E C.linearization
    C.actionX₂_trivial D U
    (by
      show ((X₂.baseRingToStructurePresheaf K).app (op (U : X₂.Opens))).hom =
        ((X₂.baseRingToStructurePresheaf K).app (op (U : X₂.Opens))).hom
      rfl)
    C.actionBundle hpbC C.actionBundle_linearization
  have hℓb0 : ∀ (b : ℤ), b ≠ b₀ → ∀ s : Γ((D.summand b).toSheafOfModules, U),
      ℓ (Scheme.Modules.Hom.app (D.summand b).ι U s) = 0 := by
    intro b hb s
    by_contra hne
    have h1 : b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((projectiveBundleGluingData C.E).cover.f U q) :=
      (occurringCharacterWeights_chart_iff x₂ C.E C.linearization C.actionX₂_trivial D U q b).mpr
        ⟨s, (hℓdet _).mp hne⟩
    rw [hq] at h1
    exact hb (hsing b h1)
  have hℓT : ∀ (u : Kˣ) (m : Γ(C.E, U)), ℓ (T u m) = ((u : K) ^ b₀) * ℓ m := by
    intro u m
    obtain ⟨supp, -, hsum⟩ := characterWeight_exists_finset_sum_app x₂ C.E
      C.linearization C.actionX₂_trivial D U m
    have hterm : ∀ b : ℤ, ℓ (T u (Scheme.Modules.Hom.app (D.summand b).ι U
          (Scheme.Modules.Hom.app (D.projection b) U m))) =
        ((u : K) ^ b₀) * ℓ (Scheme.Modules.Hom.app (D.summand b).ι U
          (Scheme.Modules.Hom.app (D.projection b) U m)) := by
      intro b
      rw [hTeigen u b _, Units.val_zpow_eq_zpow_val, map_smul, smul_eq_mul]
      by_cases hb : b = b₀
      · rw [hb]
      · rw [hℓb0 b hb, mul_zero, mul_zero]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [map_sum, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hterm b
  -- The chart map of `T u` fixes `q`, so translation by `u` fixes `pt`.
  have hptfix : ∀ u : Kˣ,
      (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left pt = pt := by
    intro u
    obtain ⟨hs, hmap⟩ := hTmap u q
    have hfix : affineProjectiveBundle.map (RingHom.id Γ(X₂, U)) (T u) hs q = q :=
      affineProjectiveBundle_map_eq_self_of_weight (T u) hs ev ℓ ((u : K) ^ b₀)
        (zpow_ne_zero _ (Units.ne_zero u)) (hℓT u) q Ψ hΨa hΨι hqideal
    rw [hq] at hmap
    exact hmap.symm.trans
      ((congrArg (fun z => (projectiveBundleGluingData C.E).cover.f U z) hfix).trans hq)
  apply hx
  intro u
  have htrans : (j ≫ C.projectiveEmbedding).left
        ((ClosedPointAction.translation v u).hom.left x.val) = pt := by
    let _ := C.actionVbar
    let _ := C.actionBundle
    have : IsModHom 𝐆 j := C.equivariant_compactification
    have : IsModHom 𝐆 C.projectiveEmbedding := C.projectiveEmbedding_equivariant
    exact (left_translation_apply_of_isModHom v (C.E.projectiveBundleπ ≫ x₂)
      (j ≫ C.projectiveEmbedding) u x.val).trans (hptfix u)
  have hinj : Function.Injective ((j ≫ C.projectiveEmbedding).left) := by
    have h1 : Function.Injective C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion.isClosedEmbedding.injective
    have h2 : Function.Injective C.compactification.j :=
      C.compactification.j.isOpenEmbedding.injective
    exact h1.comp h2
  apply Subtype.ext
  rw [ClosedPointAction.translation_apply]
  exact hinj htrans

end

end HodgeAtoms
