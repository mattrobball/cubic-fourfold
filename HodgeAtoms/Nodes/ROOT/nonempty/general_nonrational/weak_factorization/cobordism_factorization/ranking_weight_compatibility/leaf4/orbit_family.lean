module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.occurring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_hom.away_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.chart_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.chart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.family_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.map_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.sections_decomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.weight_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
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
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- FILE 3: the orbit of a nonfixed closed point in the projective bundle extends
over both affine-line charts, with the zero fibre in the least (resp. greatest)
weight summand projectivization. -/
theorem exists_orbit_family_extensions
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
    (x : closedPoints V) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization C.actionX₂_trivial
    let Eb : ℤ → X₂.Modules := fun b => (D.summand b).toSheafOfModules
    letI : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
      (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
        C.actionX₂_trivial D).choose
    letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
      have : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
    let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
      Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
        ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b)
    let j : Over.mk v ⟶ Over.mk C.compactification.p :=
      Over.homMk C.compactification.j C.compactification.obj.ι_π
    let chart := (OrbitLimits.construction v normal).val.1
    let zeroSection := (OrbitLimits.construction v normal).val.2.1
    letI := ClosedPointAction.action v
    ∃ b₀ bInf : ℤ,
      IsLeast (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((j ≫ C.projectiveEmbedding).left x.val)) b₀ ∧
      IsGreatest (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((j ≫ C.projectiveEmbedding).left x.val)) bInf ∧
      ∀ endAtInfinity : Bool, ∃ f : 𝐀 ⟶ Over.mk C.compactification.p,
        chart endAtInfinity ≫ f = ClosedPointAction.orbit v x ≫ j ∧
        (zeroSection ≫ f ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) ∈
          Set.range (emb (if endAtInfinity then bInf else b₀)) := by
  classical
  intro C D Eb emb j chart zeroSection
  let _ := ClosedPointAction.action v
  let _ := C.actionX₂
  have : SheafOfModules.IsCoherent C.E := C.isCoherentE
  have : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  have : SheafOfModules.IsFiniteType C.E := SheafOfModules.IsCoherent.isFiniteType C.E
  have : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
    (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
      C.actionX₂_trivial D).choose
  have : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
    have : Epi (D.projection b) :=
      SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
    epi_comp _ _
  set pt := (j ≫ C.projectiveEmbedding).left x.val with hptdef
  obtain ⟨b₀, bInf, hl, hg⟩ := exists_isLeast_isGreatest_occurringCharacterWeights x₂ C.E
    C.linearization C.actionX₂_trivial D pt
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
  -- Weight functionals and their support.
  set ιl : (b : ℤ) → Γ(Eb b, U) →ₗ[Γ(X₂, U)] Γ(C.E, U) := fun b =>
    { toFun := fun t => Scheme.Modules.Hom.app (D.summand b).ι U t
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a t => Scheme.Modules.Hom.app_smul _ a t } with hιldef
  set πl : (b : ℤ) → Γ(C.E, U) →ₗ[Γ(X₂, U)] Γ(Eb b, U) := fun b =>
    { toFun := fun m => Scheme.Modules.Hom.app (D.projection b) U m
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a m => Scheme.Modules.Hom.app_smul _ a m } with hπldef
  set ℓb : ℤ → (Γ(C.E, U) →ₗ[K] K) := fun b =>
    ℓ.comp (((ιl b).comp (πl b)).restrictScalars K) with hℓbdef
  have hℓb_apply : ∀ (b : ℤ) (m : Γ(C.E, U)), ℓb b m =
      ℓ (Scheme.Modules.Hom.app (D.summand b).ι U
        (Scheme.Modules.Hom.app (D.projection b) U m)) := fun b m => rfl
  have hπι : ∀ (b : ℤ) (s : Γ((D.summand b).toSheafOfModules, U)),
      Scheme.Modules.Hom.app (D.projection b) U
        (Scheme.Modules.Hom.app (D.summand b).ι U s) = s :=
    fun b s => characterWeight_app_projection_app_summand x₂ C.E C.linearization
      C.actionX₂_trivial D U b s
  have hℓbocc : ∀ b : ℤ, ℓb b ≠ 0 →
      b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D pt := by
    intro b hb
    obtain ⟨m, hm⟩ : ∃ m : Γ(C.E, U), ℓb b m ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hb (LinearMap.ext hcon)
    have h1 : b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((projectiveBundleGluingData C.E).cover.f U q) :=
      (occurringCharacterWeights_chart_iff x₂ C.E C.linearization C.actionX₂_trivial D U q b).mpr
        ⟨Scheme.Modules.Hom.app (D.projection b) U m, (hℓdet _).mp (by
          rw [← hℓb_apply b m]; exact hm)⟩
    rwa [hq] at h1
  have hoccℓb : ∀ b : ℤ,
      b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D pt →
      ℓb b ≠ 0 := by
    intro b hb
    rw [← hq] at hb
    obtain ⟨s, hs⟩ := (occurringCharacterWeights_chart_iff x₂ C.E C.linearization
      C.actionX₂_trivial D U q b).mp hb
    intro h0
    have h1 : ℓb b (Scheme.Modules.Hom.app (D.summand b).ι U s) = 0 := by simp [h0]
    rw [hℓb_apply, hπι] at h1
    exact (hℓdet _).mpr hs h1
  obtain ⟨sfin, hsfin⟩ := occurringCharacterWeights_subset_finset x₂ C.E C.linearization
    C.actionX₂_trivial D pt
  set sφ : Finset ℤ := sfin.filter (fun b => ℓb b ≠ 0) with hsφdef
  have hsφmem : ∀ b : ℤ, b ∈ sφ ↔ ℓb b ≠ 0 := by
    intro b
    constructor
    · intro hb
      exact (Finset.mem_filter.mp hb).2
    · intro hb
      exact Finset.mem_filter.mpr ⟨hsfin b (hℓbocc b hb), hb⟩
  have hsφb0 : b₀ ∈ sφ := (hsφmem b₀).mpr (hoccℓb b₀ hl.1)
  have hsφbInf : bInf ∈ sφ := (hsφmem bInf).mpr (hoccℓb bInf hg.1)
  have hsφleast : ∀ b ∈ sφ, b₀ ≤ b :=
    fun b hb => hl.2 (hℓbocc b ((hsφmem b).mp hb))
  have hsφgreat : ∀ b ∈ sφ, b ≤ bInf :=
    fun b hb => hg.2 (hℓbocc b ((hsφmem b).mp hb))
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
  have hℓT : ∀ (u : Kˣ) (m : Γ(C.E, U)),
      ℓ (T u m) = ∑ b ∈ sφ, ((u : K) ^ b) * ℓb b m := by
    intro u m
    obtain ⟨supp, hsupp0, hsum⟩ := characterWeight_exists_finset_sum_app x₂ C.E
      C.linearization C.actionX₂_trivial D U m
    have h1 : ℓ (T u m) = ∑ b ∈ supp, ((u : K) ^ b) * ℓb b m := by
      conv_lhs => rw [hsum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hTeigen u b _, Units.val_zpow_eq_zpow_val, map_smul, smul_eq_mul, hℓb_apply]
    rw [h1]
    calc (∑ b ∈ supp, ((u : K) ^ b) * ℓb b m)
        = ∑ b ∈ supp ∪ sφ, ((u : K) ^ b) * ℓb b m :=
        Finset.sum_subset Finset.subset_union_left (fun b _ hbnot => by
          have hz : ℓb b m = 0 := by
            rw [hℓb_apply, hsupp0 b hbnot]
            simp
          rw [hz]; simp)
      _ = ∑ b ∈ sφ, ((u : K) ^ b) * ℓb b m :=
        (Finset.sum_subset Finset.subset_union_right (fun b _ hbnot => by
          have hz : ℓb b = 0 := by
            by_contra hne
            exact hbnot ((hsφmem b).mpr hne)
          rw [hz]; simp)).symm
  -- Equivariance of the composite embedding at closed points.
  have htrans : ∀ (u : Kˣ) (z : V),
      (j ≫ C.projectiveEmbedding).left ((ClosedPointAction.translation v u).hom.left z) =
        (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left
          ((j ≫ C.projectiveEmbedding).left z) := by
    intro u z
    let _ := C.actionVbar
    have : IsModHom 𝐆 j := C.equivariant_compactification
    have : IsModHom 𝐆 C.projectiveEmbedding := C.projectiveEmbedding_equivariant
    exact left_translation_apply_of_isModHom v (C.E.projectiveBundleπ ≫ x₂)
      (j ≫ C.projectiveEmbedding) u z
  -- Polynomial families at the two ends.
  have hFgen : ∀ (g : ℤ → Γ(C.E, U) →ₗ[K] K)
      (hgA : ∀ (b : ℤ) (a : Γ(X₂, U)) (m : Γ(C.E, U)), g b (a • m) = ev a * g b m)
      (s : Finset ℤ) (b₀' : ℤ)
      (F : Γ(C.E, U) →ₗ[K] Polynomial K)
      (hFsum : ∀ v : Γ(C.E, U), F v =
        ∑ b ∈ s, Polynomial.C (g b v) * Polynomial.X ^ (b - b₀').toNat),
      ∀ (a : Γ(X₂, U)) (m : Γ(C.E, U)), F (a • m) = Polynomial.C (ev a) * F m := by
    intro g hgA s b₀' F hFsum a m
    rw [hFsum (a • m), hFsum m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hgA b a m, map_mul]
    ring
  have hℓbA : ∀ (b : ℤ) (a : Γ(X₂, U)) (m : Γ(C.E, U)), ℓb b (a • m) = ev a * ℓb b m := by
    intro b a m
    have h1 : ℓb b (a • m) = ℓ (a • ιl b (πl b m)) := by
      show ℓ (ιl b (πl b (a • m))) = _
      rw [map_smul, map_smul]
    rw [h1]
    exact hℓA a _
  obtain ⟨F, hFsum, hFeval0, hFevalu, hF1⟩ :=
    leaf4_orbitPolynomial sφ ℓb b₀ hsφb0 hsφleast
  have hF : ∀ (a : Γ(X₂, U)) (m : Γ(C.E, U)), F (a • m) = Polynomial.C (ev a) * F m :=
    hFgen ℓb hℓbA sφ b₀ F hFsum
  set sφ' : Finset ℤ := sφ.image (fun b => -b) with hsφ'def
  obtain ⟨F', hF'sum, hF'eval0, hF'evalu, hF'1⟩ :=
    leaf4_orbitPolynomial sφ' (fun b => ℓb (-b)) (-bInf)
      (Finset.mem_image.mpr ⟨bInf, hsφbInf, by simp⟩)
      (by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
        have h := hsφgreat c hc
        omega)
  have hF' : ∀ (a : Γ(X₂, U)) (m : Γ(C.E, U)), F' (a • m) = Polynomial.C (ev a) * F' m :=
    hFgen (fun b => ℓb (-b)) (fun b => hℓbA (-b)) sφ' (-bInf) F' hF'sum
  -- Vectors with `F v = 1` at both ends, via the least-weight vector.
  have hexv : ∀ (bEnd : ℤ), ℓb bEnd ≠ 0 → ∀ (s : Finset ℤ),
      (∀ b : ℤ, ℓb b ≠ 0 → b ∈ s) →
      ∃ v0 : Γ(C.E, U), ℓb bEnd v0 = 1 ∧ ∀ b ∈ s, b ≠ bEnd → ℓb b v0 = 0 := by
    intro bEnd hbEnd s hsupp
    obtain ⟨m, hm⟩ : ∃ m : Γ(C.E, U), ℓb bEnd m ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hbEnd (LinearMap.ext hcon)
    set c0 : K := (ℓb bEnd m)⁻¹ with hc0def
    refine ⟨ιl bEnd (algebraMap K Γ(X₂, U) c0 • πl bEnd m), ?_, ?_⟩
    · have h1 : πl bEnd (ιl bEnd (algebraMap K Γ(X₂, U) c0 • πl bEnd m)) =
          algebraMap K Γ(X₂, U) c0 • πl bEnd m := hπι bEnd _
      show ℓ (ιl bEnd (πl bEnd (ιl bEnd (algebraMap K Γ(X₂, U) c0 • πl bEnd m)))) = 1
      rw [h1, map_smul, IsScalarTower.algebraMap_smul, map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hm
    · intro b _ hbne
      have horth : πl b (ιl bEnd (algebraMap K Γ(X₂, U) c0 • πl bEnd m)) = 0 := by
        have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U
          (algebraMap K Γ(X₂, U) c0 • πl bEnd m)) (D.orthogonal bEnd b (Ne.symm hbne))
        refine h.trans ?_
        show Scheme.Modules.Hom.app
          (0 : (D.summand bEnd).toSheafOfModules ⟶ (D.summand b).toSheafOfModules) U
          (algebraMap K Γ(X₂, U) c0 • πl bEnd m) = 0
        rfl
      show ℓ (ιl b (πl b (ιl bEnd (algebraMap K Γ(X₂, U) c0 • πl bEnd m)))) = 0
      rw [horth, map_zero, map_zero]
  have hℓb0ne : ℓb b₀ ≠ 0 := hoccℓb b₀ hl.1
  have hℓbInfne : ℓb bInf ≠ 0 := hoccℓb bInf hg.1
  obtain ⟨v0F, hv0F1, hv0F0⟩ := hexv b₀ hℓb0ne sφ (fun b hb => (hsφmem b).mpr hb)
  obtain ⟨vFst, hvFst⟩ := hF1 ⟨v0F, hv0F1, hv0F0⟩
  obtain ⟨v0T, hv0T1, hv0T0⟩ := hexv bInf hℓbInfne sφ (fun b hb => (hsφmem b).mpr hb)
  have hv0T0' : ∀ b ∈ sφ', b ≠ -bInf → ℓb (-b) v0T = 0 := by
    intro b hb hbne
    obtain ⟨c, hc, hbc⟩ := Finset.mem_image.mp hb
    have hcb : -b = c := by rw [← hbc, neg_neg]
    rw [hcb]
    exact hv0T0 c hc (fun h => hbne (by rw [← hbc, h]))
  obtain ⟨vTst, hvTst⟩ := hF'1 ⟨v0T, by rw [neg_neg]; exact hv0T1, hv0T0'⟩
  -- The generic end: a polynomial family whose unit fibres agree with the orbit
  -- functional up to a nonzero scalar extends the orbit over the chart.
  have hend : ∀ (endEnd : Bool) (σ : Kˣ → K) (F : Γ(C.E, U) →ₗ[K] Polynomial K)
      (hF : ∀ (a : Γ(X₂, U)) (m : Γ(C.E, U)), F (a • m) = Polynomial.C (ev a) * F m)
      (w : Γ(C.E, U)) (hv : F w = 1) (bEnd : ℤ)
      (hF0 : ∀ m : Γ(C.E, U), Polynomial.eval 0 (F m) = ℓb bEnd m)
      (cu : Kˣ → K) (hcu : ∀ u : Kˣ, cu u ≠ 0)
      (hFev : ∀ (u : Kˣ) (m : Γ(C.E, U)),
        Polynomial.eval (σ u) (F m) = cu u * ℓ (T u m))
      (hchartpt : ∀ u : Kˣ,
        (ClosedPointAction.pointsEquiv.symm u ≫ chart endEnd).left (IsLocalRing.closedPoint K) =
          (Spec.map (CommRingCat.ofHom (Polynomial.aeval (σ u)).toRingHom))
            (IsLocalRing.closedPoint K)),
      ∃ f : 𝐀 ⟶ Over.mk C.compactification.p,
        chart endEnd ≫ f = ClosedPointAction.orbit v x ≫ j ∧
        (zeroSection ≫ f ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) ∈
          Set.range (emb bEnd) := by
    intro endEnd σ F hF w hv bEnd hF0 cu hcu hFev hchartpt
    obtain ⟨qF, hqFπ, hfib⟩ := exists_chart_family ev F.toAddMonoidHom hF w hv
    set gbarScheme : Spec (CommRingCat.of (Polynomial K)) ⟶ C.E.projectiveBundle :=
      qF ≫ (projectiveBundleGluingData C.E).cover.f U with hgbardef
    have hgover : gbarScheme ≫ (C.E.projectiveBundleπ ≫ x₂) = 𝐀.hom :=
      chartFamily_comp_structureMap (K := K) U (fun k => rfl) ev hevev qF hqFπ
    set gbarOver : 𝐀 ⟶ Over.mk (C.E.projectiveBundleπ ≫ x₂) :=
      Over.homMk gbarScheme hgover with hgbarOverdef
    have hchartEq : chart endEnd ≫ gbarOver =
        ClosedPointAction.orbit v x ≫ j ≫ C.projectiveEmbedding := by
      apply Over.OverMorphism.ext
      have : AlgebraicGeometry.IsSeparated (C.E.projectiveBundleπ ≫ x₂) := by
        have : IsProper C.E.projectiveBundleπ := Scheme.Modules.isProper_projectiveBundleπ C.E
        infer_instance
      have : AlgebraicGeometry.IsReduced 𝐆.left :=
        (congrArg AlgebraicGeometry.IsReduced
          (TauCeti.DiagonalizableGroup.groupScheme_X_left K
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).mpr
          (inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of
            (MonoidAlgebra K (TauCeti.SplitTorus.characterGroup (Fin 1)))))))
      have : LocallyOfFiniteType 𝐆.hom :=
        TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
      have : LocallyOfFiniteType ((chart endEnd ≫ gbarOver).left ≫
          (C.E.projectiveBundleπ ≫ x₂)) := by
        have hw : (chart endEnd ≫ gbarOver).left ≫ (C.E.projectiveBundleπ ≫ x₂) = (𝐆).hom :=
          Over.w (chart endEnd ≫ gbarOver)
        rw [hw]
        infer_instance
      refine AlgebraicGeometry.ext_of_apply_eq (C.E.projectiveBundleπ ≫ x₂) Set.univ
        isOpen_univ.isLocallyClosed dense_univ ?_ ((Over.w _).trans (Over.w _).symm)
      intro y _ hyclosed
      set p : 𝟙_ (Over 𝐒) ⟶ 𝐆 :=
        (ClosedPointAction.closedPointEquiv 𝐆.hom).symm ⟨y, hyclosed⟩ with hpdef
      obtain ⟨u, hpu⟩ : ∃ u : Kˣ, ClosedPointAction.pointsEquiv.symm u = p :=
        ⟨ClosedPointAction.pointsEquiv p, ClosedPointAction.pointsEquiv.symm_apply_apply p⟩
      have hpy : p.left (IsLocalRing.closedPoint K) = y := by
        have h1 := ClosedPointAction.closedPointEquiv_val 𝐆.hom p
        rw [hpdef, Equiv.apply_symm_apply] at h1
        exact h1.symm
      obtain ⟨hsu, hmapu⟩ := hTmap u q
      have hLHS : ((chart endEnd ≫ gbarOver).left) y =
          (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left
            ((projectiveBundleGluingData C.E).cover.f U q) := by
        have h1 : (chart endEnd).left y =
            (Spec.map (CommRingCat.ofHom (Polynomial.aeval (σ u)).toRingHom))
              (IsLocalRing.closedPoint K) := by
          rw [← hpy, ← hpu]
          exact hchartpt u
        have h2 : (Spec.map (CommRingCat.ofHom (Polynomial.aeval (σ u)).toRingHom) ≫ qF)
              (IsLocalRing.closedPoint K) =
            (affineProjectiveBundle.map (RingHom.id Γ(X₂, U)) (T u) hsu) q :=
          hfib _ (T u) hsu ℓ (cu u) (hcu u) (σ u) (fun m => hFev u m) q Ψ hΨa hΨι hqideal
        exact (congrArg (fun z => gbarScheme z) h1).trans
          ((congrArg (fun z => (projectiveBundleGluingData C.E).cover.f U z) h2).trans hmapu)
      have hRHS : ((ClosedPointAction.orbit v x ≫ j ≫ C.projectiveEmbedding).left) y =
          (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left
            ((projectiveBundleGluingData C.E).cover.f U q) := by
        have horbit : (ClosedPointAction.orbit v x).left y = (u • x).val := by
          have h3 : (ClosedPointAction.orbit v x).left (p.left (IsLocalRing.closedPoint K)) =
              (u • x).val := by
            have h4 := congrArg Subtype.val (ClosedPointAction.orbit_evaluate v u x)
            rw [ClosedPointAction.closedPointEquiv_val, hpu] at h4
            exact h4
          exact (congrArg (fun z => (ClosedPointAction.orbit v x).left z) hpy).symm.trans h3
        rw [hq]
        exact (congrArg (fun z => (j ≫ C.projectiveEmbedding).left z)
          (horbit.trans (ClosedPointAction.translation_apply v u x))).trans (htrans u x.val)
      exact hLHS.trans hRHS.symm
    have : AlgebraicGeometry.IsReduced 𝐀.left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Polynomial K))))
    have : IsClosedImmersion C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion
    have hdense : DenseRange (chart endEnd).left :=
      orbitLimits_chart_denseRange v normal endEnd
    obtain ⟨f, hfchart, hfemb⟩ := exists_comp_eq_of_denseRange_comp (chart endEnd)
      hdense (g := gbarOver)
      (h := ClosedPointAction.orbit v x ≫ j) (i := C.projectiveEmbedding)
      (hchartEq.trans (Category.assoc _ _ _).symm)
    refine ⟨f, hfchart, ?_⟩
    have hzero : (zeroSection ≫ f ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) =
        (projectiveBundleGluingData C.E).cover.f U
          ((Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom) ≫ qF)
            (IsLocalRing.closedPoint K)) := by
      have hmorph : zeroSection ≫ f ≫ C.projectiveEmbedding = zeroSection ≫ gbarOver := by
        rw [hfemb]
      have hz0 : zeroSection.left (IsLocalRing.closedPoint K) =
          (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom))
            (IsLocalRing.closedPoint K) :=
        orbitLimits_zeroSection_closedPoint v normal
      rw [hmorph]
      change gbarScheme (zeroSection.left (IsLocalRing.closedPoint K)) = _
      rw [hz0]
      rfl
    -- The zero fibre lies in the `bEnd` summand projectivization.
    set ιappb : Γ(Eb bEnd, U) →ₗ[Γ(X₂, U)] Γ(C.E, U) := ιl bEnd with hιappbdef
    set πappb : Γ(C.E, U) →ₗ[Γ(X₂, U)] Γ(Eb bEnd, U) := πl bEnd with hπappbdef
    set ℓAb : Γ(Eb bEnd, U) →+ K := ℓ.toAddMonoidHom.comp ιappb.toAddMonoidHom with hℓAbdef
    have hℓAbA : ∀ (a : Γ(X₂, U)) (s : Γ(Eb bEnd, U)), ℓAb (a • s) = ev a * ℓAb s := by
      intro a s
      show ℓ (ιappb (a • s)) = ev a * ℓ (ιappb s)
      rw [map_smul, hℓA]
    let gW : Γ(Eb bEnd, U) →+ Polynomial K :=
      (AddMonoidHom.mulRight Polynomial.X).comp
        ((Polynomial.C : K →+* Polynomial K).toAddMonoidHom.comp ℓAb)
    have hgW : ∀ (a : Γ(X₂, U)) (w : Γ(Eb bEnd, U)),
        gW (a • w) = (Polynomial.C.comp ev) a * gW w :=
      weightMap_semilinear ev ℓAb hℓAbA
    let Ψb : SymmetricAlgebra Γ(X₂, U) Γ(Eb bEnd, U) →+* Polynomial K :=
      SymmetricAlgebra.liftₛₗ (Polynomial.C.comp ev) gW hgW
    have hΨba : ∀ a, Ψb (algebraMap Γ(X₂, U) (SymmetricAlgebra Γ(X₂, U) Γ(Eb bEnd, U)) a) =
        Polynomial.C (ev a) :=
      SymmetricAlgebra.liftₛₗ_algebraMap (Polynomial.C.comp ev) gW hgW
    have hΨbι : ∀ w, Ψb (SymmetricAlgebra.ι Γ(X₂, U) Γ(Eb bEnd, U) w) =
        Polynomial.C (ℓAb w) * Polynomial.X := fun w => by
      rw [SymmetricAlgebra.liftₛₗ_ι]
      rfl
    have hvb : ℓAb (πappb w) = 1 := by
      have h1 : ℓb bEnd w = 1 := by
        rw [← hF0 w, hv, Polynomial.eval_one]
      exact h1
    obtain ⟨qb, hqbideal⟩ := exists_point_ideal_eq_ker_weight ev ℓAb hℓAbA (πappb w) hvb
      Ψb hΨba hΨbι
    have hπspan : Submodule.span Γ(X₂, U) (Set.range ⇑πappb) = ⊤ := by
      apply le_antisymm le_top
      intro s _
      exact Submodule.subset_span ⟨ιappb s, hπι bEnd s⟩
    have h2 : (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom) ≫ qF)
          (IsLocalRing.closedPoint K) =
        (affineProjectiveBundle.map (RingHom.id Γ(X₂, U)) πappb hπspan) qb :=
      hfib _ πappb hπspan ℓAb 1 one_ne_zero 0 (fun m => by rw [one_mul]; exact hF0 m)
        qb Ψb hΨba hΨbι hqbideal
    refine ⟨(projectiveBundleGluingData (Eb bEnd)).cover.f U qb, ?_⟩
    rw [hzero, h2]
    exact projectiveBundleMap_id_chart_apply C.E (Eb bEnd) (D.projection bEnd) U πappb
      (fun _ => rfl) hπspan qb
  refine ⟨b₀, bInf, hl, hg, fun endEnd => ?_⟩
  cases endEnd with
  | false =>
    refine hend false (fun u => (u : K)) F hF vFst hvFst b₀ hFeval0
      (fun u => ((u : K) ^ (-b₀))) (fun u => zpow_ne_zero _ (Units.ne_zero u)) ?_ ?_
    · intro u m
      rw [hFevalu u m, hℓT u m]
    · intro u
      exact orbitLimits_chart_closedPoint v normal false u
  | true =>
    refine hend true (fun u => (((u⁻¹ : Kˣ)) : K)) F' hF' vTst hvTst bInf ?_
      (fun u => ((u : K) ^ (-bInf))) (fun u => zpow_ne_zero _ (Units.ne_zero u)) ?_ ?_
    · intro m
      rw [hF'eval0 m]
      simp
    · intro u m
      rw [hF'evalu u⁻¹ m, hℓT u m]
      simp only [Units.val_inv_eq_inv_val, neg_neg]
      rw [Finset.sum_image (fun x _ y _ h => by omega : ∀ x ∈ sφ, ∀ y ∈ sφ, -x = -y → x = y)]
      simp only [neg_neg]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      calc ((u : K)⁻¹) ^ bInf * (((u : K)⁻¹) ^ (-c) * ℓb c m)
          = ((u : K)⁻¹) ^ (bInf - c) * ℓb c m := by
            rw [← mul_assoc, ← zpow_add₀ (inv_ne_zero (Units.ne_zero u)), ← sub_eq_add_neg]
        _ = ((u : K) ^ (c - bInf)) * ℓb c m := by
            rw [inv_zpow', neg_sub]
        _ = ((u : K) ^ (-bInf)) * (((u : K) ^ c) * ℓb c m) := by
            rw [← mul_assoc, ← zpow_add₀ (Units.ne_zero u), neg_add_eq_sub]
    · intro u
      exact orbitLimits_chart_closedPoint v normal true u


end

end HodgeAtoms
