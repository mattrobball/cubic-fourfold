module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weights_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.closed_point_open_constancy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_closed_point_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))


/-- Let `x` be a nonfixed closed point of the open cobordism, with least and greatest occurring
weights `b₀` and `bInf`. If `x` has no limit in the cobordism at zero then `b₀` is at most the
weight of every fixed component of the cobordism; if it has no limit at infinity then `bInf` is at
least that weight. -/
@[blueprint "boundary_limit_weight_bound"]
theorem boundaryLimit_weight_bound
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    letI := ClosedPointAction.action v
    ∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      ∀ b₀ bInf : ℤ,
        IsLeast (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.compactification.j x.val))) b₀ →
        IsGreatest (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.compactification.j x.val))) bInf →
        ∀ z : Z.left,
          ((¬∃ y, L false x y) → b₀ ≤ w z) ∧ ((¬∃ y, L true x y) → w z ≤ bInf) := by
  intro C W rep Z w L x hx b₀ bInf hb₀least hbInfgr z
  letI := C.actionX₂
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := ClosedPointAction.action v
  let chart := (OrbitLimits.construction v normal).val.1
  let zeroSection := (OrbitLimits.construction v normal).val.2.1
  let jover : Over.mk v ⟶ Over.mk C.compactification.p :=
    Over.homMk C.compactification.j C.compactification.obj.ι_π
  let occ : C.compactification.Xbar → Set ℤ := fun ξ =>
    occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
      (C.projectiveEmbedding.left ξ)
  let Eb : ℤ → X₂.Modules := fun b => (W.summand b).toSheafOfModules
  have hqcEb : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
    (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
      C.actionX₂_trivial W).choose
  letI : ∀ b : ℤ, (Eb b).IsQuasicoherent := hqcEb
  letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ W.projection b) :=
    fun b =>
      have : Epi (W.projection b) :=
        SplitEpi.epi ⟨(W.summand b).ι, W.inclusion_projection b⟩
      epi_comp _ _
  let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
    Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
      ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ W.projection b)
  have hoccEmb : ∀ (b : ℤ) (pt : C.E.projectiveBundle), pt ∈ Set.range (emb b) →
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W pt = {b} := by
    intro b pt hpt
    exact occurringCharacterWeights_of_summand_point x₂ C.E C.linearization
      C.actionX₂_trivial W b hqcEb pt hpt
  have huniq : ∀ (x' : closedPoints V) (e' : Bool)
      (f g : Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒 ⟶
        Over.mk C.compactification.p),
      chart e' ≫ f = ClosedPointAction.orbit v x' ≫ jover →
      chart e' ≫ g = ClosedPointAction.orbit v x' ≫ jover → f = g := by
    intro x' e' f g hf hg
    apply Over.OverMorphism.ext
    haveI : AlgebraicGeometry.IsReduced (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Polynomial K))))
    have ha1ft : LocallyOfFiniteType
        (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    haveI : LocallyOfFiniteType (f.left ≫ C.compactification.p) := by
      have hw : f.left ≫ C.compactification.p =
          (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).hom := Over.w f
      rw [hw]
      exact ha1ft
    haveI : Smooth C.compactification.p := C.smoothVbar
    refine ext_of_apply_eq C.compactification.p (Set.range (chart e').left)
      ((OrbitLimits.construction v normal).property.2.1 e').isOpen_range.isLocallyClosed
      ((OrbitLimits.construction v normal).property.2.2.1 e') ?_ ?_
    · rintro _ ⟨t, rfl⟩ _
      have h1 := congrArg (fun h : 𝐆 ⟶ Over.mk C.compactification.p => h.left t) hf
      have h2 := congrArg (fun h : 𝐆 ⟶ Over.mk C.compactification.p => h.left t) hg
      simpa only [Over.comp_left, Scheme.Hom.comp_apply] using h1.trans h2.symm
    · exact (Over.w f).trans (Over.w g).symm
  have hrepF : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 false
      B.sourceOpen := B.sourceOpen_represents_no_limit
  change (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false =
    {x : closedPoints V | x.val ∈ B.sourceOpen} at hrepF
  have hrepT : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 true
      B.targetOpen := B.targetOpen_represents_no_limit
  change (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true =
    {x : closedPoints V | x.val ∈ B.targetOpen} at hrepT
  have hmemF : ∀ x' : closedPoints V, x'.val ∈ B.sourceOpen ↔ ¬∃ y, L false x' y := by
    intro x'
    constructor
    · intro hxmem hlim
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false := by
        rw [hrepF]
        exact hxmem
      change ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 false x') at hlocus
      obtain ⟨y, hy⟩ := hlim
      change ∃ f : (OrbitLimits.construction v normal).val.2.2.2.1 false x',
        (OrbitLimits.construction v normal).val.2.2.2.2.1 false x' f = y at hy
      obtain ⟨f, -⟩ := hy
      exact hlocus ⟨f⟩
    · intro hno
      have hnoext : ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 false x') := by
        rintro ⟨f⟩
        exact hno ⟨(OrbitLimits.construction v normal).val.2.2.2.2.1 false x' f, ⟨f, rfl⟩⟩
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false :=
        hnoext
      rw [hrepF] at hlocus
      exact hlocus
  have hmemT : ∀ x' : closedPoints V, x'.val ∈ B.targetOpen ↔ ¬∃ y, L true x' y := by
    intro x'
    constructor
    · intro hxmem hlim
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true := by
        rw [hrepT]
        exact hxmem
      change ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 true x') at hlocus
      obtain ⟨y, hy⟩ := hlim
      change ∃ f : (OrbitLimits.construction v normal).val.2.2.2.1 true x',
        (OrbitLimits.construction v normal).val.2.2.2.2.1 true x' f = y at hy
      obtain ⟨f, -⟩ := hy
      exact hlocus ⟨f⟩
    · intro hno
      have hnoext : ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 true x') := by
        rintro ⟨f⟩
        exact hno ⟨(OrbitLimits.construction v normal).val.2.2.2.2.1 true x' f, ⟨f, rfl⟩⟩
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true :=
        hnoext
      rw [hrepT] at hlocus
      exact hlocus
  let iZ := rep.choose_spec.choose
  have hwocc : w z ∈ occ (C.compactification.j (iZ.left z)) := by
    have hspec := (fixedComponentCharacterWeight_spec v normal x₁ x₂ φ hφ B data
      z (w z)).mpr rfl
    have hzmem : z ∈ connectedComponent z := mem_connectedComponent
    have hpt : (iZ.left ≫ C.compactification.j ≫
        C.projectiveEmbedding.left) z ∈ Set.range (emb (w z)) :=
      hspec (Set.mem_image_of_mem _ hzmem)
    have hocc : occ (C.compactification.j (iZ.left z)) = {w z} :=
      hoccEmb (w z) _ hpt
    rw [hocc]
    exact Set.mem_singleton _
  have hβgen : ∀ {Y : Scheme} {y : Y ⟶ 𝐒} [AlgebraicGeometry.IsIntegral Y] [LocallyOfFiniteType y]
      [QuasiCompact y]
      (e : Over.mk y ⟶ Over.mk C.compactification.p) (heclosed : IsClosedImmersion e.left)
      (heboundary : Disjoint (Set.range e.left) (Set.range C.compactification.j)),
      ∃ β : ℤ, ∀ ξ : Y, β ∈ occ (e.left ξ) := by
    intro Y y _ _ _ e heclosed heboundary
    haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
    haveI : JacobsonSpace Y := AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace y
    haveI : PreconnectedSpace Y := inferInstance
    haveI : Nonempty Y := inferInstance
    haveI : IsClosedImmersion e.left := heclosed
    obtain ⟨β, hβ⟩ := closedPointOpen_constancy
      (g := fun ξ : Y => C.projectiveEmbedding.left (e.left ξ))
      (U := fun b : ℤ => {pt : C.E.projectiveBundle |
        b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W pt})
      (Continuous.comp (Scheme.Hom.continuous _) (Scheme.Hom.continuous _))
      (fun b => occurringWeightSet_isOpen x₂ C.E C.linearization C.actionX₂_trivial W b)
      (by
        intro ξ hξ
        have hξbarclosed : IsClosed ({e.left ξ} : Set C.compactification.Xbar) := by
          have himg : e.left '' ({ξ} : Set Y) = {e.left ξ} := Set.image_singleton
          rw [← himg]
          exact (Scheme.Hom.isClosedEmbedding e.left).isClosedMap _ hξ
        let ξbarCP : closedPoints C.compactification.Xbar :=
          ⟨e.left ξ, mem_closedPoints_iff.mpr hξbarclosed⟩
        have hnotj : ξbarCP.val ∉ Set.range C.compactification.j := by
          intro hmem
          exact Set.disjoint_left.mp heboundary ⟨ξ, rfl⟩ hmem
        have hfixed := boundaryClosedPoint_fixed v normal x₁ x₂ φ hφ B data ξbarCP hnotj
        obtain ⟨b, hb⟩ := fixedPoint_occurringWeights_singleton v normal x₁ x₂ φ hφ B data
          ξbarCP hfixed
        have hb' : occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left (e.left ξ)) = {b} := hb
        refine ⟨b, ?_, ?_⟩
        · show b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
            (C.projectiveEmbedding.left (e.left ξ))
          rw [hb']
          exact Set.mem_singleton _
        · intro c hc
          have hc' : c ∈ occurringCharacterWeights x₂ C.E C.linearization
              C.actionX₂_trivial W (C.projectiveEmbedding.left (e.left ξ)) := hc
          rw [hb'] at hc'
          exact Set.mem_singleton_iff.mp hc')
    exact ⟨β, fun ξ => hβ ξ⟩
  obtain ⟨β₁, hβ₁⟩ := hβgen C.endpoint₁ C.endpoint₁_closedImmersion C.endpoint₁_boundary
  obtain ⟨β₂, hβ₂⟩ := hβgen C.endpoint₂ C.endpoint₂_closedImmersion C.endpoint₂_boundary
  have leaf4ext : ∀ x' : closedPoints V, x' ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      ∃ b0' bInf' : ℤ, IsLeast (occ (C.compactification.j x'.val)) b0' ∧
        IsGreatest (occ (C.compactification.j x'.val)) bInf' ∧
        ∀ e' : Bool, ∃ f : Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒 ⟶
            Over.mk C.compactification.p,
          chart e' ≫ f = ClosedPointAction.orbit v x' ≫ jover ∧
          (zeroSection ≫ f ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) ∈
            Set.range (emb (if e' then bInf' else b0')) := by
    intro x' hx'
    obtain ⟨b0', bInf', hleast, hgreat, -, hext⟩ :=
      (orbitLimits_characterWeight v normal x₁ x₂ φ hφ B data).2 x' hx'
    refine ⟨b0', bInf', ?_, ?_, hext⟩
    · constructor
      · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) b0').mpr hleast.1
      · intro b hb
        exact hleast.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) b).mp hb)
    · constructor
      · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) bInf').mpr hgreat.1
      · intro b hb
        exact hgreat.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) b).mp hb)
  have hleastβ1 : ∀ (x' : closedPoints V), x' ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      x'.val ∈ B.sourceOpen → ∀ b : ℤ,
      IsLeast (occ (C.compactification.j x'.val)) b → b = β₁ := by
    intro x' hx' hxmem b hb
    obtain ⟨b0', _, hb0'least, _, hext⟩ := leaf4ext x' hx'
    obtain ⟨f', hf'chart, hf'mem⟩ := hext false
    obtain ⟨fC, hfCchart, hfCzero⟩ := C.sourceOpen_limit_endpoint₁ x' hxmem
    have hfeq : f' = fC := huniq x' false f' fC hf'chart hfCchart
    rw [hfeq] at hf'mem
    have hpt_eq : (zeroSection ≫ fC ≫ C.projectiveEmbedding).left
        (IsLocalRing.closedPoint K) =
        C.projectiveEmbedding.left (C.endpoint₁.left
          (B.kappa1.hom (B.piMinus.left ⟨x'.val, hxmem⟩))) :=
      congrArg C.projectiveEmbedding.left hfCzero
    rw [hpt_eq] at hf'mem
    have hptmem : C.projectiveEmbedding.left (C.endpoint₁.left
        (B.kappa1.hom (B.piMinus.left ⟨x'.val, hxmem⟩))) ∈ Set.range (emb b0') := hf'mem
    have hoccpt : occ (C.endpoint₁.left
        (B.kappa1.hom (B.piMinus.left ⟨x'.val, hxmem⟩))) = {b0'} :=
      hoccEmb b0' _ hptmem
    have hβmem : β₁ ∈ occ (C.endpoint₁.left
        (B.kappa1.hom (B.piMinus.left ⟨x'.val, hxmem⟩))) := hβ₁ _
    rw [hoccpt] at hβmem
    have hβb0 : β₁ = b0' := Set.mem_singleton_iff.mp hβmem
    have hbb0 : b = b0' := le_antisymm (hb.2 hb0'least.1) (hb0'least.2 hb.1)
    rw [hbb0, ← hβb0]
  have hgreatestβ2 : ∀ (x' : closedPoints V),
      x' ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      x'.val ∈ B.targetOpen → ∀ b : ℤ,
      IsGreatest (occ (C.compactification.j x'.val)) b → b = β₂ := by
    intro x' hx' hxmem b hb
    obtain ⟨_, bInf', _, hbInf'gr, hext⟩ := leaf4ext x' hx'
    obtain ⟨f', hf'chart, hf'mem⟩ := hext true
    obtain ⟨fC, hfCchart, hfCzero⟩ := C.targetOpen_limit_endpoint₂ x' hxmem
    have hfeq : f' = fC := huniq x' true f' fC hf'chart hfCchart
    rw [hfeq] at hf'mem
    have hpt_eq : (zeroSection ≫ fC ≫ C.projectiveEmbedding).left
        (IsLocalRing.closedPoint K) =
        C.projectiveEmbedding.left (C.endpoint₂.left
          (B.kappa2.hom (B.piPlus.left ⟨x'.val, hxmem⟩))) :=
      congrArg C.projectiveEmbedding.left hfCzero
    rw [hpt_eq] at hf'mem
    have hptmem : C.projectiveEmbedding.left (C.endpoint₂.left
        (B.kappa2.hom (B.piPlus.left ⟨x'.val, hxmem⟩))) ∈
        Set.range (emb bInf') := hf'mem
    have hoccpt : occ (C.endpoint₂.left
        (B.kappa2.hom (B.piPlus.left ⟨x'.val, hxmem⟩))) = {bInf'} :=
      hoccEmb bInf' _ hptmem
    have hβmem : β₂ ∈ occ (C.endpoint₂.left
        (B.kappa2.hom (B.piPlus.left ⟨x'.val, hxmem⟩))) := hβ₂ _
    rw [hoccpt] at hβmem
    have hβbInf : β₂ = bInf' := Set.mem_singleton_iff.mp hβmem
    have hbbInf : b = bInf' := le_antisymm (hbInf'gr.2 hb.1) (hb.2 hbInf'gr.1)
    rw [hbbInf, ← hβbInf]
  have choosePt : ∀ U : V.Opens, (U : Set V).Nonempty →
      ∃ x' : closedPoints V, x'.val ∈ U ∧
        w z ∈ occ (C.compactification.j x'.val) := by
    intro U hUne
    haveI : AlgebraicGeometry.IsIntegral C.compactification.Xbar := C.isIntegralVbar
    haveI : AlgebraicGeometry.IsIntegral (Over.mk C.compactification.p).left := C.isIntegralVbar
    have hUopenX : IsOpen (C.compactification.j '' (U : Set V)) :=
      Scheme.Hom.isOpenMap _ _ U.isOpen
    have hWopen : IsOpen (C.projectiveEmbedding.left ⁻¹'
        {pt : C.E.projectiveBundle | w z ∈ occurringCharacterWeights x₂ C.E
          C.linearization C.actionX₂_trivial W pt}) :=
      (occurringWeightSet_isOpen x₂ C.E C.linearization C.actionX₂_trivial W
        (w z)).preimage (Scheme.Hom.continuous _)
    have hWne : (C.projectiveEmbedding.left ⁻¹'
        {pt : C.E.projectiveBundle | w z ∈ occurringCharacterWeights x₂ C.E
          C.linearization C.actionX₂_trivial W pt}).Nonempty :=
      ⟨C.compactification.j (iZ.left z), hwocc⟩
    have hUneX : (C.compactification.j '' (U : Set V)).Nonempty := hUne.image _
    obtain ⟨ξ, hξW, hξU⟩ :=
      nonempty_preirreducible_inter hWopen hUopenX hWne hUneX
    obtain ⟨v0, hv0U, hv0ξ⟩ := hξU
    have hOopen : IsOpen ((U : Set V) ∩
        (C.compactification.j ≫ C.projectiveEmbedding.left) ⁻¹'
          {pt : C.E.projectiveBundle | w z ∈ occurringCharacterWeights x₂ C.E
            C.linearization C.actionX₂_trivial W pt}) :=
      U.isOpen.inter
        ((occurringWeightSet_isOpen x₂ C.E C.linearization C.actionX₂_trivial W
          (w z)).preimage (Scheme.Hom.continuous _))
    have hOne : ((U : Set V) ∩
        (C.compactification.j ≫ C.projectiveEmbedding.left) ⁻¹'
          {pt : C.E.projectiveBundle | w z ∈ occurringCharacterWeights x₂ C.E
            C.linearization C.actionX₂_trivial W pt}).Nonempty := by
      refine ⟨v0, hv0U, ?_⟩
      show w z ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (C.compactification.j v0))
      rw [hv0ξ]
      exact hξW
    haveI : JacobsonSpace V := AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace v
    obtain ⟨v', hv'O, hv'cp⟩ :=
      nonempty_inter_closedPoints hOne hOopen.isLocallyClosed
    exact ⟨⟨v', hv'cp⟩, hv'O.1, hv'O.2⟩
  constructor
  · intro hnoF
    have hxmem : x.val ∈ B.sourceOpen := (hmemF x).mpr hnoF
    have hb0β : b₀ = β₁ := hleastβ1 x hx hxmem b₀ hb₀least
    obtain ⟨x', hx'mem, hx'w⟩ := choosePt B.sourceOpen B.sourceOpen_nonempty
    have hx'nonfix : x' ∉ MulAction.fixedPoints Kˣ (closedPoints V) := by
      intro hfix
      have hself := fixedPoint_selfLimit v normal false x' hfix
      exact (hmemF x').mp hx'mem ⟨x', hself⟩
    obtain ⟨b0', _, hb0'least, _, _⟩ := leaf4ext x' hx'nonfix
    have hβle : β₁ ≤ w z := by
      have h := hleastβ1 x' hx'nonfix hx'mem b0' hb0'least
      rw [← h]
      exact hb0'least.2 hx'w
    rw [hb0β]
    exact hβle
  · intro hnoT
    have hxmem : x.val ∈ B.targetOpen := (hmemT x).mpr hnoT
    have hbInfβ : bInf = β₂ := hgreatestβ2 x hx hxmem bInf hbInfgr
    obtain ⟨x', hx'mem, hx'w⟩ := choosePt B.targetOpen B.targetOpen_nonempty
    have hx'nonfix : x' ∉ MulAction.fixedPoints Kˣ (closedPoints V) := by
      intro hfix
      have hself := fixedPoint_selfLimit v normal true x' hfix
      exact (hmemT x').mp hx'mem ⟨x', hself⟩
    obtain ⟨_, bInf', _, hbInf'gr, _⟩ := leaf4ext x' hx'nonfix
    have hwle : w z ≤ β₂ := by
      have h := hgreatestβ2 x' hx'nonfix hx'mem bInf' hbInf'gr
      rw [← h]
      exact hbInf'gr.2 hx'w
    rw [hbInfβ]
    exact hwle

/-- The source open is exactly the locus of closed points with no zero limit in `V`, and the
target open is exactly the locus with no infinity limit. The least occurring weight at a
nonfixed closed point of the source open occurs at its zero-limit point in the endpoint copy
of `X₁`, and the greatest occurring weight at a nonfixed closed point of the target open
occurs at its infinity-limit point in the endpoint copy of `X₂`. -/
@[blueprint "HodgeAtoms.sourceOpenTargetOpen_endpointWeight"]
theorem sourceOpenTargetOpen_endpointWeight
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    letI := ClosedPointAction.action v
    (∀ x : closedPoints V, x.val ∈ B.sourceOpen ↔ ¬∃ y, L false x y) ∧
    (∀ x : closedPoints V, x.val ∈ B.targetOpen ↔ ¬∃ y, L true x y) ∧
    (∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      x.val ∈ B.sourceOpen → ∀ b₀ : ℤ,
        IsLeast (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.compactification.j x.val))) b₀ →
        ∃ ξ : X₁, b₀ ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.endpoint₁.left ξ))) ∧
    (∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      x.val ∈ B.targetOpen → ∀ bInf : ℤ,
        IsGreatest (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.compactification.j x.val))) bInf →
        ∃ ξ : X₂, bInf ∈ occurringCharacterWeights x₂ C.E C.linearization
          C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.endpoint₂.left ξ))) := by
  intro C W rep Z w L
  letI := C.actionX₂
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := ClosedPointAction.action v
  let chart := (OrbitLimits.construction v normal).val.1
  let zeroSection := (OrbitLimits.construction v normal).val.2.1
  let jover : Over.mk v ⟶ Over.mk C.compactification.p :=
    Over.homMk C.compactification.j C.compactification.obj.ι_π
  let occ : C.compactification.Xbar → Set ℤ := fun ξ =>
    occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
      (C.projectiveEmbedding.left ξ)
  let Eb : ℤ → X₂.Modules := fun b => (W.summand b).toSheafOfModules
  have hqcEb : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
    (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
      C.actionX₂_trivial W).choose
  letI : ∀ b : ℤ, (Eb b).IsQuasicoherent := hqcEb
  letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ W.projection b) :=
    fun b =>
      have : Epi (W.projection b) :=
        SplitEpi.epi ⟨(W.summand b).ι, W.inclusion_projection b⟩
      epi_comp _ _
  let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
    Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
      ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ W.projection b)
  have hoccEmb : ∀ (b : ℤ) (pt : C.E.projectiveBundle), pt ∈ Set.range (emb b) →
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W pt = {b} := by
    intro b pt hpt
    exact occurringCharacterWeights_of_summand_point x₂ C.E C.linearization
      C.actionX₂_trivial W b hqcEb pt hpt
  have huniq : ∀ (x' : closedPoints V) (e' : Bool)
      (f g : Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒 ⟶
        Over.mk C.compactification.p),
      chart e' ≫ f = ClosedPointAction.orbit v x' ≫ jover →
      chart e' ≫ g = ClosedPointAction.orbit v x' ≫ jover → f = g := by
    intro x' e' f g hf hg
    apply Over.OverMorphism.ext
    haveI : AlgebraicGeometry.IsReduced (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Polynomial K))))
    have ha1ft : LocallyOfFiniteType
        (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    haveI : LocallyOfFiniteType (f.left ≫ C.compactification.p) := by
      have hw : f.left ≫ C.compactification.p =
          (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).hom := Over.w f
      rw [hw]
      exact ha1ft
    haveI : Smooth C.compactification.p := C.smoothVbar
    refine ext_of_apply_eq C.compactification.p (Set.range (chart e').left)
      ((OrbitLimits.construction v normal).property.2.1 e').isOpen_range.isLocallyClosed
      ((OrbitLimits.construction v normal).property.2.2.1 e') ?_ ?_
    · rintro _ ⟨t, rfl⟩ _
      have h1 := congrArg (fun h : 𝐆 ⟶ Over.mk C.compactification.p => h.left t) hf
      have h2 := congrArg (fun h : 𝐆 ⟶ Over.mk C.compactification.p => h.left t) hg
      simpa only [Over.comp_left, Scheme.Hom.comp_apply] using h1.trans h2.symm
    · exact (Over.w f).trans (Over.w g).symm
  have hrepF : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 false
      B.sourceOpen := B.sourceOpen_represents_no_limit
  change (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false =
    {x : closedPoints V | x.val ∈ B.sourceOpen} at hrepF
  have hrepT : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 true
      B.targetOpen := B.targetOpen_represents_no_limit
  change (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true =
    {x : closedPoints V | x.val ∈ B.targetOpen} at hrepT
  have hmemF : ∀ x' : closedPoints V, x'.val ∈ B.sourceOpen ↔ ¬∃ y, L false x' y := by
    intro x'
    constructor
    · intro hxmem hlim
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false := by
        rw [hrepF]
        exact hxmem
      change ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 false x') at hlocus
      obtain ⟨y, hy⟩ := hlim
      change ∃ f : (OrbitLimits.construction v normal).val.2.2.2.1 false x',
        (OrbitLimits.construction v normal).val.2.2.2.2.1 false x' f = y at hy
      obtain ⟨f, -⟩ := hy
      exact hlocus ⟨f⟩
    · intro hno
      have hnoext : ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 false x') := by
        rintro ⟨f⟩
        exact hno ⟨(OrbitLimits.construction v normal).val.2.2.2.2.1 false x' f, ⟨f, rfl⟩⟩
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 false :=
        hnoext
      rw [hrepF] at hlocus
      exact hlocus
  have hmemT : ∀ x' : closedPoints V, x'.val ∈ B.targetOpen ↔ ¬∃ y, L true x' y := by
    intro x'
    constructor
    · intro hxmem hlim
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true := by
        rw [hrepT]
        exact hxmem
      change ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 true x') at hlocus
      obtain ⟨y, hy⟩ := hlim
      change ∃ f : (OrbitLimits.construction v normal).val.2.2.2.1 true x',
        (OrbitLimits.construction v normal).val.2.2.2.2.1 true x' f = y at hy
      obtain ⟨f, -⟩ := hy
      exact hlocus ⟨f⟩
    · intro hno
      have hnoext : ¬Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 true x') := by
        rintro ⟨f⟩
        exact hno ⟨(OrbitLimits.construction v normal).val.2.2.2.2.1 true x' f, ⟨f, rfl⟩⟩
      have hlocus : x' ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 true :=
        hnoext
      rw [hrepT] at hlocus
      exact hlocus
  have leaf4ext : ∀ x' : closedPoints V, x' ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      ∃ b0' bInf' : ℤ, IsLeast (occ (C.compactification.j x'.val)) b0' ∧
        IsGreatest (occ (C.compactification.j x'.val)) bInf' ∧
        ∀ e' : Bool, ∃ f : Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒 ⟶
            Over.mk C.compactification.p,
          chart e' ≫ f = ClosedPointAction.orbit v x' ≫ jover ∧
          (zeroSection ≫ f ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) ∈
            Set.range (emb (if e' then bInf' else b0')) := by
    intro x' hx'
    obtain ⟨b0', bInf', hleast, hgreat, -, hext⟩ :=
      (orbitLimits_characterWeight v normal x₁ x₂ φ hφ B data).2 x' hx'
    refine ⟨b0', bInf', ?_, ?_, hext⟩
    · constructor
      · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) b0').mpr hleast.1
      · intro b hb
        exact hleast.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) b).mp hb)
    · constructor
      · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) bInf').mpr hgreat.1
      · intro b hb
        exact hgreat.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial W (C.projectiveEmbedding.left
            (C.compactification.j x'.val)) b).mp hb)
  refine ⟨hmemF, hmemT, ?_, ?_⟩
  · intro x hx hxmem b0 hb0
    obtain ⟨b0', _, hb0'least, _, hext⟩ := leaf4ext x hx
    obtain ⟨f', hf'chart, hf'mem⟩ := hext false
    obtain ⟨fC, hfCchart, hfCzero⟩ := C.sourceOpen_limit_endpoint₁ x hxmem
    have hfeq : f' = fC := huniq x false f' fC hf'chart hfCchart
    rw [hfeq] at hf'mem
    have hpt_eq : (zeroSection ≫ fC ≫ C.projectiveEmbedding).left
        (IsLocalRing.closedPoint K) =
        C.projectiveEmbedding.left (C.endpoint₁.left
          (B.kappa1.hom (B.piMinus.left ⟨x.val, hxmem⟩))) :=
      congrArg C.projectiveEmbedding.left hfCzero
    rw [hpt_eq] at hf'mem
    have hptmem : C.projectiveEmbedding.left (C.endpoint₁.left
        (B.kappa1.hom (B.piMinus.left ⟨x.val, hxmem⟩))) ∈ Set.range (emb b0') := hf'mem
    have hoccpt : occ (C.endpoint₁.left
        (B.kappa1.hom (B.piMinus.left ⟨x.val, hxmem⟩))) = {b0'} :=
      hoccEmb b0' _ hptmem
    have hbb0 : b0 = b0' := le_antisymm (hb0.2 hb0'least.1) (hb0'least.2 hb0.1)
    refine ⟨B.kappa1.hom (B.piMinus.left ⟨x.val, hxmem⟩), ?_⟩
    show b0 ∈ occ (C.endpoint₁.left (B.kappa1.hom (B.piMinus.left ⟨x.val, hxmem⟩)))
    rw [hoccpt, hbb0]
    exact Set.mem_singleton _
  · intro x hx hxmem bInf hbInf
    obtain ⟨_, bInf', _, hbInf'gr, hext⟩ := leaf4ext x hx
    obtain ⟨f', hf'chart, hf'mem⟩ := hext true
    obtain ⟨fC, hfCchart, hfCzero⟩ := C.targetOpen_limit_endpoint₂ x hxmem
    have hfeq : f' = fC := huniq x true f' fC hf'chart hfCchart
    rw [hfeq] at hf'mem
    have hpt_eq : (zeroSection ≫ fC ≫ C.projectiveEmbedding).left
        (IsLocalRing.closedPoint K) =
        C.projectiveEmbedding.left (C.endpoint₂.left
          (B.kappa2.hom (B.piPlus.left ⟨x.val, hxmem⟩))) :=
      congrArg C.projectiveEmbedding.left hfCzero
    rw [hpt_eq] at hf'mem
    have hptmem : C.projectiveEmbedding.left (C.endpoint₂.left
        (B.kappa2.hom (B.piPlus.left ⟨x.val, hxmem⟩))) ∈
        Set.range (emb bInf') := hf'mem
    have hoccpt : occ (C.endpoint₂.left
        (B.kappa2.hom (B.piPlus.left ⟨x.val, hxmem⟩))) = {bInf'} :=
      hoccEmb bInf' _ hptmem
    have hbbInf : bInf = bInf' := le_antisymm (hbInf'gr.2 hbInf.1) (hbInf.2 hbInf'gr.1)
    refine ⟨B.kappa2.hom (B.piPlus.left ⟨x.val, hxmem⟩), ?_⟩
    show bInf ∈ occ (C.endpoint₂.left (B.kappa2.hom (B.piPlus.left ⟨x.val, hxmem⟩)))
    rw [hoccpt, hbbInf]
    exact Set.mem_singleton _

end

end HodgeAtoms
