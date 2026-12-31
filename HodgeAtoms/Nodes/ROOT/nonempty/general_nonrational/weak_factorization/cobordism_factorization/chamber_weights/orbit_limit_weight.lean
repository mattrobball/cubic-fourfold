module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- A nonfixed closed point has a least and a greatest occurring weight, and any limit of its orbit
in the cobordism is a fixed point on a component of that weight (least at zero, greatest at
infinity). -/
@[blueprint "orbit_limit_weight"]
theorem orbitLimit_weight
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
    let occ : C.compactification.Xbar → Set ℤ := fun ξ =>
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left ξ)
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
    let e := fixedComponentEquiv v rep
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    letI := ClosedPointAction.action v
    ∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      ∃ b₀ bInf : ℤ,
        IsLeast (occ (C.compactification.j x.val)) b₀ ∧
        IsGreatest (occ (C.compactification.j x.val)) bInf ∧ b₀ < bInf ∧
        (∀ y, L false x y → ∃ hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V),
          ∃ z : Z.left, e (ConnectedComponents.mk z) = ConnectedComponents.mk ⟨y, hy⟩ ∧
            w z = b₀) ∧
        (∀ y, L true x y → ∃ hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V),
          ∃ z : Z.left, e (ConnectedComponents.mk z) = ConnectedComponents.mk ⟨y, hy⟩ ∧
            w z = bInf) := by
  intro C W occ rep Z w e L x hx
  letI := C.actionX₂
  -- The orbit-limit chart and zero section, named once.
  let chart := (OrbitLimits.construction v normal).val.1
  let zeroSection := (OrbitLimits.construction v normal).val.2.1
  let jover : Over.mk v ⟶ Over.mk C.compactification.p :=
    Over.homMk C.compactification.j C.compactification.obj.ι_π
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := ClosedPointAction.action v
  -- Uniqueness of extensions to the compactification agreeing on the dense chart.
  have huniq : ∀ (e' : Bool) (f g : 𝐀 ⟶ Over.mk C.compactification.p),
      chart e' ≫ f = ClosedPointAction.orbit v x ≫ jover →
      chart e' ≫ g = ClosedPointAction.orbit v x ≫ jover → f = g := by
    intro e' f g hf hg
    apply Over.OverMorphism.ext
    haveI : AlgebraicGeometry.IsReduced 𝐀.left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Polynomial K))))
    have ha1ft : LocallyOfFiniteType 𝐀.hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    haveI : LocallyOfFiniteType (f.left ≫ C.compactification.p) := by
      have hw : f.left ≫ C.compactification.p = 𝐀.hom := Over.w f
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
  -- Leaf4: least/greatest occurring weights and both compactified extensions.
  obtain ⟨b₀, bInf, hleast, hgreat, hlt, hext⟩ :=
    (orbitLimits_characterWeight v normal x₁ x₂ φ hφ B data).2 x hx
  -- The summand projective embeddings, as in leaf4 and leaf3.
  let Eb : ℤ → X₂.Modules := fun b => (W.summand b).toSheafOfModules
  letI : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
    (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
      C.actionX₂_trivial W).choose
  letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ W.projection b) :=
    fun b =>
      have : Epi (W.projection b) :=
        SplitEpi.epi ⟨(W.summand b).ι, W.inclusion_projection b⟩
      epi_comp _ _
  let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
    Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
      ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ W.projection b)
  -- Match the leaf4 extrema to the native `occ` by the membership criterion.
  have hleast' : IsLeast (occ (C.compactification.j x.val)) b₀ := by
    constructor
    · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
        C.actionX₂_trivial W (C.projectiveEmbedding.left (C.compactification.j x.val))
        b₀).mpr hleast.1
    · intro b hb
      exact hleast.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
        C.actionX₂_trivial W (C.projectiveEmbedding.left (C.compactification.j x.val))
        b).mp hb)
  have hgreat' : IsGreatest (occ (C.compactification.j x.val)) bInf := by
    constructor
    · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
        C.actionX₂_trivial W (C.projectiveEmbedding.left (C.compactification.j x.val))
        bInf).mpr hgreat.1
    · intro b hb
      exact hgreat.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
        C.actionX₂_trivial W (C.projectiveEmbedding.left (C.compactification.j x.val))
        b).mp hb)
  -- The main comparison at one end.
  have key : ∀ (e' : Bool) (b : ℤ) (fC : 𝐀 ⟶ Over.mk C.compactification.p),
      chart e' ≫ fC = ClosedPointAction.orbit v x ≫ jover →
      (zeroSection ≫ fC ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) ∈
        Set.range (emb b) →
      ∀ y : closedPoints V, L e' x y →
        ∃ hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V),
          ∃ z : Z.left, e (ConnectedComponents.mk z) =
            ConnectedComponents.mk ⟨y, hy⟩ ∧ w z = b := by
    intro e' b fC hfCchart hfCmem y hLy
    have hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V) :=
      orbitLimit_fixed v normal e' x y hLy
    have hLy' : (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e' x y := hLy
    rw [(OrbitLimits.construction v normal).property.1] at hLy'
    dsimp only at hLy'
    obtain ⟨fB, hfBval⟩ := hLy'
    have hfBeq : fB.val ≫ jover = fC := by
      apply huniq e' (fB.val ≫ jover) fC
      · rw [← Category.assoc]
        exact congrArg (· ≫ jover) fB.property
      · exact hfCchart
    have hyval : (zeroSection ≫ fB.val).left (IsLocalRing.closedPoint K) = y.val := by
      have h := congrArg Subtype.val hfBval
      rw [ClosedPointAction.closedPointEquiv_val] at h
      exact h
    have hyval' : fB.val.left (zeroSection.left (IsLocalRing.closedPoint K)) = y.val :=
      hyval
    have hpt_eq : (zeroSection ≫ fC ≫ C.projectiveEmbedding).left
        (IsLocalRing.closedPoint K) =
        C.projectiveEmbedding.left (C.compactification.j y.val) := by
      rw [← hfBeq]
      exact congrArg _ (congrArg _ hyval')
    have hpt : C.projectiveEmbedding.left (C.compactification.j y.val) ∈
        Set.range (emb b) := by
      rw [hpt_eq] at hfCmem
      exact hfCmem
    obtain ⟨zcp, hzval, hzcomp⟩ := fixedComponentEquiv_lift v rep y hy
    refine ⟨hy, zcp.val, hzcomp, ?_⟩
    -- The weight of `zcp` is `b`: its component maps into both ranges otherwise.
    by_contra hne
    have hspec := fixedComponentCharacterWeight_spec v normal x₁ x₂ φ hφ B data
    have hsub := (hspec zcp.val (w zcp.val)).mpr rfl
    have hzmem : zcp.val ∈ connectedComponent zcp.val :=
      isConnected_singleton.subset_connectedComponent (Set.mem_singleton _)
        (Set.mem_singleton _)
    have hptw : C.projectiveEmbedding.left (C.compactification.j y.val) ∈
        Set.range (emb (w zcp.val)) := by
      have h := hsub ⟨zcp.val, hzmem, rfl⟩
      have hi : (rep.choose_spec.choose).left zcp.val = y.val := hzval
      have h' : C.projectiveEmbedding.left
          (C.compactification.j ((rep.choose_spec.choose).left zcp.val)) ∈
          Set.range (emb (w zcp.val)) := h
      rw [hi] at h'
      exact h'
    have hdisjAll : ∀ b c : ℤ, b ≠ c →
        Disjoint (Set.range (emb b)) (Set.range (emb c)) := by
      have h := (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E
        C.linearization C.actionX₂_trivial W).choose_spec.2.2
      exact h.2
    have hdisj := hdisjAll (w zcp.val) b hne
    exact Set.disjoint_left.mp hdisj hptw hpt
  obtain ⟨fC0, hfC0chart, hfC0mem⟩ := hext false
  obtain ⟨fC1, hfC1chart, hfC1mem⟩ := hext true
  exact ⟨b₀, bInf, hleast', hgreat', hlt,
    key false b₀ fC0 hfC0chart hfC0mem, key true bInf fC1 hfC1chart hfC1mem⟩

end

end HodgeAtoms
