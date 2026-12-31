module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.weight_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.orbit_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.chart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.strict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency
import Hironaka.Scheme.ProjectiveBundle.Defs
import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Hironaka.Algebra.SymmetricAlgebra.Away
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.AffineComparison
import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.CoverNumber
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.SplitSections
import StacksFrontier.AlgebraicGeometry.Modules.RestrictLocality
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CanonicalSectionsInjective
import StacksFrontier.AlgebraicGeometry.ModuleLimits.RestrictGlue
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizeAffine
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TensorComparisonReading

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- The fixed-component character weight increases along the orbit order. The two
compactified limits of a nonfixed orbit lie in the projectivizations of its least
and greatest occurring character summands. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4"]
theorem orbitLimits_characterWeight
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
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z := schemeFixedLocus 𝐆 (Over.mk v) rep
    letI := ClosedPointAction.action v
    let e := fixedComponentEquiv v rep
    let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
    let (chart, zeroSection, _, _, _, _, _, _, _, _, prec) :=
      (OrbitLimits.construction v normal).val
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
      have : Epi (D.projection b) := SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
    let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
      Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
        ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b)
    let j : Over.mk v ⟶ Over.mk C.compactification.p :=
      Over.homMk C.compactification.j C.compactification.obj.ι_π
    -- A weight occurs when some degree-one section of its summand is nonzero at the point.
    let occurring : C.E.projectiveBundle → Set ℤ := fun p => {b |
      ∃ (U : X₂.affineOpens) (q : affineProjectiveBundle Γ(X₂, U) Γ(C.E, U)),
        (projectiveBundleGluingData C.E).cover.f U q = p ∧
        ∃ s : Γ(Eb b, U),
          SymmetricAlgebra.ι Γ(X₂, U) Γ(C.E, U)
            (Scheme.Modules.Hom.app (D.summand b).ι U s) ∉ q.asHomogeneousIdeal.toIdeal}
    (∀ z z' : Z.left, prec (e (ConnectedComponents.mk z)) (e (ConnectedComponents.mk z')) →
      w z < w z') ∧
    (∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      let weights := occurring ((j ≫ C.projectiveEmbedding).left x.val)
      ∃ b₀ bInf : ℤ, IsLeast weights b₀ ∧ IsGreatest weights bInf ∧ b₀ < bInf ∧
        ∀ endAtInfinity : Bool, ∃ f : 𝐀 ⟶ Over.mk C.compactification.p,
          chart endAtInfinity ≫ f = ClosedPointAction.orbit v x ≫ j ∧
          (zeroSection ≫ f ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) ∈
            Set.range (emb (if endAtInfinity then bInf else b₀))) := by
  intro rep Z e w
  split
  rename_i chart zeroSection _s _ext _val _L _loc _repr _att _rep2 prec heq
  simp only [Prod.ext_iff] at heq
  obtain ⟨hchart, hzeroS, -, -, -, hLeq, -, -, -, -, hpr⟩ := heq
  subst hchart hzeroS hLeq
  set chart := (OrbitLimits.construction v normal).val.1 with hchartdef
  set zeroSection := (OrbitLimits.construction v normal).val.2.1 with hzerodef
  intro C D Eb emb j occurring
  let _ := ClosedPointAction.action v
  let _ := C.actionX₂
  have : SheafOfModules.IsCoherent C.E := C.isCoherentE
  have : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  have : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
    (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
      C.actionX₂_trivial D).choose
  have : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
    have : Epi (D.projection b) := SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
    epi_comp _ _
  constructor
  · intro z z' hprec
    have hpreceq : prec = fun F₁ F₂ =>
        ∃ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) ∧
          (∃ y₁ : ↥(MulAction.fixedPoints Kˣ (closedPoints V)),
            ConnectedComponents.mk y₁ = F₁ ∧
              (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y₁.val) ∧
          (∃ y₂ : ↥(MulAction.fixedPoints Kˣ (closedPoints V)),
            ConnectedComponents.mk y₂ = F₂ ∧
              (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y₂.val) :=
      hpr.symm.trans (by
        have hp := (OrbitLimits.construction v normal).property.1
        rw [congrArg (fun t => t.2.2.2.2.2.1) hp]
        exact congrArg (fun t => t.2.2.2.2.2.2.2.2.2.2) hp)
    rw [hpreceq] at hprec
    obtain ⟨x, hxnonfixed, ⟨y₁, hy₁, hLy₁⟩, ⟨y₂, hy₂, hLy₂⟩⟩ := hprec
    obtain ⟨b₀, bInf, hl, hg, hext⟩ :=
      exists_orbit_family_extensions v normal x₁ x₂ φ hφ B data x
    obtain ⟨b₀', bInf', hl', hg', hlt⟩ :=
      occurringWeights_strict_of_nonfixed v normal x₁ x₂ φ hφ B data x hxnonfixed
    have hb₀eq : b₀' = b₀ := le_antisymm (hl'.2 hl.1) (hl.2 hl'.1)
    have hbInfeq : bInf' = bInf := le_antisymm (hg.2 hg'.1) (hg'.2 hg.1)
    have hlt' : b₀ < bInf := hb₀eq ▸ hbInfeq ▸ hlt
    obtain ⟨f0, hf0chart, hf0mem⟩ := hext false
    obtain ⟨fInf, hfInfchart, hfInfmem⟩ := hext true
    have : IsSeparated (Over.mk C.compactification.p).hom :=
      inferInstanceAs (IsSeparated C.compactification.p)
    have : LocallyOfFiniteType (Over.mk C.compactification.p).hom :=
      inferInstanceAs (LocallyOfFiniteType C.compactification.p)
    have huniq : ∀ (e' : Bool) (f g : 𝐀 ⟶ Over.mk C.compactification.p),
        chart e' ≫ f = ClosedPointAction.orbit v x ≫ j →
        chart e' ≫ g = ClosedPointAction.orbit v x ≫ j → f = g := fun e' f g hf hg =>
      orbitLimits_chart_hom_ext v normal e' f g (hf.trans hg.symm)
    have hdisjAll : ∀ b c : ℤ, b ≠ c →
        Disjoint (Set.range (emb b)) (Set.range (emb c)) := by
      have h := (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E
        C.linearization C.actionX₂_trivial D).choose_spec.2.2
      exact h.2
    have key : ∀ (e' : Bool) (b : ℤ) (fC : 𝐀 ⟶ Over.mk C.compactification.p),
        chart e' ≫ fC = ClosedPointAction.orbit v x ≫ j →
        (zeroSection ≫ fC ≫ C.projectiveEmbedding).left (IsLocalRing.closedPoint K) ∈
          Set.range (emb b) →
        ∀ (y : closedPoints V),
          (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e' x y →
          ∃ hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V),
            ∃ z0 : Z.left, e (ConnectedComponents.mk z0) =
              ConnectedComponents.mk ⟨y, hy⟩ ∧ w z0 = b := by
      intro e' b fC hfCchart hfCmem y hLy
      have hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V) :=
        orbitLimit_fixed v normal e' x y hLy
      have hLy' : (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e' x y := hLy
      rw [(OrbitLimits.construction v normal).property.1] at hLy'
      dsimp only at hLy'
      obtain ⟨fB, hfBval⟩ := hLy'
      have hfBeq : fB.val ≫ j = fC := by
        apply huniq e' (fB.val ≫ j) fC
        · rw [← Category.assoc]
          exact congrArg (· ≫ j) fB.property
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
      have hdisj := hdisjAll (w zcp.val) b hne
      exact Set.disjoint_left.mp hdisj hptw hpt
    obtain ⟨hy1fix, z1, hz1comp, hz1w⟩ := key false b₀ f0 hf0chart (by simpa using hf0mem) y₁.val hLy₁
    obtain ⟨hy2fix, z2, hz2comp, hz2w⟩ :=
      key true bInf fInf hfInfchart (by simpa using hfInfmem) y₂.val hLy₂
    have hspec := fixedComponentCharacterWeight_spec v normal x₁ x₂ φ hφ B data
    have hw1 : w z1 = w z := by
      have hmk : ConnectedComponents.mk z1 = ConnectedComponents.mk z := by
        apply (fixedComponentEquiv v rep).injective
        rw [hz1comp, hy₁]
      have hmem : z1 ∈ connectedComponent z := (ConnectedComponents.coe_eq_coe').mp hmk
      refine ((hspec z1 (w z)).mp ?_).symm
      rw [← connectedComponent_eq hmem]
      exact (hspec z (w z)).mpr rfl
    have hw2 : w z2 = w z' := by
      have hmk : ConnectedComponents.mk z2 = ConnectedComponents.mk z' := by
        apply (fixedComponentEquiv v rep).injective
        rw [hz2comp, hy₂]
      have hmem : z2 ∈ connectedComponent z' := (ConnectedComponents.coe_eq_coe').mp hmk
      refine ((hspec z2 (w z')).mp ?_).symm
      rw [← connectedComponent_eq hmem]
      exact (hspec z' (w z')).mpr rfl
    calc w z = b₀ := hw1.symm.trans hz1w
      _ < bInf := hlt'
      _ = w z' := (hw2.symm.trans hz2w).symm
  · intro x hx
    obtain ⟨b₀, bInf, hl, hg, hext⟩ :=
      exists_orbit_family_extensions v normal x₁ x₂ φ hφ B data x
    obtain ⟨b₀', bInf', hl', hg', hlt⟩ :=
      occurringWeights_strict_of_nonfixed v normal x₁ x₂ φ hφ B data x hx
    have hb₀eq : b₀' = b₀ := le_antisymm (hl'.2 hl.1) (hl.2 hl'.1)
    have hbInfeq : bInf' = bInf := le_antisymm (hg.2 hg'.1) (hg'.2 hg.1)
    refine ⟨b₀, bInf, ?_, ?_, hb₀eq ▸ hbInfeq ▸ hlt, fun endAtInfinity => ?_⟩
    · refine ⟨?_, fun b hb => ?_⟩
      · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial D ((j ≫ C.projectiveEmbedding).left x.val) _).mp hl.1
      · exact hl.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial D ((j ≫ C.projectiveEmbedding).left x.val) _).mpr hb)
    · refine ⟨?_, fun b hb => ?_⟩
      · exact (mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial D ((j ≫ C.projectiveEmbedding).left x.val) _).mp hg.1
      · exact hg.2 ((mem_occurringCharacterWeights_iff x₂ C.E C.linearization
          C.actionX₂_trivial D ((j ≫ C.projectiveEmbedding).left x.val) _).mpr hb)
    · obtain ⟨f, hfchart, hfzero⟩ := hext endAtInfinity
      exact ⟨f, hfchart, hfzero⟩

end HodgeAtoms
