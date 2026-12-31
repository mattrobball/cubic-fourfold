module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.weight_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.orbit_limit_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.ratio_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weights_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.closed_point_open_constancy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_closed_point_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.strict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.occurring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "cp" => IsLocalRing.closedPoint K

/-- All points of a closed integral copy `Y` of an end in the boundary of a compactified cobordism
have the same single character weight. -/
@[blueprint "HodgeAtoms.exists_endWeight"]
theorem exists_endWeight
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
    {Y : Scheme} (y : Y ⟶ 𝐒) [AlgebraicGeometry.IsIntegral Y] [LocallyOfFiniteType y]
    [QuasiCompact y]
    (e : Over.mk y ⟶ Over.mk data.nativeCompactification.compactification.p)
    (heclosed : IsClosedImmersion e.left)
    (hebd : Disjoint (Set.range e.left)
      (Set.range data.nativeCompactification.compactification.j)) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    ∃ β₁ : ℤ, ∀ ζ : Y,
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (e.left ζ)) = {β₁} := by
  intro C W
  letI := C.actionX₂
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := C.actionVbar
  letI := ClosedPointAction.action v
  haveI : IsIntegral C.compactification.Xbar := C.isIntegralVbar
  let occ : C.E.projectiveBundle → Set ℤ := fun pt =>
    occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W pt
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace y
  haveI : IsClosedImmersion e.left := heclosed
  have hsingle : ∀ ζ : Y, IsClosed ({ζ} : Set Y) →
      ∃ b : ℤ, occ (C.projectiveEmbedding.left (e.left ζ)) = {b} := by
    intro ζ hη
    have hηbar : IsClosed ({e.left ζ} : Set C.compactification.Xbar) := by
      have himg : e.left '' ({ζ} : Set Y) = {e.left ζ} := Set.image_singleton
      rw [← himg]
      exact (Scheme.Hom.isClosedEmbedding e.left).isClosedMap _ hη
    let ηbar : closedPoints C.compactification.Xbar := ⟨e.left ζ, mem_closedPoints_iff.mpr hηbar⟩
    have hnotj : ηbar.val ∉ Set.range C.compactification.j := fun hmem =>
      Set.disjoint_left.mp hebd ⟨ζ, rfl⟩ hmem
    have hfixed := boundaryClosedPoint_fixed v normal x₁ x₂ φ hφ B data ηbar hnotj
    exact fixedPoint_occurringWeights_singleton v normal x₁ x₂ φ hφ B data ηbar hfixed
  have hUopen : ∀ b : ℤ, IsOpen {pt : C.E.projectiveBundle | b ∈ occ pt} := fun b =>
    occurringWeightSet_isOpen x₂ C.E C.linearization C.actionX₂_trivial W b
  obtain ⟨β₁, hβ₁⟩ := closedPointOpen_constancy
    (g := fun ζ : Y => C.projectiveEmbedding.left (e.left ζ))
    (U := fun b : ℤ => {pt : C.E.projectiveBundle | b ∈ occ pt})
    (Continuous.comp (Scheme.Hom.continuous _) (Scheme.Hom.continuous _)) hUopen
    (by
      intro ζ hη
      obtain ⟨b, hb⟩ := hsingle ζ hη
      refine ⟨b, ?_, fun c hc => ?_⟩
      · show b ∈ occ (C.projectiveEmbedding.left (e.left ζ))
        rw [hb]
        exact Set.mem_singleton _
      · have hc' : c ∈ occ (C.projectiveEmbedding.left (e.left ζ)) := hc
        rw [hb] at hc'
        exact Set.mem_singleton_iff.mp hc')
  have honly : ∀ (ζ : Y) (c : ℤ), c ∈ occ (C.projectiveEmbedding.left (e.left ζ)) → c = β₁ := by
    intro ζ c hc
    have hopen : IsOpen ((fun ζ : Y => C.projectiveEmbedding.left (e.left ζ)) ⁻¹'
        {pt | c ∈ occ pt}) :=
      (hUopen c).preimage (Continuous.comp (Scheme.Hom.continuous _) (Scheme.Hom.continuous _))
    obtain ⟨ζ', hη'c, hη'⟩ := nonempty_inter_closedPoints ⟨ζ, hc⟩ hopen.isLocallyClosed
    obtain ⟨b, hb⟩ := hsingle ζ' hη'
    have h1 : c ∈ occ (C.projectiveEmbedding.left (e.left ζ')) := hη'c
    have h2 : β₁ ∈ occ (C.projectiveEmbedding.left (e.left ζ')) := hβ₁ ζ'
    rw [hb] at h1 h2
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
  refine ⟨β₁, fun ζ => Set.eq_singleton_iff_unique_mem.mpr ⟨hβ₁ ζ, fun c hc => honly ζ c hc⟩⟩

/-- Take one end of a compactified cobordism: a closed copy `Y` of an endpoint in the boundary,
such that the points of a nonempty open `U` of the cobordism have their limit (along the chart `j₀`
of the torus) on `Y`. If a point of the cobordism has the single character weight `β`, then `β`
does not occur at any point of `Y`. -/
@[blueprint "HodgeAtoms.endpointWeight_notMem"]
theorem endpointWeight_notMem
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
    {Y : Scheme} (y : Y ⟶ 𝐒) [AlgebraicGeometry.IsIntegral Y] [LocallyOfFiniteType y]
    [QuasiCompact y]
    (e : Over.mk y ⟶ Over.mk data.nativeCompactification.compactification.p)
    (heclosed : IsClosedImmersion e.left)
    (hebd : Disjoint (Set.range e.left)
      (Set.range data.nativeCompactification.compactification.j))
    (A : Over 𝐒) [IsReduced A.left] [IrreducibleSpace A.left] (j₀ : 𝐆 ⟶ A)
    [IsOpenImmersion j₀.left] (hj₀ : DenseRange j₀.left) (z₀ : 𝟙_ (Over 𝐒) ⟶ A)
    (U : V.Opens) (hU : (U : Set V).Nonempty)
    (hlim : ∀ x : closedPoints V, x.val ∈ U →
      ∃ f : A ⟶ Over.mk data.nativeCompactification.compactification.p,
        j₀ ≫ f = ClosedPointAction.orbit v x ≫
            Over.homMk (U := Over.mk v)
              (V := Over.mk data.nativeCompactification.compactification.p)
              data.nativeCompactification.compactification.j
              data.nativeCompactification.compactification.obj.ι_π ∧
          (z₀ ≫ f).left cp ∈ Set.range e.left) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    ∀ (v₀ : V) (β : ℤ),
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.compactification.j v₀)) = {β} →
      ∀ ξ : Y, β ∉ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (e.left ξ)) := by
  intro C W v₀ β hv₀ ξ hβξ
  letI := C.actionX₂
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := C.actionVbar
  letI := C.actionBundle
  letI := ClosedPointAction.action v
  haveI : IsIntegral C.compactification.Xbar := C.isIntegralVbar
  haveI : Smooth C.compactification.p := C.smoothVbar
  let occ : C.E.projectiveBundle → Set ℤ := fun pt =>
    occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W pt
  obtain ⟨β₁, hβ₁⟩ := exists_endWeight v normal x₁ x₂ φ hφ B data y e heclosed hebd
  have hend : ∀ ζ : Y, occ (C.projectiveEmbedding.left (e.left ζ)) = {β} := by
    have h : β = β₁ := by
      have h' : β ∈ occ (C.projectiveEmbedding.left (e.left ξ)) := hβξ
      rw [show occ (C.projectiveEmbedding.left (e.left ξ)) = {β₁} from hβ₁ ξ] at h'
      exact Set.mem_singleton_iff.mp h'
    intro ζ
    rw [h]
    exact hβ₁ ζ
  -- A chart around the point of weight `β`.
  set emb := C.projectiveEmbedding with hιdef
  set pt := emb.left (C.compactification.j v₀) with hptdef
  obtain ⟨T, hT⟩ : ∃ T : X₂.affineOpens, C.E.projectiveBundleπ pt ∈ (T : X₂.Opens) := by
    obtain ⟨T, hTaff, hTmem, -⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (C.E.projectiveBundleπ pt))
    exact ⟨⟨T, hTaff⟩, hTmem⟩
  have hchart : ∀ pt' : C.E.projectiveBundle, C.E.projectiveBundleπ pt' ∈ (T : X₂.Opens) →
      β ∈ occ pt' → ∃ s : SymmetricAlgebra Γ(X₂, T) Γ(C.E, T),
        s ∈ SymmetricAlgebra.grading Γ(X₂, T) Γ(C.E, T) 1 ∧
        s ∈ weightMonomialSpan x₂ C.E C.linearization C.actionX₂_trivial W ⟨T.1, T.2⟩ 1 β ∧
        pt' ∈ chartBasicOpen C.E T s := by
    intro pt' hpt' hocc
    have hbase : C.E.projectiveBundleπ pt' ∈ Set.range (X₂.directedAffineCover.f T) :=
      ⟨⟨C.E.projectiveBundleπ pt', hpt'⟩, rfl⟩
    obtain ⟨q, rfl⟩ := projectiveBundle_chartRep T pt' hbase
    obtain ⟨sec, hsec⟩ := (occurringCharacterWeights_chart_iff x₂ C.E C.linearization
      C.actionX₂_trivial W T q β).mp hocc
    refine ⟨_, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ _, ?_,
      (mem_chartBasicOpen_iff C.E T _ _).mpr ⟨q, rfl, hsec⟩⟩
    rw [weightMonomialSpan_eq_span x₂ C.E C.linearization C.actionX₂_trivial W ⟨T.1, T.2⟩ 1 β]
    refine Submodule.subset_span ⟨[⟨β, sec⟩], rfl, ?_, ?_⟩
    · simp
    · simp
  have hptocc : occ pt = {β} := hv₀
  obtain ⟨s, hs, hsW, hpts⟩ := hchart pt hT (by rw [hptocc]; exact Set.mem_singleton _)
  haveI : IsClosedImmersion emb.left := C.projectiveEmbedding_closedImmersion
  have hZ : IsClosed (Set.range (e.left ≫ emb.left)) :=
    (Scheme.Hom.isClosedEmbedding (e.left ≫ emb.left)).isClosed_range
  have hptZ : pt ∉ Set.range (e.left ≫ emb.left) := by
    rintro ⟨ζ, hη⟩
    have h : e.left ζ = C.compactification.j v₀ :=
      (Scheme.Hom.isClosedEmbedding emb.left).injective hη
    exact Set.disjoint_left.mp hebd ⟨ζ, rfl⟩ ⟨v₀, h.symm⟩
  obtain ⟨d, t, hd, htW, hptt, hsep⟩ := exists_weightMonomial_separating x₂ C.E C.linearization
    C.actionX₂_trivial W T s hs β _ hZ pt hpts hptZ
  have htgr := weightMonomialSpan_le_grading x₂ C.E C.linearization C.actionX₂_trivial W T _ _ t htW
  -- A closed point of `U` in the same chart.
  set O : C.E.projectiveBundle.Opens := chartBasicOpen C.E T s ⊓ chartBasicOpen C.E T t with hOdef
  have hOne : ((U : Set V) ∩ (C.compactification.j ≫ emb.left) ⁻¹ᵁ O).Nonempty :=
    nonempty_preirreducible_inter U.isOpen
      ((C.compactification.j ≫ emb.left) ⁻¹ᵁ O).isOpen hU
      ⟨v₀, hpts, hptt hptocc⟩
  haveI : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  obtain ⟨x', hx'O, hx'⟩ := nonempty_inter_closedPoints hOne
    (U.isOpen.inter
      ((C.compactification.j ≫ emb.left) ⁻¹ᵁ O).isOpen).isLocallyClosed
  let x : closedPoints V := ⟨x', hx'⟩
  obtain ⟨f, hf, ζ, hη⟩ := hlim x hx'O.1
  set jover : Over.mk v ⟶ Over.mk C.compactification.p :=
    Over.homMk C.compactification.j C.compactification.obj.ι_π with hjover
  haveI : IsModHom 𝐆 jover := C.equivariant_compactification
  set xbar : 𝟙_ (Over 𝐒) ⟶ Over.mk C.compactification.p :=
    (ClosedPointAction.closedPointEquiv v).symm x ≫ jover with hxbar
  have horb : j₀ ≫ f = TauCeti.orbitMap 𝐆 xbar := by
    rw [hf, ClosedPointAction.orbit_def]
    exact TauCeti.orbitMap_comp _ _ jover
  have hxbarpt : xbar.left cp = C.compactification.j x' := by
    have h := ClosedPointAction.closedPointEquiv_val v
      ((ClosedPointAction.closedPointEquiv v).symm x)
    rw [Equiv.apply_symm_apply] at h
    change C.compactification.j (((ClosedPointAction.closedPointEquiv v).symm x).left cp) = _
    rw [← h]
  set pty := emb.left ((z₀ ≫ f).left cp) with hptydef
  have hptyZ : pty ∈ Set.range (e.left ≫ emb.left) := ⟨ζ, by
    rw [hptydef, ← hη, Scheme.Hom.comp_apply]⟩
  have hptyocc : occ pty = {β} := by
    rw [hptydef, ← hη]
    exact hend ζ
  -- The limit lies over the same affine open of `X₂`.
  have hptyT : C.E.projectiveBundleπ pty ∈ (T : X₂.Opens) := by
    haveI : IsDominant j₀.left := ⟨hj₀⟩
    haveI : IsSeparated (Over.mk x₂).hom := inferInstanceAs (IsSeparated x₂)
    have h := orbitLimit_comp_invariant xbar j₀ f horb z₀ C.pi₂ C.pi₂_invariant
    have h' : C.pi₂.left ((z₀ ≫ f).left cp) = C.pi₂.left (xbar.left cp) :=
      congrArg (fun m : 𝟙_ (Over 𝐒) ⟶ Over.mk x₂ => m.left cp) h
    have hπ : ∀ a : C.compactification.Xbar,
        C.E.projectiveBundleπ (emb.left a) = C.pi₂.left a := fun a =>
      congrArg (fun m : C.compactification.Xbar ⟶ X₂ => m a) C.projectiveEmbedding_over_X₂
    rw [hptydef, hπ, h', ← hπ, hxbarpt]
    exact chartBasicOpen_le C.E T s hx'O.2.1
  obtain ⟨u, hu, huW, hptyu⟩ := hchart pty hptyT (by rw [hptyocc]; exact Set.mem_singleton _)
  -- Translations preserve `D_T(u)` and fix the ratios to `u`.
  letI : Algebra K Γ(X₂, T) :=
    ((@Scheme.baseRingToStructurePresheaf K _ X₂ ⟨x₂⟩).app (op (T : X₂.Opens))).hom.toAlgebra
  letI : Module K Γ(C.E, T) := Module.compHom _ (algebraMap K Γ(X₂, T))
  haveI : IsScalarTower K Γ(X₂, T) Γ(C.E, T) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hinvt : ∀ (d' : ℕ) (hd' : 0 < d') (t' : SymmetricAlgebra Γ(X₂, T) Γ(C.E, T))
      (ht' : t' ∈ SymmetricAlgebra.grading Γ(X₂, T) Γ(C.E, T) d')
      (_ : t' ∈ weightMonomialSpan x₂ C.E C.linearization C.actionX₂_trivial W ⟨T.1, T.2⟩ d'
        (β * (d' : ℤ))) (c : Kˣ),
      ∃ hle : chartBasicOpen C.E T u ≤
          (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) c).hom.left ⁻¹ᵁ
            chartBasicOpen C.E T u,
        (ClosedPointAction.translation (C.E.projectiveBundleπ ≫ x₂) c).hom.left.appLE
            (chartBasicOpen C.E T u) (chartBasicOpen C.E T u) hle
            (chartRatioSection C.E T one_pos u t' hu ht') =
          chartRatioSection C.E T one_pos u t' hu ht' := by
    intro d' hd' t' ht' ht'W c
    exact chartBasicOpen_translation_le_and_ratio_invariant x₂ C.E C.linearization
      C.actionX₂_trivial W T rfl C.actionBundle
      (by
        change (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂)) ≫
            (Over.homMk C.E.projectiveBundleπ rfl :
              Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)).left =
          ((𝐆 ◁ (Over.homMk C.E.projectiveBundleπ rfl :
              Over.mk (C.E.projectiveBundleπ ≫ x₂) ⟶ Over.mk x₂)) ≫
            snd 𝐆 (Over.mk x₂)).left
        rw [whiskerLeft_snd])
      C.actionBundle_linearization one_pos hd' hu ht' huW ht'W (by push_cast; ring) c
  haveI : IsModHom 𝐆 emb := C.projectiveEmbedding_equivariant
  have hA : ∀ (d' : ℕ) (hd' : 0 < d') (t' : SymmetricAlgebra Γ(X₂, T) Γ(C.E, T))
      (ht' : t' ∈ SymmetricAlgebra.grading Γ(X₂, T) Γ(C.E, T) d')
      (_ : t' ∈ weightMonomialSpan x₂ C.E C.linearization C.actionX₂_trivial W ⟨T.1, T.2⟩ d'
        (β * (d' : ℤ))), emb.left (xbar.left cp) ∈ chartBasicOpen C.E T t' →
      pty ∈ chartBasicOpen C.E T t' := by
    intro d' hd' t' ht' ht'W hxt
    obtain ⟨hxu, hiff⟩ := orbitLimit_mem_basicOpen_iff C.compactification.p
      (C.E.projectiveBundleπ ≫ x₂) emb xbar A j₀ hj₀ f horb z₀
      (chartRatioSection C.E T one_pos u t' hu ht')
      (fun c => (hinvt d' hd' t' ht' ht'W c).1) (fun c => (hinvt d' hd' t' ht' ht'W c).2) hptyu
    have hb := chartRatioSection_basicOpen C.E T one_pos hd' u t' hu ht'
    have hx1 : emb.left (xbar.left cp) ∈ C.E.projectiveBundle.basicOpen
        (chartRatioSection C.E T one_pos u t' hu ht') := by
      rw [hb]
      exact ⟨hxu, hxt⟩
    have hy1 : pty ∈ C.E.projectiveBundle.basicOpen
        (chartRatioSection C.E T one_pos u t' hu ht') := hiff.mp hx1
    rw [hb] at hy1
    exact hy1.2
  have hys : pty ∈ chartBasicOpen C.E T s := hA 1 one_pos s hs (by
    rwa [Nat.cast_one, mul_one]) (by
    rw [hxbarpt]
    exact hx'O.2.1)
  have hyt : pty ∈ chartBasicOpen C.E T t := hA d hd t htgr htW (by
    rw [hxbarpt]
    exact hx'O.2.2)
  exact hsep pty hptyZ hys hptyocc hyt

/-- The weight of a component of the fixed locus occurs at no point of either end of a
compactified cobordism. -/
@[blueprint "HodgeAtoms.fixedComponentWeight_notMem_ends"]
theorem fixedComponentWeight_notMem_ends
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
    ∀ z : Z.left,
      (∀ ξ : X₁, w z ∉ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (C.endpoint₁.left ξ))) ∧
      (∀ ξ : X₂, w z ∉ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (C.endpoint₂.left ξ))) := by
  intro C W rep Z w z
  letI := C.actionX₂
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := ClosedPointAction.action v
  let chart := (OrbitLimits.construction v normal).val.1
  let zeroSection := (OrbitLimits.construction v normal).val.2.1
  haveI : IsIntegral (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Polynomial K))))
  have hopen : ∀ e' : Bool, IsOpenImmersion (chart e').left :=
    (OrbitLimits.construction v normal).property.2.1
  have hdense : ∀ e' : Bool, DenseRange (chart e').left :=
    (OrbitLimits.construction v normal).property.2.2.1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V,
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left (C.compactification.j v₀)) = {w z} := by
    let iZ := rep.choose_spec.choose
    have hqc : ∀ b : ℤ, ((W.summand b).toSheafOfModules).IsQuasicoherent :=
      (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
        C.actionX₂_trivial W).choose
    have hspec := (fixedComponentCharacterWeight_spec v normal x₁ x₂ φ hφ B data z (w z)).mpr rfl
    have hzmem : z ∈ connectedComponent z := mem_connectedComponent
    exact ⟨iZ.left z, occurringCharacterWeights_of_summand_point x₂ C.E C.linearization
      C.actionX₂_trivial W (w z) hqc _ (hspec (Set.mem_image_of_mem _ hzmem))⟩
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · haveI := hopen false
    refine endpointWeight_notMem v normal x₁ x₂ φ hφ B data x₁ C.endpoint₁
      C.endpoint₁_closedImmersion C.endpoint₁_boundary _ (chart false) (hdense false) zeroSection
      B.sourceOpen B.sourceOpen_nonempty (fun x' hx' => ?_) v₀ (w z) hv₀ ξ
    obtain ⟨f, h1, h2⟩ := C.sourceOpen_limit_endpoint₁ x' hx'
    exact ⟨f, h1, _, h2.symm⟩
  · haveI := hopen true
    refine endpointWeight_notMem v normal x₁ x₂ φ hφ B data x₂ C.endpoint₂
      C.endpoint₂_closedImmersion C.endpoint₂_boundary _ (chart true) (hdense true) zeroSection
      B.targetOpen B.targetOpen_nonempty (fun x' hx' => ?_) v₀ (w z) hv₀ ξ
    obtain ⟨f, h1, h2⟩ := C.targetOpen_limit_endpoint₂ x' hx'
    exact ⟨f, h1, _, h2.symm⟩

/-- The fixed-component character weight at a fixed point of the cobordism is strictly
between the least weight at any source-open nonfixed point and the greatest weight at any
target-open nonfixed point. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.endpoint_weight_strict"]
theorem endpoint_weight_strict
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
    (∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      x.val ∈ B.sourceOpen → ∀ b₀ : ℤ,
        IsLeast (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.compactification.j x.val))) b₀ →
        ∀ z : Z.left, b₀ < w z) ∧
    (∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      x.val ∈ B.targetOpen → ∀ bInf : ℤ,
        IsGreatest (occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
          (C.projectiveEmbedding.left (C.compactification.j x.val))) bInf →
        ∀ z : Z.left, w z < bInf) := by
  intro C W rep Z w L
  letI := C.actionX₂
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := ClosedPointAction.action v
  have hnot := fixedComponentWeight_notMem_ends v normal x₁ x₂ φ hφ B data
  have hend := sourceOpenTargetOpen_endpointWeight v normal x₁ x₂ φ hφ B data
  constructor
  · intro x hx hxmem b₀ hb₀ z
    obtain ⟨_, bInf, -, hbInf, -⟩ := occurringWeights_strict_of_nonfixed v normal x₁ x₂ φ hφ B
      data x hx
    have hle : b₀ ≤ w z := (boundaryLimit_weight_bound v normal x₁ x₂ φ hφ B data x hx b₀ bInf
      hb₀ hbInf z).1 ((hend.1 x).mp hxmem)
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨ξ, hξ⟩ := hend.2.2.1 x hx hxmem b₀ hb₀
    rw [heq] at hξ
    exact (hnot z).1 ξ hξ
  · intro x hx hxmem bInf hbInf z
    obtain ⟨b₀, _, hb₀, -, -⟩ := occurringWeights_strict_of_nonfixed v normal x₁ x₂ φ hφ B
      data x hx
    have hle : w z ≤ bInf := (boundaryLimit_weight_bound v normal x₁ x₂ φ hφ B data x hx b₀ bInf
      hb₀ hbInf z).2 ((hend.2.1 x).mp hxmem)
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨ξ, hξ⟩ := hend.2.2.2 x hx hxmem bInf hbInf
    rw [← heq] at hξ
    exact (hnot z).2 ξ hξ

end

end HodgeAtoms
