module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.ratio_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.weight_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.weight_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.weight_monomial_chart

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open TauCeti.DiagonalizableGroup
open scoped MonObj

namespace HodgeAtoms

open ClosedPointAction

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- An affine scheme of finite type over `K` with an action of the rank-one split torus has an
affine good quotient. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.slope_quotient.0.HodgeAtoms.exists_affineGoodQuotient_splitTorus"]
private theorem exists_affineGoodQuotient_splitTorus (Y : Over 𝐒) [IsAffine Y.left]
    [LocallyOfFiniteType Y.hom] [ModObj 𝐆 Y] :
    ∃ (Q : Over 𝐒) (q : Y ⟶ Q) (hq : γ[𝐆, Y] ≫ q = snd 𝐆 Y ≫ q),
      IsAffine Q.left ∧ affineGoodQuotient 𝐆 Y Q inferInstance q hq := by
  letI := Mod.scalarRestriction (gmHom).hom.hom Y
  obtain ⟨Q, q, hinv, hQ, -, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine K Y
  have h1 := invariant_of_gmToSplit q (by ext; exact hinv)
  exact ⟨Q, q, h1, hQ, affineGoodQuotient_of_gmToSplit q _ hgood h1⟩

/-- On the preimage in a torus-stable open `W₀` of the cobordism of a chart basic open `D_T(s)`,
with `s` a weight monomial of slope `n / N`, the pullback of the ratio of `s` with another weight
monomial of the same slope is an invariant function, and the preimage is torus-stable. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.slope_quotient.0.HodgeAtoms.slopeRatio_invariant"]
private theorem slopeRatio_invariant
    {V : Scheme} {v : V ⟶ 𝐒}
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    {normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)}
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} {x₁ : X₁ ⟶ 𝐒} {x₂ : X₂ ⟶ 𝐒}
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    {φ : X₁.PartialIso X₂} {hφ : φ.IsOver x₁ x₂}
    {B : BirationalCobordism v normal x₁ x₂ φ hφ}
    (C : CompactifiedCobordism v normal x₁ x₂ φ hφ B)
    [SheafOfModules.IsCoherent C.E] [C.E.IsQuasicoherent] (W₀ : V.Opens)
    (stable : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W₀ → (u • x).val ∈ W₀)
    (T : X₂.affineOpens) {N : ℕ} (hN : 0 < N) {n : ℤ} {e e' : ℕ} (he : 0 < e) (he' : 0 < e')
    (s t : SymmetricAlgebra Γ(X₂, T) Γ(C.E, T))
    (hs : s ∈ SymmetricAlgebra.grading Γ(X₂, T) Γ(C.E, T) (N * e))
    (ht : t ∈ SymmetricAlgebra.grading Γ(X₂, T) Γ(C.E, T) (N * e'))
    (U : W₀.toScheme.Opens) :
    letI := C.actionX₂
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    s ∈ weightMonomialSpan x₂ C.E C.linearization C.actionX₂_trivial W ⟨T.1, T.2⟩ (N * e)
      (n * (e : ℤ)) →
    t ∈ weightMonomialSpan x₂ C.E C.linearization C.actionX₂_trivial W ⟨T.1, T.2⟩ (N * e')
      (n * (e' : ℤ)) →
    ∀ (hU : U = (W₀.ι ≫ C.compactification.j ≫ C.projectiveEmbedding.left) ⁻¹ᵁ
      chartBasicOpen C.E T s),
    letI := ClosedPointAction.openAction v W₀ stable
    (∀ u : Kˣ, U ≤ (translation (W₀.ι ≫ v) u).hom.left ⁻¹ᵁ U) ∧
    SectionsAgree (γ[𝐆, Over.mk (W₀.ι ≫ v)]).left (snd 𝐆 (Over.mk (W₀.ι ≫ v))).left
      ((W₀.ι ≫ C.compactification.j ≫ C.projectiveEmbedding.left).appLE
        (chartBasicOpen C.E T s) U hU.le
        (chartRatioSection C.E T (Nat.mul_pos hN he) s t hs ht)) := by
  intro W hsW htW hU
  letI := C.actionX₂
  letI := C.actionVbar
  letI := C.actionBundle
  letI := ClosedPointAction.openAction v W₀ stable
  have hincl : IsModHom 𝐆 (Over.homMk W₀.ι rfl : Over.mk (W₀.ι ≫ v) ⟶ Over.mk v) :=
    ClosedPointAction.openAction_equivariant v W₀ stable
  have hj : IsModHom 𝐆 (Over.homMk C.compactification.j C.compactification.obj.ι_π :
      Over.mk v ⟶ Over.mk C.compactification.p) := C.equivariant_compactification
  have hemb : IsModHom 𝐆 C.projectiveEmbedding := C.projectiveEmbedding_equivariant
  set F : Over.mk (W₀.ι ≫ v) ⟶ Over.mk (C.E.projectiveBundleπ ≫ x₂) :=
    (Over.homMk W₀.ι rfl : Over.mk (W₀.ι ≫ v) ⟶ Over.mk v) ≫
      (Over.homMk C.compactification.j C.compactification.obj.ι_π :
        Over.mk v ⟶ Over.mk C.compactification.p) ≫ C.projectiveEmbedding with hFdef
  have hF : IsModHom 𝐆 F := by
    rw [hFdef]
    infer_instance
  have hFleft : W₀.ι ≫ C.compactification.j ≫ C.projectiveEmbedding.left = F.left := rfl
  have hτ : ∀ u : Kˣ, (translation (W₀.ι ≫ v) u).hom.left ≫ F.left =
      F.left ≫ (translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left := by
    intro u
    have h : (translation (W₀.ι ≫ v) u).hom ≫ F =
        F ≫ (translation (C.E.projectiveBundleπ ≫ x₂) u).hom := by
      rw [translation_eq, translation_eq]
      exact TauCeti.translation_hom_comp _ F
    exact congrArg Over.Hom.left h
  letI : Algebra K Γ(X₂, T) :=
    ((@Scheme.baseRingToStructurePresheaf K _ X₂ ⟨x₂⟩).app (op (T : X₂.Opens))).hom.toAlgebra
  letI : Module K Γ(C.E, T) := Module.compHom _ (algebraMap K Γ(X₂, T))
  haveI : IsScalarTower K Γ(X₂, T) Γ(C.E, T) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hinv : ∀ u : Kˣ,
      ∃ hle : chartBasicOpen C.E T s ≤
          (translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left ⁻¹ᵁ chartBasicOpen C.E T s,
        (translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left.appLE (chartBasicOpen C.E T s)
            (chartBasicOpen C.E T s) hle
            (chartRatioSection C.E T (Nat.mul_pos hN he) s t hs ht) =
          chartRatioSection C.E T (Nat.mul_pos hN he) s t hs ht := by
    intro u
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
      C.actionBundle_linearization (Nat.mul_pos hN he) (Nat.mul_pos hN he') hs ht hsW htW
      (by push_cast; ring) u
  have hstable : ∀ u : Kˣ, U ≤ (translation (W₀.ι ≫ v) u).hom.left ⁻¹ᵁ U := by
    intro u x hx
    obtain ⟨hle, -⟩ := hinv u
    rw [hU, hFleft] at hx ⊢
    have h := hle hx
    change F.left ((translation (W₀.ι ≫ v) u).hom.left x) ∈ chartBasicOpen C.E T s
    rw [← Scheme.Hom.comp_apply, hτ u, Scheme.Hom.comp_apply]
    exact h
  refine ⟨hstable, ?_⟩
  haveI : LocallyOfFiniteType (W₀.ι ≫ v) := inferInstance
  refine sectionsAgree_of_translation (W₀.ι ≫ v) _ hstable fun u => ?_
  obtain ⟨hle, hfix⟩ := hinv u
  have hcongr : ∀ (g g' : W₀.toScheme ⟶ C.E.projectiveBundle) (_ : g = g')
      (a : U ≤ g ⁻¹ᵁ chartBasicOpen C.E T s) (b : U ≤ g' ⁻¹ᵁ chartBasicOpen C.E T s),
      g.appLE (chartBasicOpen C.E T s) U a = g'.appLE (chartBasicOpen C.E T s) U b := by
    rintro g g' rfl a b
    rfl
  have hm : (W₀.ι ≫ C.compactification.j ≫ C.projectiveEmbedding.left).appLE
        (chartBasicOpen C.E T s) U hU.le ≫
        (translation (W₀.ι ≫ v) u).hom.left.appLE U U (hstable u) =
      (translation (C.E.projectiveBundleπ ≫ x₂) u).hom.left.appLE (chartBasicOpen C.E T s)
          (chartBasicOpen C.E T s) hle ≫
        (W₀.ι ≫ C.compactification.j ≫ C.projectiveEmbedding.left).appLE
          (chartBasicOpen C.E T s) U hU.le := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact hcongr _ _ (hτ u) _ _
  have h2 := ConcreteCategory.congr_hom hm (chartRatioSection C.E T (Nat.mul_pos hN he) s t hs ht)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h2
  rw [h2, hfix]

/-- For a slope `n / N` whose semistable locus in the compactification lies in the cobordism, the
torus action on the open of the cobordism whose closed points are the semistable ones is
relatively affine. -/
@[blueprint "HodgeAtoms.slopeOpen_relativelyAffine"]
theorem slopeOpen_relativelyAffine
    {V : Scheme} {v : V ⟶ 𝐒}
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    {normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)}
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} {x₁ : X₁ ⟶ 𝐒} {x₂ : X₂ ⟶ 𝐒}
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    {φ : X₁.PartialIso X₂} {hφ : φ.IsOver x₁ x₂}
    {B : BirationalCobordism v normal x₁ x₂ φ hφ}
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (n : ℤ) (N : ℕ) (hN : 0 < N) (W₀ : V.Opens)
    (stable : letI := ClosedPointAction.action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W₀ → (u • x).val ∈ W₀) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    let occ : C.compactification.Xbar → Set ℤ := fun ξ =>
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left ξ)
    (∀ x : closedPoints V, x.val ∈ W₀ ↔ ∃ b ∈ occ (C.compactification.j x.val),
      ∃ b' ∈ occ (C.compactification.j x.val), (N : ℤ) * b ≤ n ∧ n ≤ (N : ℤ) * b') →
    (∀ ξ : C.compactification.Xbar,
      (∃ b ∈ occ ξ, ∃ b' ∈ occ ξ, (N : ℤ) * b ≤ n ∧ n ≤ (N : ℤ) * b') →
      ξ ∈ Set.range C.compactification.j) →
    letI := ClosedPointAction.openAction v W₀ stable
    relativelyAffine (G := 𝐆) (W₀.ι ≫ v) := by
  intro C W occ hW₀ hss
  letI := C.actionX₂
  haveI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  haveI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI := C.actionVbar
  letI := C.actionBundle
  letI := ClosedPointAction.openAction v W₀ stable
  haveI : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  haveI : X₂.IsSeparated := ⟨by
    rw [← terminal.comp_from x₂]
    infer_instance⟩
  set emb : C.compactification.Xbar ⟶ C.E.projectiveBundle := C.projectiveEmbedding.left
    with hembdef
  set j : V ⟶ C.compactification.Xbar := C.compactification.j with hjdef
  set f : W₀.toScheme ⟶ C.E.projectiveBundle := W₀.ι ≫ j ≫ emb with hfdef
  -- The index of the charts: a weight monomial of slope `n / N` over an affine open of `X₂`.
  let I := { i : Σ T : X₂.affineOpens, ℕ × SymmetricAlgebra Γ(X₂, T) Γ(C.E, T) //
    0 < i.2.1 ∧ i.2.2 ∈ weightMonomialSpan x₂ C.E C.linearization C.actionX₂_trivial W
      ⟨i.1.1, i.1.2⟩ (N * i.2.1) (n * (i.2.1 : ℤ)) }
  have hgr : ∀ i : I, i.1.2.2 ∈ SymmetricAlgebra.grading Γ(X₂, i.1.1) Γ(C.E, i.1.1)
      (N * i.1.2.1) := fun i =>
    weightMonomialSpan_le_grading x₂ C.E C.linearization C.actionX₂_trivial W i.1.1 _ _ _ i.2.2
  let D : I → C.E.projectiveBundle.Opens := fun i => chartBasicOpen C.E i.1.1 i.1.2.2
  let U : I → W₀.toScheme.Opens := fun i => f ⁻¹ᵁ D i
  -- Points of a chart are semistable.
  have hSSD : ∀ (i : I) (pt : C.E.projectiveBundle), pt ∈ D i →
      ∃ b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W pt,
        ∃ b' ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W pt,
          (N : ℤ) * b ≤ n ∧ n ≤ (N : ℤ) * b' := fun i pt hpt =>
    (exists_mem_chartBasicOpen_weightMonomial_iff x₂ C.E C.linearization C.actionX₂_trivial W
      pt hN).mp ⟨i.1.1, i.1.2.1, i.1.2.2, i.2.1, i.2.2, hpt⟩
  have hDW : ∀ i : I, (j ≫ emb) ⁻¹ᵁ D i ≤ W₀ := by
    intro i pt hpt
    by_contra hptW
    obtain ⟨q, ⟨hqD, hqW⟩, hqc⟩ := nonempty_inter_closedPoints
      (Z := (((j ≫ emb) ⁻¹ᵁ D i : V.Opens) : Set V) ∩ (W₀ : Set V)ᶜ) ⟨pt, hpt, hptW⟩
      (((j ≫ emb) ⁻¹ᵁ D i).isOpen.isLocallyClosed.inter
        W₀.isOpen.isClosed_compl.isLocallyClosed)
    exact hqW ((hW₀ ⟨q, hqc⟩).mpr (hSSD i _ hqD))
  have hcover : ∀ z : W₀.toScheme, ∃ i : I, z ∈ U i := by
    have hWO : W₀ ≤ ⨆ i : I, (j ≫ emb) ⁻¹ᵁ D i := by
      intro pt hpt
      by_contra hptO
      obtain ⟨q, ⟨hqW, hqO⟩, hqc⟩ := nonempty_inter_closedPoints
        (Z := (W₀ : Set V) ∩ ((⨆ i : I, (j ≫ emb) ⁻¹ᵁ D i : V.Opens) : Set V)ᶜ)
        ⟨pt, hpt, hptO⟩
        (W₀.isOpen.isLocallyClosed.inter
          (⨆ i : I, (j ≫ emb) ⁻¹ᵁ D i).isOpen.isClosed_compl.isLocallyClosed)
      apply hqO
      obtain ⟨T, e, t, he, htW, hmem⟩ := (exists_mem_chartBasicOpen_weightMonomial_iff x₂ C.E
        C.linearization C.actionX₂_trivial W (emb (j q)) hN).mpr ((hW₀ ⟨q, hqc⟩).mp hqW)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨T, e, t⟩, he, htW⟩, hmem⟩
    intro z
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hWO z.2)
    exact ⟨i, hi⟩
  have hUaff : ∀ i : I, IsAffineOpen (U i) := by
    intro i
    have hD : IsAffineOpen (D i) :=
      isAffineOpen_chartBasicOpen C.E i.1.1 (Nat.mul_pos hN i.2.1) _ (hgr i)
    haveI : IsClosedImmersion emb := C.projectiveEmbedding_closedImmersion
    have h1 : IsAffineOpen (emb ⁻¹ᵁ D i) := hD.preimage emb
    have h2 : emb ⁻¹ᵁ D i ≤ j.opensRange := fun a ha => hss a (hSSD i (emb a) ha)
    have h3 : IsAffineOpen (j ⁻¹ᵁ (emb ⁻¹ᵁ D i)) := h1.preimage_of_isOpenImmersion j h2
    have h4 : j ⁻¹ᵁ (emb ⁻¹ᵁ D i) ≤ W₀.ι.opensRange := by
      rw [Scheme.Opens.opensRange_ι]
      exact hDW i
    exact h3.preimage_of_isOpenImmersion W₀.ι h4
  -- The morphism to `X₂`.
  let π : Over.mk (W₀.ι ≫ v) ⟶ Over.mk x₂ := Over.homMk (f ≫ C.E.projectiveBundleπ) (by
    have h : emb ≫ C.E.projectiveBundleπ ≫ x₂ = C.compactification.p :=
      Over.w C.projectiveEmbedding
    change (f ≫ C.E.projectiveBundleπ) ≫ x₂ = W₀.ι ≫ v
    rw [hfdef, Category.assoc, Category.assoc, Category.assoc, h, C.compactification.obj.ι_π])
  have hincl : IsModHom 𝐆 (Over.homMk W₀.ι rfl : Over.mk (W₀.ι ≫ v) ⟶ Over.mk v) :=
    ClosedPointAction.openAction_equivariant v W₀ stable
  have hj : IsModHom 𝐆 (Over.homMk C.compactification.j C.compactification.obj.ι_π :
      Over.mk v ⟶ Over.mk C.compactification.p) := C.equivariant_compactification
  have hemb : IsModHom 𝐆 C.projectiveEmbedding := C.projectiveEmbedding_equivariant
  have hπ : γ[𝐆, Over.mk (W₀.ι ≫ v)] ≫ π = snd 𝐆 (Over.mk (W₀.ι ≫ v)) ≫ π := by
    set F : Over.mk (W₀.ι ≫ v) ⟶ Over.mk (C.E.projectiveBundleπ ≫ x₂) :=
      (Over.homMk W₀.ι rfl : Over.mk (W₀.ι ≫ v) ⟶ Over.mk v) ≫
        (Over.homMk C.compactification.j C.compactification.obj.ι_π :
          Over.mk v ⟶ Over.mk C.compactification.p) ≫ C.projectiveEmbedding with hFdef
    have hF : IsModHom 𝐆 F := by
      rw [hFdef]
      infer_instance
    have h1 : γ[𝐆, Over.mk (W₀.ι ≫ v)] ≫ F =
        (𝐆 ◁ F) ≫ γ[𝐆, Over.mk (C.E.projectiveBundleπ ≫ x₂)] := IsModHom.smul_hom (f := F)
    have h2 : (γ[𝐆, Over.mk (C.E.projectiveBundleπ ≫ x₂)]).left ≫ C.E.projectiveBundleπ =
        (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂))).left ≫ C.E.projectiveBundleπ :=
      C.actionBundle_over_X₂
    have h3 : (snd 𝐆 (Over.mk (W₀.ι ≫ v))).left ≫ F.left =
        (𝐆 ◁ F).left ≫ (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂))).left :=
      congrArg Over.Hom.left (whiskerLeft_snd 𝐆 F).symm
    refine Over.OverMorphism.ext ?_
    change (γ[𝐆, Over.mk (W₀.ι ≫ v)]).left ≫ F.left ≫ C.E.projectiveBundleπ =
      (snd 𝐆 (Over.mk (W₀.ι ≫ v))).left ≫ F.left ≫ C.E.projectiveBundleπ
    calc (γ[𝐆, Over.mk (W₀.ι ≫ v)]).left ≫ F.left ≫ C.E.projectiveBundleπ
        = (γ[𝐆, Over.mk (W₀.ι ≫ v)] ≫ F).left ≫ C.E.projectiveBundleπ :=
          (Category.assoc _ _ _).symm
      _ = (𝐆 ◁ F).left ≫ (γ[𝐆, Over.mk (C.E.projectiveBundleπ ≫ x₂)]).left ≫
            C.E.projectiveBundleπ := by
          rw [h1]
          exact Category.assoc _ _ _
      _ = (𝐆 ◁ F).left ≫ (snd 𝐆 (Over.mk (C.E.projectiveBundleπ ≫ x₂))).left ≫
            C.E.projectiveBundleπ := by rw [h2]
      _ = (snd 𝐆 (Over.mk (W₀.ι ≫ v))).left ≫ F.left ≫ C.E.projectiveBundleπ :=
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.E.projectiveBundleπ) h3.symm)).trans
            (Category.assoc _ _ _)
  have hUT : ∀ i : I, U i ≤ π.left ⁻¹ᵁ (i.1.1 : X₂.Opens) := fun i z hz =>
    chartBasicOpen_le C.E i.1.1 i.1.2.2 hz
  have hUT' : ∀ (i : I) (z : W₀.toScheme), π.left z ∈ (i.1.1 : X₂.Opens) →
      ∃ k : I, (k.1.1 : X₂.Opens) = (i.1.1 : X₂.Opens) ∧ z ∈ U k := by
    intro i z hz
    obtain ⟨k, hk⟩ := hcover z
    obtain ⟨e, t, he, htW, hmem⟩ := exists_weightMonomial_over_chart x₂ C.E C.linearization
      C.actionX₂_trivial W (f z) i.1.1 hz hN (hSSD k _ hk)
    exact ⟨⟨⟨i.1.1, e, t⟩, he, htW⟩, rfl, hmem⟩
  -- The torus actions on the charts and their quotients.
  have hinvU : ∀ i : I, ∀ u : Kˣ, U i ≤ (translation (W₀.ι ≫ v) u).hom.left ⁻¹ᵁ U i := fun i =>
    (slopeRatio_invariant C W₀ stable i.1.1 hN i.2.1 i.2.1 i.1.2.2 i.1.2.2 (hgr i) (hgr i) (U i)
      i.2.2 i.2.2 rfl).1
  have hstab : ∀ i : I, letI := ClosedPointAction.action (W₀.ι ≫ v)
      ∀ (u : Kˣ) (x : closedPoints W₀.toScheme), x.val ∈ U i → (u • x).val ∈ U i := by
    intro i u x hx
    rw [ClosedPointAction.translation_apply (W₀.ι ≫ v)]
    exact hinvU i u hx
  let act : ∀ i : I, ModObj 𝐆 (Over.mk ((U i).ι ≫ W₀.ι ≫ v)) := fun i =>
    ClosedPointAction.openAction (W₀.ι ≫ v) (U i) (hstab i)
  have hact : ∀ i : I, letI := act i
      IsModHom 𝐆 (Over.homMk (U i).ι rfl : Over.mk ((U i).ι ≫ W₀.ι ≫ v) ⟶ Over.mk (W₀.ι ≫ v)) :=
    fun i => ClosedPointAction.openAction_equivariant (W₀.ι ≫ v) (U i) (hstab i)
  have hquot : ∀ i : I, letI := act i
      ∃ (Q : Over 𝐒) (q : Over.mk ((U i).ι ≫ W₀.ι ≫ v) ⟶ Q)
        (hq : (act i).smul ≫ q = snd 𝐆 (Over.mk ((U i).ι ≫ W₀.ι ≫ v)) ≫ q),
        IsAffine Q.left ∧
          affineGoodQuotient 𝐆 (Over.mk ((U i).ι ≫ W₀.ι ≫ v)) Q (act i) q hq := by
    intro i
    letI := act i
    haveI : IsAffine (Over.mk ((U i).ι ≫ W₀.ι ≫ v)).left := hUaff i
    haveI : LocallyOfFiniteType (Over.mk ((U i).ι ≫ W₀.ι ≫ v)).hom :=
      inferInstanceAs (LocallyOfFiniteType ((U i).ι ≫ W₀.ι ≫ v))
    exact exists_affineGoodQuotient_splitTorus (K := K) (Over.mk ((U i).ι ≫ W₀.ι ≫ v))
  choose Q q hq hQaff hgood using hquot
  haveI := hQaff
  -- The invariant function cutting out the overlap of two charts over a common open of `X₂`.
  have hover : ∀ (i k : I), ∃ s : Γ(W₀.toScheme, U i ⊓ π.left ⁻¹ᵁ (k.1.1 : X₂.Opens)),
      SectionsAgree (γ[𝐆, Over.mk (W₀.ι ≫ v)]).left (snd 𝐆 (Over.mk (W₀.ι ≫ v))).left s ∧
        W₀.toScheme.basicOpen s = U i ⊓ U k := by
    intro i k
    let T' : X₂.affineOpens := ⟨(i.1.1 : X₂.Opens) ⊓ (k.1.1 : X₂.Opens), i.1.1.2.inf k.1.1.2⟩
    have hi : (T' : X₂.Opens) ≤ (i.1.1 : X₂.Opens) := inf_le_left
    have hk : (T' : X₂.Opens) ≤ (k.1.1 : X₂.Opens) := inf_le_right
    set s := SymmetricAlgebra.hironakaGradedMap (X₂.presheaf.map (homOfLE hi).op).hom
      (restrictSectionsSemilinear C.E hi) i.1.2.2 with hsdef
    set t := SymmetricAlgebra.hironakaGradedMap (X₂.presheaf.map (homOfLE hk).op).hom
      (restrictSectionsSemilinear C.E hk) k.1.2.2 with htdef
    have hsW := hironakaGradedMap_mem_weightMonomialSpan x₂ C.E C.linearization
      C.actionX₂_trivial W hi i.2.2
    have htW := hironakaGradedMap_mem_weightMonomialSpan x₂ C.E C.linearization
      C.actionX₂_trivial W hk k.2.2
    have hs := weightMonomialSpan_le_grading x₂ C.E C.linearization C.actionX₂_trivial W T' _ _ _
      hsW
    have ht := weightMonomialSpan_le_grading x₂ C.E C.linearization C.actionX₂_trivial W T' _ _ _
      htW
    have hDs : D i ⊓ C.E.projectiveBundleπ ⁻¹ᵁ (T' : X₂.Opens) = chartBasicOpen C.E T' s :=
      chartBasicOpen_inter_preimage C.E hi i.1.2.2
    have hDt : D k ⊓ C.E.projectiveBundleπ ⁻¹ᵁ (T' : X₂.Opens) = chartBasicOpen C.E T' t :=
      chartBasicOpen_inter_preimage C.E hk k.1.2.2
    have hopen : U i ⊓ π.left ⁻¹ᵁ (k.1.1 : X₂.Opens) = f ⁻¹ᵁ chartBasicOpen C.E T' s := by
      rw [← hDs]
      ext z
      constructor
      · rintro ⟨hz, hzk⟩
        exact ⟨hz, hUT i hz, hzk⟩
      · rintro ⟨hz, -, hzk⟩
        exact ⟨hz, hzk⟩
    refine ⟨f.appLE (chartBasicOpen C.E T' s) _ hopen.le
      (chartRatioSection C.E T' (Nat.mul_pos hN i.2.1) s t hs ht), ?_, ?_⟩
    · exact (slopeRatio_invariant C W₀ stable T' hN i.2.1 k.2.1 s t hs ht _ hsW htW hopen).2
    · rw [Scheme.basicOpen_appLE, chartRatioSection_basicOpen C.E T' (Nat.mul_pos hN i.2.1)
        (Nat.mul_pos hN k.2.1) s t hs ht, ← hDs, ← hDt]
      ext z
      constructor
      · rintro ⟨⟨hz, -⟩, ⟨-, -⟩, hzk, -⟩
        exact ⟨hz, hzk⟩
      · rintro ⟨hz, hzk⟩
        have h1 : π.left z ∈ (i.1.1 : X₂.Opens) := hUT i hz
        have h2 : π.left z ∈ (k.1.1 : X₂.Opens) := hUT k hzk
        exact ⟨⟨hz, h2⟩, ⟨hz, h1, h2⟩, hzk, h1, h2⟩
  -- Over a single open of `X₂` the two ratios are inverse to each other.
  have hsep : ∀ (i k : I), (i.1.1 : X₂.Opens) = (k.1.1 : X₂.Opens) →
      ∃ (s : Γ(W₀.toScheme, U i)) (t : Γ(W₀.toScheme, U k)),
        SectionsAgree (γ[𝐆, Over.mk (W₀.ι ≫ v)]).left (snd 𝐆 (Over.mk (W₀.ι ≫ v))).left s ∧
        SectionsAgree (γ[𝐆, Over.mk (W₀.ι ≫ v)]).left (snd 𝐆 (Over.mk (W₀.ι ≫ v))).left t ∧
        W₀.toScheme.basicOpen s = U i ⊓ U k ∧
        W₀.toScheme.presheaf.map (homOfLE inf_le_left : U i ⊓ U k ⟶ _).op s *
          W₀.toScheme.presheaf.map (homOfLE inf_le_right : U i ⊓ U k ⟶ _).op t = 1 := by
    rintro ⟨⟨T, e, s⟩, he, hsW⟩ ⟨⟨T₂, e₂, t⟩, he₂, htW⟩ hT
    obtain rfl : T = T₂ := Subtype.ext hT
    have hs := weightMonomialSpan_le_grading x₂ C.E C.linearization C.actionX₂_trivial W T _ _ _
      hsW
    have ht := weightMonomialSpan_le_grading x₂ C.E C.linearization C.actionX₂_trivial W T _ _ _
      htW
    set r := chartRatioSection C.E T (Nat.mul_pos hN he) s t hs ht with hr
    set r' := chartRatioSection C.E T (Nat.mul_pos hN he₂) t s ht hs with hr'
    refine ⟨f.appLE (chartBasicOpen C.E T s) _ le_rfl r,
      f.appLE (chartBasicOpen C.E T t) _ le_rfl r',
      (slopeRatio_invariant C W₀ stable T hN he he₂ s t hs ht _ hsW htW rfl).2,
      (slopeRatio_invariant C W₀ stable T hN he₂ he t s ht hs _ htW hsW rfl).2, ?_, ?_⟩
    · rw [Scheme.basicOpen_appLE, hr, chartRatioSection_basicOpen C.E T (Nat.mul_pos hN he)
        (Nat.mul_pos hN he₂) s t hs ht]
      ext z
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
    · have hle : f ⁻¹ᵁ chartBasicOpen C.E T s ⊓ f ⁻¹ᵁ chartBasicOpen C.E T t ≤
          f ⁻¹ᵁ (chartBasicOpen C.E T s ⊓ chartBasicOpen C.E T t) := le_rfl
      have h1 : f.appLE (chartBasicOpen C.E T s) (f ⁻¹ᵁ chartBasicOpen C.E T s) le_rfl ≫
            W₀.toScheme.presheaf.map (homOfLE (inf_le_left :
              f ⁻¹ᵁ chartBasicOpen C.E T s ⊓ f ⁻¹ᵁ chartBasicOpen C.E T t ≤ _)).op =
          C.E.projectiveBundle.presheaf.map (homOfLE (inf_le_left :
              chartBasicOpen C.E T s ⊓ chartBasicOpen C.E T t ≤ _)).op ≫
            f.appLE _ _ hle := by
        rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
      have h2 : f.appLE (chartBasicOpen C.E T t) (f ⁻¹ᵁ chartBasicOpen C.E T t) le_rfl ≫
            W₀.toScheme.presheaf.map (homOfLE (inf_le_right :
              f ⁻¹ᵁ chartBasicOpen C.E T s ⊓ f ⁻¹ᵁ chartBasicOpen C.E T t ≤ _)).op =
          C.E.projectiveBundle.presheaf.map (homOfLE (inf_le_right :
              chartBasicOpen C.E T s ⊓ chartBasicOpen C.E T t ≤ _)).op ≫
            f.appLE _ _ hle := by
        rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
      have h3 := ConcreteCategory.congr_hom h1 r
      have h4 := ConcreteCategory.congr_hom h2 r'
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h3 h4
      change W₀.toScheme.presheaf.map (homOfLE (inf_le_left :
            f ⁻¹ᵁ chartBasicOpen C.E T s ⊓ f ⁻¹ᵁ chartBasicOpen C.E T t ≤ _)).op
          (f.appLE (chartBasicOpen C.E T s) _ le_rfl r) *
        W₀.toScheme.presheaf.map (homOfLE (inf_le_right :
            f ⁻¹ᵁ chartBasicOpen C.E T s ⊓ f ⁻¹ᵁ chartBasicOpen C.E T t ≤ _)).op
          (f.appLE (chartBasicOpen C.E T t) _ le_rfl r') = 1
      rw [h3, h4, ← map_mul, hr, hr', chartRatioSection_mul C.E T (Nat.mul_pos hN he)
        (Nat.mul_pos hN he₂) s t hs ht, map_one]
  haveI : (Over.mk x₂).left.IsSeparated := ‹X₂.IsSeparated›
  obtain ⟨Y, p, hp, -, -, hY, -⟩ := exists_separated_affineGoodQuotient_of_charts 𝐆
    (Over.mk (W₀.ι ≫ v)) (Over.mk x₂) π hπ (fun i : I => (i.1.1 : X₂.Opens))
    (fun i => i.1.1.2) U hUT hcover hUT' act hact Q q hq hgood hover hsep
  exact relativelyAffine_of_exists (G := 𝐆) (W₀.ι ≫ v)
    ⟨Y.left, Y.hom, p, hp, hY.1, hY.2.2⟩

end

end HodgeAtoms
