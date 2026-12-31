module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.last_piece_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.first_piece_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
public import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chamber_rank_facts

public section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- At a maximum rank `A` of the ranking, a closed point of the cobordism lies in the target
open exactly when it lies in the rank-cut piece at `A` with no limit at infinity inside the
piece. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.plus_piece_target_open"]
theorem plusPiece_targetOpen
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B D m a) :
    let C := D.nativeCompactification
    letI := C.actionVbar
    letI := C.actionX₂
    let e : splitTorusOver 𝐒 (Fin 1) ≅ TauCeti.SplitTorus.groupScheme ℂ (Fin 1) :=
      splitTorusOverSpecIso ℂ (Fin 1)
    let eX : (splitTorusOver 𝐒 (Fin 1)).X ≅ 𝐆 := (Grp.forget _).mapIso e
    letI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk C.compactification.p) :=
      Mod.scalarRestriction eX.hom (Over.mk C.compactification.p)
    letI : ModObj (splitTorusOver 𝐒 (Fin 1)).X (Over.mk x₂) :=
      Mod.scalarRestriction eX.hom (Over.mk x₂)
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let D₀ : QuasicoherentSheaf X₂ := ⟨C.E, inferInstance⟩
    let E₂ : X₂.Modules := (SheafOfModules.symmetricPower X₂.sheaf 2).obj C.E
    let D₂ : QuasicoherentSheaf X₂ := ⟨E₂, inferInstance⟩
    letI : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI : SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X₂.sheaf)) :=
      AlgebraicGeometry.Scheme.isCoherent_unit X₂
    let A := ((gradedSymmetricAlgebra X₂).obj D₂).obj
    let i₂ : C.compactification.Xbar ⟶ Scheme.Modules.projectiveBundle (D₂.obj : X₂.Modules) :=
      C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀
    let i : C.compactification.Xbar ⟶ A.relativeProj :=
      i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom
    letI : IsClosedImmersion C.projectiveEmbedding.left :=
      C.projectiveEmbedding_closedImmersion
    letI : IsClosedImmersion (quadraticVeroneseMap D₀) :=
      quadraticVeroneseMap_isClosedImmersion D₀
    letI : IsClosedImmersion i₂ :=
      inferInstanceAs (IsClosedImmersion
        (C.projectiveEmbedding.left ≫ quadraticVeroneseMap D₀))
    letI : IsClosedImmersion i :=
      inferInstanceAs (IsClosedImmersion
        (i₂ ≫ (Stack.projectiveBundleIsoRelativeProj D₂).hom))
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let e := fixedComponentEquiv v rep
    let hpos := c.1.2.rankingWeights_nonempty
    let chamber := c.1.2.chamber
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    ∀ (hrange : Set.range χ.toFun = Set.range a),
      ∀ x : closedPoints V,
        (x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some (a ⟨m - 1, by omega⟩))
            ((Set.ext_iff.1 hrange _).2 ⟨⟨m - 1, by omega⟩, rfl⟩) ∧
          ¬∃ y : closedPoints V,
            y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some (a ⟨m - 1, by omega⟩))
              ((Set.ext_iff.1 hrange _).2 ⟨⟨m - 1, by omega⟩, rfl⟩) ∧ L true x y) ↔
          x.val ∈ B.targetOpen := by
  intro C e₀ eX D₀ E₂ D₂ A i₂ i' rep Z e hpos chamber L hrange x
  letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
  have hf := chamberRankFacts v normal x₁ x₂ φ hφ B D m a c
  have ha : ∃ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
      χ.toFun F = a ⟨m - 1, by omega⟩ :=
    (Set.ext_iff.1 hrange _).2 ⟨⟨m - 1, by omega⟩, rfl⟩
  have hAmax : ∀ F : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)),
      χ.toFun F ≤ a ⟨m - 1, by omega⟩ := by
    intro F
    have hmem : χ.toFun F ∈ Set.range a := hrange ▸ ⟨F, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    rw [← hi]
    have hle : i.val ≤ m - 1 := by have hi' := i.isLt; omega
    rcases eq_or_lt_of_le hle with h0 | h0
    · have hi1 : i = ⟨m - 1, by omega⟩ := Fin.ext h0
      rw [hi1]
    · exact le_of_lt (hf.2.1 i ⟨m - 1, by omega⟩ (Fin.lt_def.2 h0))
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  haveI : IsNoetherian V := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace V := inferInstance
  haveI : TopologicalSpace.NoetherianSpace (closedPoints V) := inferInstance
  haveI : TopologicalSpace.NoetherianSpace ↥(MulAction.fixedPoints ℂˣ (closedPoints V)) :=
    inferInstance
  haveI : Finite (ConnectedComponents ↥(MulAction.fixedPoints ℂˣ (closedPoints V))) :=
    TauCeti.finite_connectedComponents_of_noetherianSpace
  have hvalmax : ∀ (p : Σ m : ℕ, Fin m → Option ℤ),
      p = rankValues χ.toFun (Set.finite_range χ.toFun) →
      ∀ (h : 0 < p.1) (r : ℤ), p.2 ⟨p.1 - 1, by omega⟩ = some r →
        ∀ y ∈ Set.range χ.toFun, y ≤ r := by
    intro p hp h r hr y hy
    have hne : Nonempty (ConnectedComponents
        (MulAction.fixedPoints ℂˣ (closedPoints V))) := ⟨ha.choose⟩
    simp only [rankValues, hne, ↓reduceDIte] at hp
    subst hp
    have hr' := Option.some.inj hr
    rw [Finset.orderEmbOfFin_last _ h] at hr'
    rw [← hr']
    exact Finset.le_max' _ _ ((Set.finite_range χ.toFun).mem_toFinset.2 hy)
  obtain ⟨hm, -, -⟩ := firstPieceEndpoint v normal x₁ x₂ φ hφ B D χ
  have hlast := lastPieceEndpoint v normal x₁ x₂ φ hφ B D χ hm x
  dsimp only at hlast
  obtain ⟨a', ha', hval', hpiece'⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ
    ⟨(rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1 - 1, by omega⟩
  have ha'eq : a' = some (a ⟨m - 1, by omega⟩) := by
    cases a' with
    | none =>
      exfalso
      obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe ha.choose
      exact absurd y.property (Set.eq_empty_iff_forall_notMem.1 ha' _)
    | some r =>
      have hrA : a ⟨m - 1, by omega⟩ ≤ r :=
        hvalmax _ rfl hm r hval' _ ⟨ha.choose, ha.choose_spec⟩
      have hAr : r ≤ a ⟨m - 1, by omega⟩ := by
        obtain ⟨F', hF'⟩ := ha'
        have hle := hAmax F'
        rw [hF'] at hle
        exact hle
      rw [le_antisymm hAr hrA]
  subst ha'eq
  rw [hpiece'] at hlast
  exact hlast.symm

end

end HodgeAtoms
