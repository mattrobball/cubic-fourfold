module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_piece_cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_quasi_elementary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.piece_descriptions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.sequence_of_ranking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.cobordism_of_partial_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.geometric_quotient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.open_action

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- A piece of the ranked list realizes a step between two geometric quotients of its no-limit
opens which are joined by a compatible partial isomorphism. -/
theorem sequencePieceCobordism_of_quotients
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (i : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).1)
    (Um Up : V.Opens) {Wm Wp : Scheme.{0}} (sm : Wm ⟶ X₂) (sp : Wp ⟶ X₂)
    (qm : Um.toScheme ⟶ Wm) (qp : Up.toScheme ⟶ Wp) (f : Wm.PartialIso Wp)
    (haff : ∀ (hPs : letI := action v
        ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i → (u • x).val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i),
      letI := openAction v ((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i) hPs
      relativelyAffine (G := 𝐆) (((rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i).ι ≫ v))
    (hle : B.sourceOpen ⊓ B.targetOpen ≤ Um ⊓ Up)
    (hUm : ∀ x : closedPoints V, x.val ∈ Um ↔ x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i ∧
      ¬∃ y : closedPoints V, y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i ∧
        (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false x y)
    (hUp : ∀ x : closedPoints V, x.val ∈ Up ↔ x.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i ∧
      ¬∃ y : closedPoints V, y.val ∈ (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i ∧
        (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true x y)
    (gm : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ Um → (t • x).val ∈ Um)
        (h : qm ≫ sm ≫ x₂ = Um.ι ≫ v),
        (quotients v normal).2.2.1 Um stable (sm ≫ x₂) (Over.homMk qm h))
    (gp : letI := action v
      ∃ (stable : ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ Up → (t • x).val ∈ Up)
        (h : qp ≫ sp ≫ x₂ = Up.ι ≫ v),
        (quotients v normal).2.2.1 Up stable (sp ≫ x₂) (Over.homMk qp h))
    (hf : f.IsOver sm sp)
    (hstep : ∃ h : Set.range (V.homOfLE (inf_le_left : Um ⊓ Up ≤ Um) ≫ qm) =
        Set.range f.source.ι,
      Set.range (V.homOfLE (inf_le_right : Um ⊓ Up ≤ Up) ≫ qp) = Set.range f.target.ι ∧
      IsOpenImmersion.lift f.source.ι (V.homOfLE (inf_le_left : Um ⊓ Up ≤ Um) ≫ qm)
          (le_of_eq h) ≫ f.iso.hom ≫ f.target.ι =
        V.homOfLE (inf_le_right : Um ⊓ Up ≤ Up) ≫ qp) :
    sequencePieceCobordism v normal x₁ x₂ φ hφ B data χ i Um Up sm sp qm qp f := by
  obtain ⟨sUm, hqm, geom⟩ := gm
  obtain ⟨sUp, hqp, geop⟩ := gp
  set P := (rankCutPieceFamily v normal x₁ x₂ φ hφ B data χ).2.2 i with hPdef
  have : Nonempty P.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B data χ i
  have : AlgebraicGeometry.IsIntegral P.toScheme := isIntegral_of_isOpenImmersion P.ι
  have : QuasiCompact (P.ι ≫ v) := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B data χ i
  have hPn : ∀ x : P.toScheme, IsIntegrallyClosed (P.toScheme.presheaf.stalk x) :=
    rankCutPiece_normal v normal x₁ x₂ φ hφ B data χ i
  have hPs : letI := action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ P → (u • x).val ∈ P :=
    fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B data χ i u x).mp hx
  let := openAction v P hPs
  have hQE : quasiElementary (P.ι ≫ v) hPn := piece_quasi_elementary v normal x₁ x₂ φ hφ B data χ i
  have hRA : relativelyAffine (G := 𝐆) (P.ι ≫ v) := haff hPs
  have hmodP := openAction_equivariant v P hPs
  have hPinter : ∀ (U : V.Opens), (∀ x : closedPoints V, x.val ∈ U → x.val ∈ P) → U ≤ P := by
    intro U h
    have h1 := opens_eq_of_closedPoints v (U ⊓ P) U fun x =>
      ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩
    exact h1 ▸ inf_le_right
  have hUmP : Um ≤ P := hPinter Um fun x hx => ((hUm x).1 hx).1
  have hUpP : Up ≤ P := hPinter Up fun x hx => ((hUp x).1 hx).1
  -- the no-limit opens and quotients, seen on the piece
  have htr : ∀ (U : V.Opens) (hUP : U ≤ P)
      (sU : letI := action v
        ∀ (t : ℂˣ) (x : closedPoints V), x.val ∈ U → (t • x).val ∈ U)
      {Q : Scheme.{0}} (s : Q ⟶ 𝐒) (q : U.toScheme ⟶ Q) (hq : q ≫ s = U.ι ≫ v)
      (_geo : (quotients v normal).2.2.1 U sU s (Over.homMk q hq)),
      ∃ (sU' : letI := action (P.ι ≫ v)
          ∀ (t : ℂˣ) (x : closedPoints P.toScheme), x.val ∈ P.ι ⁻¹ᵁ U →
            (t • x).val ∈ P.ι ⁻¹ᵁ U)
        (α : (P.ι ⁻¹ᵁ U).toScheme ≅ U.toScheme)
        (p : Over.mk ((P.ι ⁻¹ᵁ U).ι ≫ P.ι ≫ v) ⟶ Over.mk s),
        α.hom ≫ U.ι = (P.ι ⁻¹ᵁ U).ι ≫ P.ι ∧ p.left = α.hom ≫ q ∧
          (quotients (P.ι ≫ v) hPn).2.2.1 (P.ι ⁻¹ᵁ U) sU' s p := by
    intro U hUP sU Q s q hq geo
    have sU' := openAction_stable_preimage v P hPs U sU
    have himg : P.ι ''ᵁ P.ι ⁻¹ᵁ U = U := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 hUP
    let α : (P.ι ⁻¹ᵁ U).toScheme ≅ U.toScheme :=
      P.ι.isoImage (P.ι ⁻¹ᵁ U) ≪≫ V.isoOfEq himg
    have hα : α.hom ≫ U.ι = (P.ι ⁻¹ᵁ U).ι ≫ P.ι := by
      simp only [α, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι]
      exact Scheme.Hom.isoImage_hom_ι _ _
    let β : Over.mk ((P.ι ⁻¹ᵁ U).ι ≫ P.ι ≫ v) ≅ Over.mk (U.ι ≫ v) :=
      Over.isoMk α (by
        change α.hom ≫ U.ι ≫ v = (P.ι ⁻¹ᵁ U).ι ≫ P.ι ≫ v
        rw [← Category.assoc, hα, Category.assoc])
    have hβ : (openAction (P.ι ≫ v) (P.ι ⁻¹ᵁ U) sU').smul ≫ β.hom =
        (𝐆 ◁ β.hom) ≫ (openAction v U sU).smul := by
      let := openAction (P.ι ≫ v) (P.ι ⁻¹ᵁ U) sU'
      let := openAction v U sU
      have hmodU := openAction_equivariant v U sU
      have hmodUP := openAction_equivariant (P.ι ≫ v) (P.ι ⁻¹ᵁ U) sU'
      let iU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
      let iP : Over.mk (P.ι ≫ v) ⟶ Over.mk v := Over.homMk P.ι rfl
      let iUP : Over.mk ((P.ι ⁻¹ᵁ U).ι ≫ P.ι ≫ v) ⟶ Over.mk (P.ι ≫ v) :=
        Over.homMk (P.ι ⁻¹ᵁ U).ι rfl
      have hβι : β.hom ≫ iU = iUP ≫ iP := Over.OverMorphism.ext hα
      have : Mono iU := Over.mono_of_mono_left iU
      rw [← cancel_mono iU]
      have h1 : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ iU = (𝐆 ◁ iU) ≫ γ[𝐆, Over.mk v] := hmodU.smul_hom
      have h2 : γ[𝐆, Over.mk ((P.ι ⁻¹ᵁ U).ι ≫ P.ι ≫ v)] ≫ iUP =
          (𝐆 ◁ iUP) ≫ γ[𝐆, Over.mk (P.ι ≫ v)] := hmodUP.smul_hom
      have h3 : γ[𝐆, Over.mk (P.ι ≫ v)] ≫ iP = (𝐆 ◁ iP) ≫ γ[𝐆, Over.mk v] := hmodP.smul_hom
      change (γ[𝐆, Over.mk ((P.ι ⁻¹ᵁ U).ι ≫ P.ι ≫ v)] ≫ β.hom) ≫ iU =
        ((𝐆 ◁ β.hom) ≫ γ[𝐆, Over.mk (U.ι ≫ v)]) ≫ iU
      rw [Category.assoc, Category.assoc, h1, hβι, reassoc_of% h2, h3,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        hβι]
    have geo' := geometricQuotient_of_equivariantIso v normal U sU (P.ι ≫ v) hPn
      (P.ι ⁻¹ᵁ U) sU' β hβ s (Over.homMk q hq) geo
    exact ⟨sU', α, β.hom ≫ Over.homMk q hq, hα, rfl, geo'⟩
  obtain ⟨sUm', αm, pm, hαm, hpm, gm'⟩ := htr Um hUmP sUm (sm ≫ x₂) qm hqm geom
  obtain ⟨sUp', αp, pp, hαp, hpp, gp'⟩ := htr Up hUpP sUp (sp ≫ x₂) qp hqp geop
  have rm := OrbitLimits.representative_of_open v normal P hPn hPs false Um hUm
  have rp := OrbitLimits.representative_of_open v normal P hPn hPs true Up hUp
  obtain ⟨y, hys, hyt, -⟩ := exists_common_closedPoint v normal x₁ x₂ φ hφ B data χ i
  have hyP : y.val ∈ P := ((hUm y).1 (hle ⟨hys, hyt⟩).1).1
  have hne₁ : ((P.ι ⁻¹ᵁ Um : P.toScheme.Opens) : Set P.toScheme).Nonempty :=
    ⟨⟨y.val, hyP⟩, (hle ⟨hys, hyt⟩).1⟩
  have hne₂ : ((P.ι ⁻¹ᵁ Up : P.toScheme.Opens) : Set P.toScheme).Nonempty :=
    ⟨⟨y.val, hyP⟩, (hle ⟨hys, hyt⟩).2⟩
  have heff : ∀ u : ℂˣ, (translation (P.ι ≫ v) u).hom = 𝟙 (Over.mk (P.ι ≫ v)) → u = 1 := by
    intro u hu
    apply B.effective u
    apply Over.OverMorphism.ext
    have h1 := translation_openAction_ι v P hPs u
    have h2 : P.ι ≫ (translation v u).hom.left = P.ι ≫ 𝟙 V := by
      rw [Category.comp_id, ← h1, hu]
      exact Category.id_comp _
    have : IsDominant P.ι := ⟨by
      have hd : Dense (P : Set V) := P.isOpen.dense ⟨y.val, hyP⟩
      change DenseRange P.ι
      rw [DenseRange, Scheme.Opens.range_ι]
      exact hd⟩
    have hsep : V.IsSeparated := by
      have h3 : IsSeparated (v ≫ Limits.terminal.from 𝐒) := inferInstance
      exact ⟨by rwa [Subsingleton.elim (Limits.terminal.from V) (v ≫ Limits.terminal.from _)]⟩
    have : AlgebraicGeometry.IsReduced (Over.mk v).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced V)
    have : (Over.mk v).left.IsSeparated := hsep
    exact ext_of_isDominant P.ι h2
  -- the step map is compatible with the quotient maps on the overlap in the piece
  have hcomp : ∃ h : Set.range (P.toScheme.homOfLE (inf_le_left :
          P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Um) ≫ pm.left) = Set.range f.source.ι,
      Set.range (P.toScheme.homOfLE (inf_le_right :
          P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Up) ≫ pp.left) = Set.range f.target.ι ∧
      IsOpenImmersion.lift f.source.ι (P.toScheme.homOfLE (inf_le_left :
          P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Um) ≫ pm.left) (le_of_eq h) ≫
          f.iso.hom ≫ f.target.ι =
        P.toScheme.homOfLE (inf_le_right :
          P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Up) ≫ pp.left := by
    obtain ⟨hr1, hr2, hl⟩ := hstep
    have himg : P.ι ''ᵁ (P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up) = Um ⊓ Up := by
      rw [← Scheme.Hom.preimage_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 (inf_le_left.trans hUmP)
    let θ : (P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up).toScheme ≅ (Um ⊓ Up).toScheme :=
      P.ι.isoImage _ ≪≫ V.isoOfEq himg
    have hθ : θ.hom ≫ (Um ⊓ Up).ι = (P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up).ι ≫ P.ι := by
      simp only [θ, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι]
      exact Scheme.Hom.isoImage_hom_ι _ _
    have e1 : P.toScheme.homOfLE (inf_le_left :
          P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Um) ≫ pm.left =
        θ.hom ≫ V.homOfLE (inf_le_left : Um ⊓ Up ≤ Um) ≫ qm := by
      have h1 : P.toScheme.homOfLE (inf_le_left :
            P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Um) ≫ αm.hom =
          θ.hom ≫ V.homOfLE (inf_le_left : Um ⊓ Up ≤ Um) := by
        rw [← cancel_mono Um.ι, Category.assoc, Category.assoc, hαm, V.homOfLE_ι, hθ,
          Scheme.homOfLE_ι_assoc]
      rw [hpm, ← Category.assoc, h1, Category.assoc]
    have e2 : P.toScheme.homOfLE (inf_le_right :
          P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Up) ≫ pp.left =
        θ.hom ≫ V.homOfLE (inf_le_right : Um ⊓ Up ≤ Up) ≫ qp := by
      have h1 : P.toScheme.homOfLE (inf_le_right :
            P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Up) ≫ αp.hom =
          θ.hom ≫ V.homOfLE (inf_le_right : Um ⊓ Up ≤ Up) := by
        rw [← cancel_mono Up.ι, Category.assoc, Category.assoc, hαp, V.homOfLE_ι, hθ,
          Scheme.homOfLE_ι_assoc]
      rw [hpp, ← Category.assoc, h1, Category.assoc]
    have hsurj : ∀ {Y : Scheme.{0}} (k : (Um ⊓ Up).toScheme ⟶ Y),
        Set.range (θ.hom ≫ k) = Set.range k := by
      intro Y k
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        (Scheme.Hom.surjective θ.hom).range_eq, Set.image_univ]
    have h1 := (congrArg (fun k : (P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up).toScheme ⟶ Wm => Set.range k)
      e1).trans ((hsurj _).trans hr1)
    have h2 := (congrArg (fun k : (P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up).toScheme ⟶ Wp => Set.range k)
      e2).trans ((hsurj _).trans hr2)
    refine ⟨h1, h2, ?_⟩
    have h3 : IsOpenImmersion.lift f.source.ι (P.toScheme.homOfLE (inf_le_left :
          P.ι ⁻¹ᵁ Um ⊓ P.ι ⁻¹ᵁ Up ≤ P.ι ⁻¹ᵁ Um) ≫ pm.left) (le_of_eq h1) =
        θ.hom ≫ IsOpenImmersion.lift f.source.ι
          (V.homOfLE (inf_le_left : Um ⊓ Up ≤ Um) ≫ qm) (le_of_eq hr1) := by
      rw [← cancel_mono f.source.ι, IsOpenImmersion.lift_fac, Category.assoc,
        IsOpenImmersion.lift_fac, e1]
    rw [h3, Category.assoc, hl, e2]
  have hOver : f.IsOver (sm ≫ x₂) (sp ≫ x₂) := by
    change f.iso.hom ≫ f.target.ι ≫ sp ≫ x₂ = f.source.ι ≫ sm ≫ x₂
    have h := hf
    change f.iso.hom ≫ f.target.ι ≫ sp = f.source.ι ≫ sm at h
    have h' := congrArg (· ≫ x₂) h
    simpa only [Category.assoc] using h'
  have hIm : AlgebraicGeometry.IsIntegral Wm := geom.1
  have hIp : AlgebraicGeometry.IsIntegral Wp := geop.1
  have geom2 := (quotients_geometric_iff v normal Um sUm (sm ≫ x₂) (Over.homMk qm hqm)).1 geom
  have geop2 := (quotients_geometric_iff v normal Up sUp (sp ≫ x₂) (Over.homMk qp hqp)).1 geop
  have : IsSeparated (sm ≫ x₂) := geom2.2.1
  have : LocallyOfFiniteType (sm ≫ x₂) := geom2.2.2.1
  have : QuasiCompact (sm ≫ x₂) := geom2.2.2.2.1
  have : IsSeparated (sp ≫ x₂) := geop2.2.1
  have : LocallyOfFiniteType (sp ≫ x₂) := geop2.2.2.1
  have : QuasiCompact (sp ≫ x₂) := geop2.2.2.2.1
  obtain ⟨cob, h₁, h₂, hm, hp⟩ := exists_birationalCobordism_of_partialIso (P.ι ≫ v) hPn heff
    (sm ≫ x₂) (sp ≫ x₂) f hOver rm rp hne₁ hne₂ sUm' sUp' pm pp gm' gp' hcomp
  let eM : cob.sourceOpen.toScheme ≅ Um.toScheme := P.toScheme.isoOfEq h₁ ≪≫ αm
  let eP : cob.targetOpen.toScheme ≅ Up.toScheme := P.toScheme.isoOfEq h₂ ≪≫ αp
  refine sequencePieceCobordism_intro v normal x₁ x₂ φ hφ B data χ i P hPdef hPn hPs Um Up sm sp qm qp f hle hf hOver
    hQE hRA cob eM eP ?_ ?_ ?_ ?_
  · simp only [eM, Iso.trans_hom, Category.assoc, hαm, Scheme.isoOfEq_hom_ι_assoc]
  · simp only [eP, Iso.trans_hom, Category.assoc, hαp, Scheme.isoOfEq_hom_ι_assoc]
  · rw [hm, hpm]
    simp only [eM, Iso.trans_hom, Category.assoc]
  · rw [hp, hpp]
    simp only [eP, Iso.trans_hom, Category.assoc]

end HodgeAtoms
