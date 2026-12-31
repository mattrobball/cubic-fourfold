module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece_quasi_compact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- For every compactified-cobordism datum over `ℂ`, every compatible strict ranking `χ`,
and every `0 ≤ i < m`, the rank-cut open `B_{a_i}` is a quasi-elementary cobordism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_quasi_elementary"]
theorem piece_quasi_elementary
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (i : Fin (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).1) :
    let U := (rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ).2.2 i
    letI : Nonempty U.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B D χ i
    letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    letI : QuasiCompact (U.ι ≫ v) := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B D χ i
    letI : ModObj 𝐆 (Over.mk (U.ι ≫ v)) :=
      ClosedPointAction.openAction v U
        (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B D χ i u x).mp hx)
    quasiElementary (U.ι ≫ v) (rankCutPiece_normal v normal x₁ x₂ φ hφ B D χ i) := by
  intro U
  letI : Nonempty U.toScheme := rankCutPiece_nonempty v normal x₁ x₂ φ hφ B D χ i
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : QuasiCompact (U.ι ≫ v) := rankCutPiece_quasiCompact v normal x₁ x₂ φ hφ B D χ i
  letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
  have hstable : ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U :=
    fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B D χ i u x).mp hx
  letI : ModObj 𝐆 (Over.mk (U.ι ≫ v)) :=
    ClosedPointAction.openAction v U
      (fun u x hx => (rankCutPieceInvariant v normal x₁ x₂ φ hφ B D χ i u x).mp hx)
  letI : MulAction ℂˣ (closedPoints U.toScheme) := ClosedPointAction.action (U.ι ≫ v)
  show quasiElementary (U.ι ≫ v) (rankCutPiece_normal v normal x₁ x₂ φ hφ B D χ i)
  obtain ⟨a, ha, -, hUeq⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ i
  have hUeq' : U = rankCutPiece v normal x₁ x₂ φ hφ B χ a ha := hUeq
  let iU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
  let incl : closedPoints U.toScheme → closedPoints V := fun x =>
    ClosedPointAction.closedPointEquiv v
      ((ClosedPointAction.closedPointEquiv (U.ι ≫ v)).symm x ≫ iU)
  haveI : IsModHom 𝐆 iU := ClosedPointAction.openAction_equivariant v U hstable
  have hincl_val : ∀ x : closedPoints U.toScheme, (incl x).val = U.ι x.val := by
    intro x
    show (ClosedPointAction.closedPointEquiv v
      ((ClosedPointAction.closedPointEquiv (U.ι ≫ v)).symm x ≫ iU)).val = U.ι x.val
    rw [ClosedPointAction.closedPointEquiv_val]
    change U.ι (((ClosedPointAction.closedPointEquiv (U.ι ≫ v)).symm x).left
      (IsLocalRing.closedPoint ℂ)) = U.ι x.val
    rw [← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
  have hequiv : ∀ (u : ℂˣ) (x : closedPoints U.toScheme), incl (u • x) = u • incl x := by
    intro u x
    apply Subtype.ext
    rw [hincl_val]
    exact ClosedPointAction.openAction_closedPoints v U hstable u x
  have hLtransport : ∀ (e : Bool) (xU : closedPoints U.toScheme)
      (yU : closedPoints U.toScheme),
      (OrbitLimits.construction (U.ι ≫ v)
        (rankCutPiece_normal v normal x₁ x₂ φ hφ B D χ i)).val.2.2.2.2.2.1 e xU yU →
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e (incl xU) (incl yU) := by
    intro e xU yU hL
    obtain ⟨dataU, hdataU, -⟩ := OrbitLimits.construction (U.ι ≫ v)
      (rankCutPiece_normal v normal x₁ x₂ φ hφ B D χ i)
    obtain ⟨dataV, hdataV, -⟩ := OrbitLimits.construction v normal
    subst hdataU
    subst hdataV
    obtain ⟨f, hf⟩ := hL
    have horbit : ClosedPointAction.orbit (U.ι ≫ v) xU ≫ iU =
        ClosedPointAction.orbit v (incl xU) := by
      show ClosedPointAction.orbit (U.ι ≫ v) xU ≫ iU =
        ClosedPointAction.orbit v (ClosedPointAction.closedPointEquiv v
          ((ClosedPointAction.closedPointEquiv (U.ι ≫ v)).symm xU ≫ iU))
      simp only [ClosedPointAction.orbit_def, Equiv.symm_apply_apply]
      exact TauCeti.orbitMap_comp _ _ _
    refine ⟨⟨f.val ≫ iU, ?_⟩, ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ iU) f.property).trans horbit)
    · have hsymm := congrArg (ClosedPointAction.closedPointEquiv (U.ι ≫ v)).symm hf
      simp only [Equiv.symm_apply_apply] at hsymm
      exact congrArg (ClosedPointAction.closedPointEquiv v)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ iU) hsymm))
  rw [quasiElementary_iff_no_precedes]
  intro F₁U F₂U hprecU
  obtain ⟨xU, hxU, ⟨y₁U, hy₁U, hL₁U⟩, ⟨y₂U, hy₂U, hL₂U⟩⟩ := hprecU
  have hxV : incl xU ∉ MulAction.fixedPoints ℂˣ (closedPoints V) := by
    intro hfix
    apply hxU
    rw [MulAction.mem_fixedPoints] at hfix ⊢
    intro u
    have h := hfix u
    rw [← hequiv u xU] at h
    have hv := congrArg Subtype.val h
    rw [hincl_val, hincl_val] at hv
    have hinj : (u • xU).val = xU.val := Subtype.ext hv
    exact Subtype.ext hinj
  have hy₁Vfix : incl y₁U.val ∈ MulAction.fixedPoints ℂˣ (closedPoints V) := by
    rw [MulAction.mem_fixedPoints]
    intro u
    rw [← hequiv u y₁U.val, MulAction.mem_fixedPoints.1 y₁U.property u]
  have hy₂Vfix : incl y₂U.val ∈ MulAction.fixedPoints ℂˣ (closedPoints V) := by
    rw [MulAction.mem_fixedPoints]
    intro u
    rw [← hequiv u y₂U.val, MulAction.mem_fixedPoints.1 y₂U.property u]
  let F₁V : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)) :=
    ConnectedComponents.mk ⟨incl y₁U.val, hy₁Vfix⟩
  let F₂V : ConnectedComponents (MulAction.fixedPoints ℂˣ (closedPoints V)) :=
    ConnectedComponents.mk ⟨incl y₂U.val, hy₂Vfix⟩
  have hprecV : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.2 F₁V F₂V := by
    refine ⟨incl xU, hxV,
      ⟨⟨incl y₁U.val, hy₁Vfix⟩, rfl, hLtransport false xU y₁U.val hL₁U⟩,
      ⟨⟨incl y₂U.val, hy₂Vfix⟩, rfl, hLtransport true xU y₂U.val hL₂U⟩⟩
  have hlt : χ.toFun F₁V < χ.toFun F₂V := χ.map_rel hprecV
  cases a with
  | none =>
    simp only [ha, Set.mem_empty_iff_false] at hy₁Vfix
  | some r =>
    have hspec := rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha
    have hmem₁ : (incl y₁U.val).val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha := by
      rw [← hUeq', hincl_val]
      exact y₁U.val.val.property
    have hmem₂ : (incl y₂U.val).val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha := by
      rw [← hUeq', hincl_val]
      exact y₂U.val.val.property
    obtain ⟨h1₁, h2₁⟩ := (hspec (incl y₁U.val)).mp hmem₁
    obtain ⟨h1₂, h2₂⟩ := (hspec (incl y₂U.val)).mp hmem₂
    have hself₁att : incl y₁U.val ∈
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F₁V :=
      ⟨⟨incl y₁U.val, hy₁Vfix⟩, rfl, fixedPoint_selfLimit v normal false _ hy₁Vfix⟩
    have hself₁rep : incl y₁U.val ∈
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F₁V :=
      ⟨⟨incl y₁U.val, hy₁Vfix⟩, rfl, fixedPoint_selfLimit v normal true _ hy₁Vfix⟩
    have hself₂att : incl y₂U.val ∈
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F₂V :=
      ⟨⟨incl y₂U.val, hy₂Vfix⟩, rfl, fixedPoint_selfLimit v normal false _ hy₂Vfix⟩
    have hself₂rep : incl y₂U.val ∈
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F₂V :=
      ⟨⟨incl y₂U.val, hy₂Vfix⟩, rfl, fixedPoint_selfLimit v normal true _ hy₂Vfix⟩
    have hr₁ : χ.toFun F₁V = r := by
      apply le_antisymm
      · by_contra h
        rw [not_le] at h
        exact h2₁ F₁V h hself₁att
      · by_contra h
        rw [not_le] at h
        exact h1₁ F₁V h hself₁rep
    have hr₂ : χ.toFun F₂V = r := by
      apply le_antisymm
      · by_contra h
        rw [not_le] at h
        exact h2₂ F₂V h hself₂att
      · by_contra h
        rw [not_le] at h
        exact h1₂ F₂V h hself₂rep
    rw [hr₁, hr₂] at hlt
    exact lt_irrefl r hlt

end

end HodgeAtoms
