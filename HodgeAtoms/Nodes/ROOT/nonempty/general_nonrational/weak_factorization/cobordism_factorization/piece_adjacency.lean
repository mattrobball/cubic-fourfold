module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A limit of a closed point at either end of its orbit is a fixed closed point. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency.0.HodgeAtoms.orbitLimit_fixed"]
theorem orbitLimit_fixed
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] :
    letI := ClosedPointAction.action v
    ∀ (e : Bool) (x y : closedPoints V), (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y →
      y ∈ MulAction.fixedPoints Kˣ (closedPoints V) := by
  let := ClosedPointAction.action v
  intro e x y hL u
  have hzero := (OrbitLimits.construction v normal).property.2.2.2.2.2.1 e u
  have htr := (OrbitLimits.construction v normal).property.2.2.2.2.2.2.2.2.2.2.2.1 e u x
  have gen : ∀ {A : Over 𝐒} (zz : 𝟙_ (Over 𝐒) ⟶ A) (sc : A ⟶ A) (g : A ⟶ Over.mk v),
      zz ≫ sc = zz → sc ≫ g = g ≫ (ClosedPointAction.translation v u).hom →
      (ClosedPointAction.translation v u).hom.left ((zz ≫ g).left (IsLocalRing.closedPoint K)) =
        (zz ≫ g).left (IsLocalRing.closedPoint K) := by
    intro A zz sc g h1 h2
    have h3 : (zz ≫ g) ≫ (ClosedPointAction.translation v u).hom = zz ≫ g := by
      rw [Category.assoc, ← h2, ← Category.assoc, h1]
    have h4 := congrArg (fun k => k.left (IsLocalRing.closedPoint K)) h3
    exact h4
  rw [(OrbitLimits.construction v normal).property.1] at hL
  dsimp only at hL
  obtain ⟨f, rfl⟩ := hL
  apply Subtype.ext
  rw [ClosedPointAction.translation_apply, ClosedPointAction.closedPointEquiv_val]
  exact gen _ _ _ hzero (htr f)

/-- For every compactified-cobordism datum over an algebraically closed field `K` and every
compatible strict ranking `χ` with `m` distinct rank values, the plus part `(B_{a_i})_+` of each
rank-cut piece equals the minus part `(B_{a_{i+1}})_-` of the next piece, for every
`0 ≤ i < m - 1`. Both parts are taken relative to the piece itself, on closed points: a closed
point `x` of `B_{a_i}` lies in `(B_{a_i})_+` when no limit of `x` as `t → ∞` lies in `B_{a_i}`,
and a closed point of `B_{a_{i+1}}` lies in `(B_{a_{i+1}})_-` when no limit of it as `t → 0`
lies in `B_{a_{i+1}}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_adjacency"]
theorem rankCutPiece_adjacent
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
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) :
    let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B D χ
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    ∀ (i : Fin family.1) (h : i.val + 1 < family.1) (x : closedPoints V),
      (x.val ∈ family.2.2 i ∧ ¬∃ y : closedPoints V, y.val ∈ family.2.2 i ∧ L true x y) ↔
        (x.val ∈ family.2.2 ⟨i.val + 1, h⟩ ∧
          ¬∃ y : closedPoints V, y.val ∈ family.2.2 ⟨i.val + 1, h⟩ ∧ L false x y) := by
  let := ClosedPointAction.action v
  intro family L i h x
  let ρ : ↥(MulAction.fixedPoints Kˣ (closedPoints V)) → ℤ :=
    fun y => χ.toFun (ConnectedComponents.mk y)
  have hfix : ∀ (e : Bool) (z y : closedPoints V), L e z y →
      y ∈ MulAction.fixedPoints Kˣ (closedPoints V) := orbitLimit_fixed v normal
  have hself : ∀ (e : Bool) (y : closedPoints V),
      y ∈ MulAction.fixedPoints Kˣ (closedPoints V) → L e y y := fixedPoint_selfLimit v normal
  have huniq : ∀ (e : Bool) (z y w : closedPoints V), L e z y → L e z w → y = w :=
    (OrbitLimits.construction v normal).property.2.2.2.2.2.2.2.2.1
  have hatt : ∀ (F : ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)))
      (z : closedPoints V), z ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F ↔
        ∃ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)),
          ConnectedComponents.mk y = F ∧ L false z y.val := by
    intro F z
    show z ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F ↔
      ∃ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)),
        ConnectedComponents.mk y = F ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 false z y.val
    rw [(OrbitLimits.construction v normal).property.1]
    exact Iff.rfl
  have hrep : ∀ (F : ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)))
      (z : closedPoints V), z ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F ↔
        ∃ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)),
          ConnectedComponents.mk y = F ∧ L true z y.val := by
    intro F z
    show z ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F ↔
      ∃ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)),
        ConnectedComponents.mk y = F ∧ (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true z y.val
    rw [(OrbitLimits.construction v normal).property.1]
    exact Iff.rfl
  -- membership in a rank-cut piece, in terms of the ranks of the limits
  have hmem : ∀ (t : ℤ) (ht : ∃ F, χ.toFun F = t) (z : closedPoints V),
      z.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some t) ht ↔
        (∀ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)), L true z y.val → t ≤ ρ y) ∧
        (∀ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)), L false z y.val → ρ y ≤ t) := by
    intro t ht z
    rw [rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some t) ht z]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · by_contra hlt
        exact h1 _ (not_le.mp hlt) ((hrep _ z).2 ⟨y, rfl, hy⟩)
      · by_contra hlt
        exact h2 _ (not_le.mp hlt) ((hatt _ z).2 ⟨y, rfl, hy⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨fun F hF hz => ?_, fun F hF hz => ?_⟩
      · obtain ⟨y, rfl, hy⟩ := (hrep F z).1 hz
        exact absurd (h1 y hy) (not_le.mpr hF)
      · obtain ⟨y, rfl, hy⟩ := (hatt F z).1 hz
        exact absurd (h2 y hy) (not_le.mpr hF)
  -- a fixed point lies in the piece of rank `t` exactly when its rank is `t`
  have hmemFixed : ∀ (t : ℤ) (ht : ∃ F, χ.toFun F = t)
      (y : ↥(MulAction.fixedPoints Kˣ (closedPoints V))),
      y.val.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some t) ht ↔ ρ y = t := by
    intro t ht y
    rw [hmem]
    constructor
    · rintro ⟨h1, h2⟩
      exact le_antisymm (h2 y (hself false y.val y.2)) (h1 y (hself true y.val y.2))
    · intro hy
      refine ⟨fun y' hy' => ?_, fun y' hy' => ?_⟩
      · obtain rfl : y = y' := Subtype.ext (huniq true _ _ _ (hself true y.val y.2) hy')
        exact hy.ge
      · obtain rfl : y = y' := Subtype.ext (huniq false _ _ _ (hself false y.val y.2) hy')
        exact hy.le
  have hex : ∀ (e : Bool) (t : ℤ) (ht : ∃ F, χ.toFun F = t),
      (∃ y : closedPoints V, y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some t) ht ∧ L e x y) ↔
        ∃ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)), L e x y.val ∧ ρ y = t := by
    intro e t ht
    constructor
    · rintro ⟨y, hy, hL⟩
      have hyf := hfix e x y hL
      exact ⟨⟨y, hyf⟩, hL, (hmemFixed t ht ⟨y, hyf⟩).1 hy⟩
    · rintro ⟨y, hL, hy⟩
      exact ⟨y.val, (hmemFixed t ht y).2 hy, hL⟩
  -- the two pieces and their consecutive ranks
  obtain ⟨r, s, hr, hs, hrs, hnb⟩ := rankCutPieceFamily_adjacent v normal x₁ x₂ φ hφ B D χ i h
  obtain ⟨a, ha, hai, hpi⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ i
  obtain ⟨b, hb, hbi, hpb⟩ := rankCutPieceFamily_at v normal x₁ x₂ φ hφ B D χ ⟨i.val + 1, h⟩
  obtain rfl : a = some r := hai.symm.trans hr
  obtain rfl : b = some s := hbi.symm.trans hs
  have hpi' : family.2.2 i = rankCutPiece v normal x₁ x₂ φ hφ B χ (some r) ha := hpi
  have hpb' : family.2.2 ⟨i.val + 1, h⟩ = rankCutPiece v normal x₁ x₂ φ hφ B χ (some s) hb := hpb
  rw [hpi', hpb', hmem, hmem, hex, hex]
  have key1 : ∀ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)), r < ρ y ↔ s ≤ ρ y :=
    fun y => ⟨fun h1 => not_lt.mp fun h2 => hnb _ ⟨h1, h2⟩, fun h1 => lt_of_lt_of_le hrs h1⟩
  have key2 : ∀ y : ↥(MulAction.fixedPoints Kˣ (closedPoints V)), ρ y ≤ r ↔ ρ y < s :=
    fun y => ⟨fun h1 => lt_of_le_of_lt h1 hrs, fun h1 => not_lt.mp fun h2 => hnb _ ⟨h2, h1⟩⟩
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨fun y hy => (key1 y).1 (lt_of_le_of_ne (h1 y hy) fun he => h3 ⟨y, hy, he.symm⟩),
      fun y hy => ((key2 y).1 (h2 y hy)).le⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    exact absurd he (ne_of_lt ((key2 y).1 (h2 y hy)))
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨fun y hy => ((key1 y).2 (h1 y hy)).le,
      fun y hy => (key2 y).2 (lt_of_le_of_ne (h2 y hy) fun he => h3 ⟨y, hy, he⟩)⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    exact absurd he (ne_of_gt ((key1 y).2 (h1 y hy)))

end

end HodgeAtoms
