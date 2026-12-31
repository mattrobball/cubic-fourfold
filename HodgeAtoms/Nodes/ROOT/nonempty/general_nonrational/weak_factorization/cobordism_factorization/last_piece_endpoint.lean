module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The last rank-cut piece recovers the plus end: `(B_+[a_{m-1}])_+ = B_+`.

With `family` the rank-cut family (`m` pieces, ranks `a_0 < ⋯ < a_{m-1}` in increasing
order, `none` = empty fixed locus with `m = 1`), `last` the index `m - 1`,
`L` the infinity-limit relation `lim_{t→∞}` from `OrbitLimits`, and
`B.targetOpen` representing `B_+` (no infinity limit in `V`), the statement
identifies, for every closed point `x` of `V`, membership in `B_+` with
membership in the last piece having no infinity limit inside the piece.
This is the content of "(B_{a_{m-1}})_+ = B_+": the plus locus of `B`,
computed intrinsically in `V`, equals the plus locus of the top piece,
computed with limits landing in the piece (for an invariant open the
intrinsic limits are the `V`-limits landing in the open). The case
`m = 0` never occurs for a ranking (`rankValues` always gives `m ≥ 1`);
the hypothesis `0 < m` is kept explicit. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.last_piece_endpoint"]
theorem lastPieceEndpoint
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (_D : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B) :
    let family := rankCutPieceFamily v normal x₁ x₂ φ hφ B _D χ
    letI := ClosedPointAction.action v
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    ∀ h : 0 < family.1,
      let last : Fin family.1 := ⟨family.1 - 1, by omega⟩
      let piece := family.2.2 last
      ∀ x : closedPoints V,
        (x.val ∈ B.targetOpen ↔ (x.val ∈ piece ∧ ¬ ∃ y : closedPoints V,
          y.val ∈ piece ∧ L true x y)) := by
  intro family
  let _ : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  intro L h last piece x
  -- `B_+` is exactly the locus with no infinity limit.
  have htarget : ∀ z : closedPoints V, z.val ∈ B.targetOpen ↔ ¬ ∃ y, L true z y := by
    intro z
    have hT : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 true B.targetOpen :=
      B.targetOpen_represents_no_limit
    change z.val ∈ B.targetOpen ↔
      ¬ ∃ y, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true z y
    revert hT
    obtain ⟨data, hdata, -⟩ := OrbitLimits.construction v normal
    subst hdata
    intro hT
    have hz := Set.ext_iff.1 hT z
    constructor
    · rintro hmem ⟨y, f, -⟩
      exact (hz.2 hmem) ⟨f⟩
    · intro hno
      refine hz.1 ?_
      rintro ⟨f⟩
      exact hno ⟨_, f, rfl⟩
  -- Infinity limits are fixed points.
  have hlimFixed : ∀ z y : closedPoints V, L true z y →
      y ∈ MulAction.fixedPoints Kˣ (closedPoints V) := by
    intro z y hzy u
    change (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true z y at hzy
    revert hzy
    obtain ⟨data, hdata, -, -, -, -, hzero, -, -, -, -, -, hst, -⟩ :=
      OrbitLimits.construction v normal
    subst hdata
    rintro ⟨f, rfl⟩
    apply Subtype.ext
    rw [ClosedPointAction.translation_apply, ClosedPointAction.closedPointEquiv_val]
    have e : (_ ≫ _) ≫ f.val = _ ≫ f.val := congrArg (· ≫ f.val) (hzero true u)
    rw [Category.assoc, hst true u z f, ← Category.assoc] at e
    exact congrArg (fun q => q.left (IsLocalRing.closedPoint K)) e
  -- The infinity limit of a fixed point is that point.
  have hfixSelf : ∀ y y' : closedPoints V, y ∈ MulAction.fixedPoints Kˣ (closedPoints V) →
      L true y y' → y' = y := by
    intro y y' hy hyy'
    change (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true y y' at hyy'
    let p := (ClosedPointAction.closedPointEquiv v).symm y
    have hpy : ClosedPointAction.closedPointEquiv v p = y := Equiv.apply_symm_apply _ _
    have hG : LocallyOfFiniteType 𝐆.hom :=
      TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
    -- A map from a reduced chart that restricts to the orbit of `y` is constant at `y`.
    have aux : ∀ (A : Over 𝐒) (J : 𝐆 ⟶ A) (g : A ⟶ Over.mk v), IsOpenImmersion J.left →
        DenseRange J.left → IsReduced A.left → LocallyOfFiniteType A.hom →
        J ≫ g = ClosedPointAction.orbit v y →
        g = CartesianMonoidalCategory.toUnit A ≫ p := by
      open scoped CategoryTheory.MonObj in
      intro A J g hJ hd hR hAft hg
      apply Over.OverMorphism.ext
      have hgv : g.left ≫ v = A.hom := g.w
      have : LocallyOfFiniteType (g.left ≫ v) := by
        rw [hgv]
        exact hAft
      apply ext_of_apply_eq v (Set.range J.left)
        (IsOpenImmersion.isOpen_range J.left).isLocallyClosed hd
      · rintro _ ⟨t, rfl⟩ hcl
        have ht : IsClosed ({t} : Set 𝐆.left) := by
          have h := hcl.preimage J.left.continuous
          rwa [← Set.image_singleton, Set.preimage_image_eq _ J.left.injective] at h
        let q := (ClosedPointAction.closedPointEquiv 𝐆.hom).symm ⟨t, ht⟩
        have hq : q.left (IsLocalRing.closedPoint K) = t := by
          rw [← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
        have he : ClosedPointAction.closedPointEquiv v (q ≫ ClosedPointAction.orbit v y) = y := by
          have hb : ClosedPointAction.pointsEquiv.symm (ClosedPointAction.pointsEquiv q) = q :=
            ClosedPointAction.pointsEquiv.symm_apply_apply q
          rw [← hb, ClosedPointAction.orbit_evaluate]
          exact hy _
        have h1 : g.left (J.left t) = y.val := by
          have hh := congrArg Subtype.val he
          change (ClosedPointAction.orbit v y).left (q.left (IsLocalRing.closedPoint K)) =
            y.val at hh
          rw [hq, ← hg] at hh
          exact hh
        have h2 : (CartesianMonoidalCategory.toUnit A ≫ p).left (J.left t) = y.val := by
          have hu : (CartesianMonoidalCategory.toUnit A).left (J.left t) =
              IsLocalRing.closedPoint K := @Subsingleton.elim (PrimeSpectrum K) inferInstance _ _
          have hh := congrArg Subtype.val hpy
          rw [ClosedPointAction.closedPointEquiv_val, ← hu] at hh
          exact hh
        exact h1.trans h2.symm
      · exact g.w.trans (CartesianMonoidalCategory.toUnit A ≫ p).w.symm
    revert hyy'
    obtain ⟨data, hdata, hopen, hdense, -⟩ := OrbitLimits.construction v normal
    subst hdata
    rintro ⟨f, rfl⟩
    have hA : LocallyOfFiniteType (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    have hR : IsReduced (Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of (Polynomial K))))
    have hc := aux _ _ f.val (hopen true) (hdense true) hR hA f.property
    change ClosedPointAction.closedPointEquiv v (_ ≫ f.val) = y
    rw [hc, ← Category.assoc, CartesianMonoidalCategory.toUnit_unique
      (_ ≫ CartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]
    exact hpy
  -- The repelling strata, unfolded.
  have hrep : ∀ (F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)))
      (z : closedPoints V),
      z ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F ↔
        ∃ y : MulAction.fixedPoints Kˣ (closedPoints V),
          ConnectedComponents.mk y = F ∧ L true z y.val := by
    intro F z
    change z ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F ↔
      ∃ y : MulAction.fixedPoints Kˣ (closedPoints V), ConnectedComponents.mk y = F ∧
        (OrbitLimits.construction v normal).val.2.2.2.2.2.1 true z y.val
    obtain ⟨data, hdata, -⟩ := OrbitLimits.construction v normal
    subst hdata
    exact Iff.rfl
  -- The last piece: either the whole of `V` (no fixed points), or the cut at the top rank.
  have hpiece : (MulAction.fixedPoints Kˣ (closedPoints V) = ∅ ∧ piece = ⊤) ∨
      ∃ r : ℤ, (∀ F, χ.toFun F ≤ r) ∧ ∀ z : closedPoints V, z.val ∈ piece ↔
        (∀ F, χ.toFun F < r →
          z ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) ∧
        (∀ F, r < χ.toFun F →
          z ∉ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F) := by
    have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
    have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
    have : IsNoetherian V := ⟨⟩
    have : TopologicalSpace.NoetherianSpace V := inferInstance
    have : TopologicalSpace.NoetherianSpace (closedPoints V) := inferInstance
    have : TopologicalSpace.NoetherianSpace ↥(MulAction.fixedPoints Kˣ (closedPoints V)) :=
      inferInstance
    have : Finite (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))) :=
      TauCeti.finite_connectedComponents_of_noetherianSpace
    have hfin : (Set.range χ.toFun).Finite := Set.finite_range χ.toFun
    have hmax : ∀ (r : ℤ) (p : Σ m : ℕ, Fin m → Option ℤ), p = rankValues χ.toFun hfin →
        ∀ hpos : 0 < p.1, p.2 ⟨p.1 - 1, by omega⟩ = some r → ∀ F, χ.toFun F ≤ r := by
      intro r p hp hpos hr F
      have hne : Nonempty (ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V))) :=
        ⟨F⟩
      simp only [rankValues, hne, ↓reduceDIte] at hp
      subst hp
      have hr' := Option.some.inj hr
      rw [Finset.orderEmbOfFin_last _ hpos] at hr'
      rw [← hr']
      exact Finset.le_max' _ _ (hfin.mem_toFinset.2 ⟨F, rfl⟩)
    have hfam : ∃ (a : Option ℤ) (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
            χ.toFun F = r),
        family.2.1 last = a ∧ piece = rankCutPiece v normal x₁ x₂ φ hφ B χ a ha :=
      ⟨_, _, rfl, rfl⟩
    obtain ⟨a, ha, hav, hpc⟩ := hfam
    cases a with
    | none =>
      refine Or.inl ⟨ha, ?_⟩
      rw [hpc]
      exact rankCutPiece_spec v normal x₁ x₂ φ hφ B χ none ha
    | some r =>
      refine Or.inr ⟨r, hmax r ⟨family.1, family.2.1⟩ rfl h hav, fun z => ?_⟩
      rw [hpc]
      exact rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some r) ha z
  have key1 : ∀ z : closedPoints V, (¬ ∃ y, L true z y) → z.val ∈ piece := by
    intro z hz
    rcases hpiece with ⟨-, hp⟩ | ⟨r, hr, hp⟩
    · rw [hp]; trivial
    · refine (hp z).2 ⟨fun F _ hmem => ?_, fun F hF => absurd hF (not_lt.2 (hr F))⟩
      obtain ⟨y, -, hy⟩ := (hrep F z).1 hmem
      exact hz ⟨_, hy⟩
  have key2 : ∀ z y : closedPoints V, z.val ∈ piece → L true z y → y.val ∈ piece := by
    intro z y hz hzy
    have hyFixed := hlimFixed z y hzy
    rcases hpiece with ⟨hempty, -⟩ | ⟨r, hr, hp⟩
    · rw [hempty] at hyFixed; exact hyFixed.elim
    · have hyr : χ.toFun (ConnectedComponents.mk ⟨y, hyFixed⟩) = r := by
        refine le_antisymm (hr _) (not_lt.1 fun hlt => ((hp z).1 hz).1 _ hlt ?_)
        exact (hrep _ z).2 ⟨⟨y, hyFixed⟩, rfl, hzy⟩
      refine (hp y).2 ⟨fun F hF hmem => ?_, fun F hF => absurd hF (not_lt.2 (hr F))⟩
      obtain ⟨y', hy'F, hy'⟩ := (hrep F y).1 hmem
      have hy'y : y'.val = y := hfixSelf y y'.val hyFixed hy'
      have hy'eq : y' = ⟨y, hyFixed⟩ := Subtype.ext hy'y
      rw [← hy'F, hy'eq, hyr] at hF
      exact lt_irrefl _ hF
  constructor
  · intro hx
    have hno := (htarget x).1 hx
    exact ⟨key1 x hno, fun ⟨y, _, hy⟩ => hno ⟨y, hy⟩⟩
  · rintro ⟨hx, hno⟩
    exact (htarget x).2 fun ⟨y, hy⟩ => hno ⟨y, key2 x y hx hy, hy⟩

end

end HodgeAtoms
