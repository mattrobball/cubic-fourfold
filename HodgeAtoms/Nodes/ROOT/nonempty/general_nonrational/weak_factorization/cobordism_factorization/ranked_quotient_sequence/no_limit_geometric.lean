module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.def.affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.def.affine_good_quotient_gm.gluing.unique
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.equivariant_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.geometric_quotient_transport

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

section

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

omit [IsAlgClosed K] [CharZero K] in
/-- An affine good quotient for the rank-one split torus is one for the multiplicative group. -/
theorem affineGoodQuotient_multiplicative_of_splitTorus
    (W Q : Over 𝐒) [ModObj 𝐆 W] (q : W ⟶ Q) (hq : γ[𝐆, W] ≫ q = snd 𝐆 W ≫ q)
    (hgood : affineGoodQuotient 𝐆 W Q inferInstance q hq) :
    let act := Mod.scalarRestriction (gmHom).hom.hom W
    ∃ hq' : act.smul ≫ q = snd 𝔾 W ≫ q,
      affineGoodQuotient 𝔾 W Q act q hq' := by
  intro act
  have hIso : IsIso (gmHom) := isIso_gmToSplit K
  have : IsIso (gmHom).hom.hom := inferInstanceAs (IsIso ((Grp.forget (Over 𝐒)).map (gmHom)))
  have h := affineGoodQuotient_of_equivariantIso (G := 𝔾) (G' := 𝐆)
    (W := W) (W' := W) (Q := Q) (asIso (gmHom).hom.hom) (Iso.refl W) (by
      rw [Iso.refl_hom, asIso_hom, tensorHom_id]
      exact Category.comp_id _) q hq hgood
  revert h
  rw [Iso.refl_hom, Category.id_comp]
  exact id

omit [CharZero K] in
/-- A stable open in which no orbit has a limit at one end is its own non-extension locus. -/
theorem representative_top_of_no_limit_in
    {V : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens) [IsIntegral U.toScheme] [QuasiCompact (U.ι ≫ v)]
    (normalU : ∀ x : U.toScheme, IsIntegrallyClosed (U.toScheme.presheaf.stalk x))
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    (e : Bool)
    (hno : ∀ a b : closedPoints V, a.val ∈ U → b.val ∈ U →
      ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 e a b) :
    letI := openAction v U stable
    (OrbitLimits.construction (U.ι ≫ v) normalU).val.2.2.2.2.2.2.2.1 e ⊤ := by
  let := openAction v U stable
  change (OrbitLimits.construction (U.ι ≫ v) normalU).val.2.2.2.2.2.2.1 e =
    {y : closedPoints U.toScheme | y.val ∈ (⊤ : U.toScheme.Opens)}
  ext y
  change ¬Nonempty ((OrbitLimits.construction (U.ι ≫ v) normalU).val.2.2.2.1 e y) ↔ True
  refine iff_true_intro fun h => ?_
  obtain ⟨z, hL, hzU⟩ := (OrbitLimits.orbitLimit_open_iff v normal U normalU stable e y).1 h
  refine hno _ z ?_ hzU hL
  have hy : (closedPointEquiv v ((closedPointEquiv (U.ι ≫ v)).symm y ≫
      (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v))).val = U.ι y.val := by
    rw [closedPointEquiv_val]
    change U.ι (((closedPointEquiv (U.ι ≫ v)).symm y).left (IsLocalRing.closedPoint K)) = _
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  rw [hy]
  exact y.val.property

omit [CharZero K] in
/-- Composing a geometric quotient of a stable open with an isomorphism of the targets that turns
it into an affine good quotient gives a geometric quotient. -/
theorem geometricQuotient_of_comp_iso
    {V : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Y Q : Scheme.{0}} (y : Y ⟶ 𝐒) (x : Q ⟶ 𝐒) [IsIntegral Q] [IsSeparated x]
    [LocallyOfFiniteType x] [QuasiCompact x] (p : Over.mk (U.ι ≫ v) ⟶ Over.mk y)
    (r : Over.mk y ⟶ Over.mk x) [IsIso r] (q : Over.mk (U.ι ≫ v) ⟶ Over.mk x)
    (hpr : p ≫ r = q)
    (hq : (openAction v U stable).smul ≫ q = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ q)
    (hgood : affineGoodQuotient 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk x) (openAction v U stable) q hq)
    (hgeo : (quotients v normal).2.2.1 U stable y p) :
    (quotients v normal).2.2.1 U stable x q := by
  have htr := (quotients_geometric_iff v normal U stable y p).1 hgeo
  obtain ⟨-, -, -, -, -, hquot, hfib, -⟩ := htr
  have : IsIso r.left := inferInstanceAs (IsIso ((Over.forget 𝐒).map r))
  let h : Y ≃ₜ Q := Scheme.homeoOfIso (asIso r.left)
  have happ : ∀ a : U.toScheme, q.left a = h (p.left a) := fun a => by
    subst hpr
    rfl
  rw [quotients_geometric_iff]
  refine ⟨‹_›, ‹_›, ‹_›, ‹_›, hq, ?_, ?_, hgood.2.2⟩
  · have h1 : ⇑q.left = h ∘ p.left := funext happ
    rw [h1]
    exact h.isQuotientMap.comp hquot
  · intro z
    have hz : h.symm z.val ∈ closedPoints Y := by
      rw [mem_closedPoints_iff, ← Set.image_singleton]
      exact h.symm.isClosedMap _ (mem_closedPoints_iff.mp z.2)
    obtain ⟨a, ha, horb⟩ := hfib ⟨h.symm z.val, hz⟩
    have hiff : ∀ b : U.toScheme, q.left b = z.val ↔ p.left b = h.symm z.val := by
      intro b
      rw [happ]
      exact ⟨fun hb => by rw [← hb, h.symm_apply_apply],
        fun hb => by rw [hb, h.apply_symm_apply]⟩
    refine ⟨a, (hiff _).2 ha, ?_⟩
    rw [← horb]
    exact Set.ext fun b => hiff b.val

/-- An affine good quotient of a stable open in which no orbit has a limit at one of the two ends
is a geometric quotient. -/
theorem geometricQuotient_of_affineGoodQuotient_of_no_limit_in
    {V : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens) [IsIntegral U.toScheme]
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q : Scheme.{0}} (x : Q ⟶ 𝐒) [IsSeparated x] (q : Over.mk (U.ι ≫ v) ⟶ Over.mk x)
    (hq : (openAction v U stable).smul ≫ q = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ q)
    (hgood : affineGoodQuotient 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk x) (openAction v U stable) q hq)
    (e : Bool)
    (hno : ∀ a b : closedPoints V, a.val ∈ U → b.val ∈ U →
      ¬(OrbitLimits.construction v normal).val.2.2.2.2.2.1 e a b) :
    (quotients v normal).2.2.1 U stable x q := by
  let actU := openAction v U stable
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian V := ⟨⟩
  have normalU : ∀ y : U.toScheme, IsIntegrallyClosed (U.toScheme.presheaf.stalk y) := by
    intro y
    have := normal (U.ι y)
    exact IsIntegrallyClosed.of_equiv (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have hQ : IsIntegral Q := by
    have : IsIntegral (Over.mk (U.ι ≫ v)).left := inferInstanceAs (IsIntegral U.toScheme)
    exact isIntegral_of_affineGoodQuotient 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk x) q hq hgood
  have : CompactSpace Q := by
    have h1 : CompactSpace U.toScheme :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set V))
    have h2 := isCompact_range (X := U.toScheme) q.left.continuous
    rw [(affineGoodQuotient_surjective 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk x) q
      (congrArg Over.Hom.left hq) hgood).surj.range_eq] at h2
    exact ⟨h2⟩
  have hrep := representative_top_of_no_limit_in v normal U normalU stable e hno
  have hne : ((⊤ : U.toScheme.Opens) : Set U.toScheme).Nonempty :=
    ⟨Classical.arbitrary U.toScheme, trivial⟩
  have hstab : letI := action (U.ι ≫ v)
      ∀ (u : Kˣ) (y : closedPoints U.toScheme), y.val ∈ (⊤ : U.toScheme.Opens) →
        (u • y).val ∈ (⊤ : U.toScheme.Opens) := fun _ _ _ => trivial
  obtain ⟨hqG, hgoodG⟩ := affineGoodQuotient_multiplicative_of_splitTorus
    (Over.mk (U.ι ≫ v)) (Over.mk x) q hq hgood
  have : IsSeparated (Over.mk x).hom := ‹IsSeparated x›
  obtain ⟨Y, y, p, r, hgeo, -, -, hpr, ⟨actT, hp, hpgood, hmod⟩, -⟩ :=
    exists_geometricQuotient_of_no_limit (U.ι ≫ v) normalU (Over.mk x) q hqG hgoodG e hrep hne
      hstab
  have hY : LocallyOfFiniteType y :=
    ((quotients_geometric_iff (U.ι ≫ v) normalU ⊤ hstab y p).1 hgeo).2.2.1
  let α : Over.mk ((⊤ : U.toScheme.Opens).ι ≫ U.ι ≫ v) ≅ Over.mk (U.ι ≫ v) :=
    Over.isoMk (Scheme.topIso U.toScheme) rfl
  let actG := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (U.ι ≫ v))
  obtain ⟨hαinv, hαgood⟩ := affineGoodQuotient_of_equivariantIso
    (G := 𝔾) (G' := 𝔾)
    (Iso.refl _) α (by
      rw [Iso.refl_hom, id_tensorHom]
      exact hmod.smul_hom) q hqG hgoodG
  have hpr' : p ≫ r = α.hom ≫ q := hpr
  have hr : IsIso r := by
    have : LocallyOfFiniteType (Over.mk y).hom := hY
    have : LocallyOfFiniteType (Over.mk ((⊤ : U.toScheme.Opens).ι ≫ U.ι ≫ v)).hom :=
      inferInstanceAs (LocallyOfFiniteType ((⊤ : U.toScheme.Opens).ι ≫ U.ι ≫ v))
    have h1 : actT.smul ≫ p ≫ r =
        snd 𝔾 _ ≫ p ≫ r := by
      rw [hpr']
      exact hαinv
    have h2 : affineGoodQuotient 𝔾 _ (Over.mk x) actT (p ≫ r)
        h1 := by
      revert h1
      rw [hpr']
      exact fun _ => hαgood
    exact isIso_of_affineGoodQuotient_comp K _ (Over.mk y) (Over.mk x) actT p hp hpgood r h1 h2
  have : LocallyOfFiniteType x := by
    have h1 : (inv r).left ≫ y = x := Over.w (inv r)
    rw [← h1]
    have : LocallyOfFiniteType y := hY
    have : IsIso (inv r).left := inferInstanceAs (IsIso ((Over.forget 𝐒).map (inv r)))
    infer_instance
  have htr : (quotients v normal).2.2.1 U stable y (α.inv ≫ p) := by
    refine geometricQuotient_of_equivariantIso (U.ι ≫ v) normalU ⊤ hstab v normal U stable
      α.symm ?_ y p hgeo
    rw [Iso.symm_hom, ← cancel_mono α.hom]
    have h1 : (openAction (U.ι ≫ v) ⊤ hstab).smul ≫ α.hom = 𝐆 ◁ α.hom ≫ actU.smul :=
      (openAction_equivariant (U.ι ≫ v) ⊤ hstab).smul_hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h1,
      whiskerLeft_inv_hom_assoc]
  exact geometricQuotient_of_comp_iso v normal U stable y x (α.inv ≫ p) r q
    (by rw [Category.assoc, hpr', Iso.inv_hom_id_assoc]) hq hgood htr

end

end HodgeAtoms
