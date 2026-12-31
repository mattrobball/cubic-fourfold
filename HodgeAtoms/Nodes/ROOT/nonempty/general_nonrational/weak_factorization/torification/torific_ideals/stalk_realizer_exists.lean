module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Hironaka.Scheme.Modules.IdealSheaf
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_realizer_exists.glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_realizer_exists.equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_realizer_exists.stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.semi_invariant_generators

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

/-- On a quasi-elementary birational cobordism `B` with a relatively affine, locally toric
`G_m`-action, some `G_m`-equivariant ideal sheaf realizes the local character ideals of weight
`c` at every closed point outside the union `F*` of nonclosed orbits. (Coherence is obtained
afterwards from `torificWeightIdeal`.) -/
@[blueprint "torific_stalk_realizer_exists"]
theorem torificStalkRealizerExists
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (_cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (_hQE :
      let (_, _, _, _, _, _, _, _, _, _, precedes) :=
        (OrbitLimits.construction b normal).val
      letI := ClosedPointAction.action b
      ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
        ¬ precedes F₁ F₂)
    (Q : Over 𝐒)
    [AlgebraicGeometry.IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (_hloc :
      letI : AlgebraicGeometry.IsIntegral (Over.mk b).left := ‹_›
      letI : IsSeparated (Over.mk b).hom := ‹_›
      letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      letI : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
    (c : ℤ) :
    let Fstar : Set B :=
      ⋃ (q : closedPoints B)
        (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
        Set.range (ClosedPointAction.orbit b q).left
    ∃ J : B.IdealSheafData,
      J.comap (γ[𝐆, Over.mk b]).left = J.comap (snd 𝐆 (Over.mk b)).left ∧
      ∀ p : closedPoints B, p.val ∉ Fstar →
        (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal J) p.val = torificStalkCharacterIdeal b p c := by
  classical
  intro Fstar
  have hinv : γ[𝐆, Over.mk b] ≫ pi = snd 𝐆 (Over.mk b) ≫ pi :=
    invariant_of_gmToSplit pi hpi
  have hactT : ∀ T : Q.left.affineOpens,
      letI := ClosedPointAction.openAction b (pi.left ⁻¹ᵁ T.val)
        (stable_preimage_of_invariant b Q pi hinv T.val)
      IsModHom 𝐆 (Over.homMk (pi.left ⁻¹ᵁ T.val).ι rfl :
        Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b) ⟶ Over.mk b) :=
    fun T => ClosedPointAction.openAction_equivariant b _ _
  obtain ⟨J, hJ⟩ := exists_comap_eq_span_weight b pi hinv hpi_good.1 hpi_good.2.1.surj normal
    (fun T => ClosedPointAction.openAction b (pi.left ⁻¹ᵁ T.val)
      (stable_preimage_of_invariant b Q pi hinv T.val)) hactT c
  refine ⟨J, equivariant_of_comap_eq_span_weight b pi hpi_good.1 _ hactT c hJ,
    fun p hp => ?_⟩
  -- the orbit of `p` is closed, else `p` would lie in `Fstar`
  have horbit : IsClosed (Set.range (ClosedPointAction.orbit b p).left) := by
    by_contra hnc
    exact hp (Set.mem_iUnion₂.mpr ⟨p, hnc, mem_range_orbit b p⟩)
  -- an affine open of the quotient containing the image of `p`
  obtain ⟨T, hT, hpT, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (pi.left p.val))
  let U : B.Opens := pi.left ⁻¹ᵁ T
  have hU : IsAffine U.toScheme := hpi_good.1.isAffine_preimage T hT
  let actU : ModObj 𝐆 (Over.mk (U.ι ≫ b)) :=
    ClosedPointAction.openAction b U (stable_preimage_of_invariant b Q pi hinv T)
  exact stalkIdeal_eq_of_comap_eq_span_weight b normal U.ι (hactT ⟨T, hT⟩) c (hJ ⟨T, hT⟩)
    ⟨p.val, hpT⟩ p.property horbit

end

end HodgeAtoms
