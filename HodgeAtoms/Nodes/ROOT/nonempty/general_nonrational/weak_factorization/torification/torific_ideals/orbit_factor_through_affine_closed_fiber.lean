module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

/-- The orbit of a closed point under a `G_m`-action with an invariant affine good
quotient factors through an affine scheme closed-immersed in the ambient scheme: the
closed fiber of the quotient over the image of the point. -/
@[blueprint "orbit_factor_through_affine_closed_fiber"]
theorem orbit_factor_through_affine_closed_fiber
    {B : Scheme} (b : B ⟶ 𝐒)
    [LocallyOfFiniteType b]
    [ModObj 𝐆 (Over.mk b)]
    (Q : Over 𝐒)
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
    (p : closedPoints B) :
    ∃ (Z : Scheme) (i : Z ⟶ B) (f : 𝐆 ⟶ Over.mk (i ≫ b)),
      IsAffine Z ∧ IsClosedImmersion i ∧
        f ≫ (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) =
          ClosedPointAction.orbit b p := by
  classical
  set gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
    (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
      (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
        (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom with hgm
  set actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b) with hact
  have hpi' : actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi := hpi
  have hpi_good' : affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi' := hpi_good
  have haff : IsAffineHom pi.left := hpi_good'.1
  set x : 𝟙_ (Over 𝐒) ⟶ Over.mk b := (ClosedPointAction.closedPointEquiv b).symm p with hx
  -- The inverse lattice equivalence gives a right inverse of the cocharacter.
  let e0 : Multiplicative (Fin 1 →₀ ℤ) ≃* Multiplicative ℤ :=
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative)
  let psiGrp : TauCeti.SplitTorus.groupScheme K (Fin 1) ⟶
      TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K :=
    TauCeti.DiagonalizableGroup.groupSchemeMap K
      (TauCeti.FGCommGrpCat.ofHom (e0.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom))
  have hpsiGrp : psiGrp ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
        e0.toMonoidHom = 𝟙 _ := by
    rw [TauCeti.SplitTorus.cocharacterGroupSchemeMap_def,
      TauCeti.DiagonalizableGroup.cocharacterGroupSchemeMap_def]
    show TauCeti.DiagonalizableGroup.groupSchemeMap K
        (TauCeti.FGCommGrpCat.ofHom (e0.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom)) ≫
      TauCeti.DiagonalizableGroup.groupSchemeMap K
        (TauCeti.FGCommGrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp e0.toMonoidHom)) =
        𝟙 _
    rw [← TauCeti.DiagonalizableGroup.groupSchemeMap_comp]
    have hid : TauCeti.FGCommGrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp e0.toMonoidHom) ≫
        TauCeti.FGCommGrpCat.ofHom (e0.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom) =
        𝟙 _ := by
      have hcomp : TauCeti.FGCommGrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp e0.toMonoidHom) ≫
          TauCeti.FGCommGrpCat.ofHom (e0.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom) =
          TauCeti.FGCommGrpCat.ofHom
            ((e0.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom).comp
              (MulEquiv.ulift.symm.toMonoidHom.comp e0.toMonoidHom)) := by
        rw [← TauCeti.FGCommGrpCat.ofHom_hom_hom
          (TauCeti.FGCommGrpCat.ofHom (MulEquiv.ulift.symm.toMonoidHom.comp e0.toMonoidHom) ≫
            TauCeti.FGCommGrpCat.ofHom (e0.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom))]
      rw [hcomp, ← TauCeti.FGCommGrpCat.ofHom_hom_hom (𝟙 _)]
      apply congrArg TauCeti.FGCommGrpCat.ofHom
      ext a <;> simp
    rw [hid, TauCeti.DiagonalizableGroup.groupSchemeMap_id]
  let psi : 𝐆 ⟶ 𝐆ₘ := psiGrp.hom.hom
  have hpsi : psi ≫ gmToSplit = 𝟙 𝐆 := by
    have h := congrArg (fun f => f.hom.hom) hpsiGrp
    show psiGrp.hom.hom ≫
      (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
        e0.toMonoidHom).hom.hom = 𝟙 𝐆
    simpa using h
  -- The orbit is constant along the quotient fibers.
  have hkey : ClosedPointAction.orbit b p ≫ pi = (toUnit 𝐆 ≫ x) ≫ pi := by
    have hs : actB.smul = (CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomLeft gmToSplit (Over.mk b)) ≫ γ[𝐆, Over.mk b] :=
      CategoryTheory.Mod.scalarRestriction_smul gmToSplit (Over.mk b)
    have ht : CartesianMonoidalCategory.lift psi (toUnit 𝐆 ≫ x) ≫ actB.smul =
        ClosedPointAction.orbit b p := by
      calc CartesianMonoidalCategory.lift psi (toUnit 𝐆 ≫ x) ≫ actB.smul
          = CartesianMonoidalCategory.lift psi (toUnit 𝐆 ≫ x) ≫
            ((CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionHomLeft gmToSplit (Over.mk b)) ≫ γ[𝐆, Over.mk b]) := by rw [hs]
        _ = CartesianMonoidalCategory.lift (psi ≫ gmToSplit) (toUnit 𝐆 ≫ x) ≫
            γ[𝐆, Over.mk b] := by
          rw [← Category.assoc,
            CategoryTheory.MonoidalCategory.selfLeftAction_actionHomLeft,
            CartesianMonoidalCategory.lift_whiskerRight]
        _ = (psi ≫ gmToSplit) • (toUnit 𝐆 ≫ x) := (CategoryTheory.Hom.smul_def _ _ _).symm
        _ = TauCeti.orbitMap 𝐆 x := by
          rw [← TauCeti.comp_orbitMap, hpsi, Category.id_comp]
        _ = ClosedPointAction.orbit b p := (ClosedPointAction.orbit_def b p).symm
    calc ClosedPointAction.orbit b p ≫ pi
        = (CartesianMonoidalCategory.lift psi (toUnit 𝐆 ≫ x) ≫ actB.smul) ≫ pi := by
          rw [ht]
      _ = CartesianMonoidalCategory.lift psi (toUnit 𝐆 ≫ x) ≫
          (snd 𝐆ₘ (Over.mk b) ≫ pi) := by rw [Category.assoc, hpi']
      _ = (toUnit 𝐆 ≫ x) ≫ pi := by
          rw [← Category.assoc, CartesianMonoidalCategory.lift_snd]
  have htoUnit : (toUnit 𝐆).left = 𝐆.hom := by
    have h := Over.w (toUnit 𝐆)
    simpa using h
  have hliftcond : (ClosedPointAction.orbit b p).left ≫ pi.left =
      𝐆.hom ≫ (x ≫ pi).left := by
    have h := congrArg Over.Hom.left hkey
    rw [Over.comp_left, Over.comp_left, Over.comp_left, htoUnit] at h
    exact h
  refine ⟨pullback pi.left (x ≫ pi).left, pullback.fst pi.left (x ≫ pi).left,
    Over.homMk (pullback.lift (ClosedPointAction.orbit b p).left 𝐆.hom hliftcond) ?_,
    ?_, ?_, ?_⟩
  · change (pullback.lift (ClosedPointAction.orbit b p).left 𝐆.hom hliftcond) ≫
        (pullback.fst pi.left (x ≫ pi).left ≫ b) = 𝐆.hom
    rw [← Category.assoc, pullback.lift_fst]
    exact (ClosedPointAction.orbit b p).w
  · haveI : IsAffineHom pi.left := haff
    haveI : IsAffine (𝟙_ (Over 𝐒)).left := inferInstanceAs (IsAffine 𝐒)
    infer_instance
  · haveI : IsClosedImmersion (x ≫ pi).left := TauCeti.isClosedImmersion_section (x ≫ pi)
    infer_instance
  · apply Over.OverMorphism.ext
    show ((pullback.lift (ClosedPointAction.orbit b p).left 𝐆.hom hliftcond) ≫
      pullback.fst pi.left (x ≫ pi).left) = (ClosedPointAction.orbit b p).left
    exact pullback.lift_fst _ _ _

end

end HodgeAtoms
