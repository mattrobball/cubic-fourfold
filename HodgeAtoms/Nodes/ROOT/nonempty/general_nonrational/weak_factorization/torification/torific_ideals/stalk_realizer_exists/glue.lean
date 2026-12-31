module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_realizer_exists.restriction

/-!
# Gluing the weight ideals over the affine opens of the quotient

Over the preimage of an affine open of an invariant affine quotient morphism, the ideal
spanned by the weight-`c` functions is an ideal sheaf; these agree on overlaps by the
restriction theorem, so they glue to an ideal sheaf on the whole scheme.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- Weight functions are unchanged when the action instance is transported along an
equality of the underlying over schemes. -/
theorem IsWeightFunction.of_heq {X Y : Over 𝐒} [actX : ModObj 𝐆 X] [actY : ModObj 𝐆 Y]
    (e : X = Y) (hact : HEq actX actY) (c : ℤ) {a : Γ(X.left, ⊤)} :
    @IsWeightFunction K _ X (Mod.scalarRestriction (gmHom).hom.hom X) c a ↔
    @IsWeightFunction K _ Y (Mod.scalarRestriction (gmHom).hom.hom Y) c
      ((congrArg Over.left e) ▸ a) := by
  cases e
  cases hact
  exact Iff.rfl

/-- Equivariance of a morphism is unchanged when the source action instance is
transported along an equality of the underlying over schemes. -/
theorem isModHom_of_heq {X Y Z : Over 𝐒} [actX : ModObj 𝐆 X] [actY : ModObj 𝐆 Y]
    [actZ : ModObj 𝐆 Z] (e : X = Y) (hact : HEq actX actY) (f : X ⟶ Z) (f' : Y ⟶ Z)
    (hf : eqToHom e.symm ≫ f = f') (h : IsModHom 𝐆 f') : IsModHom 𝐆 f := by
  cases e
  cases hact
  rw [← hf] at h
  simpa using h

variable {B : Scheme} (b : B ⟶ Spec (CommRingCat.of K)) [IsIntegral B] [IsSeparated b]
  [LocallyOfFiniteType b] [QuasiCompact b]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk b)]
variable {Q : Over (Spec (CommRingCat.of K))} [IsIntegral Q.left] [IsSeparated Q.hom]
  [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]

/-- The weight-`c` ideals over the preimages of the affine opens of the quotient glue to
an ideal sheaf on `B` restricting to each of them. -/
theorem exists_comap_eq_span_weight (pi : Over.mk b ⟶ Q)
    (hp : γ[𝐆, Over.mk b] ≫ pi = snd 𝐆 (Over.mk b) ≫ pi)
    (hpi_aff : IsAffineHom pi.left) (hpi_surj : Function.Surjective pi.left)
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    (actT : ∀ T : Q.left.affineOpens,
      ModObj 𝐆 (Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b)))
    (hactT : ∀ T : Q.left.affineOpens, letI := actT T
      IsModHom 𝐆 (Over.homMk (pi.left ⁻¹ᵁ T.val).ι rfl :
        Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b) ⟶ Over.mk b))
    (c : ℤ) :
    ∃ J : B.IdealSheafData, ∀ T : Q.left.affineOpens,
      letI := actT T
      J.comap (pi.left ⁻¹ᵁ T.val).ι = Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {a : Γ((pi.left ⁻¹ᵁ T.val).toScheme, ⊤) |
          @IsWeightFunction K _ (Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b))
            (Mod.scalarRestriction (gmHom).hom.hom _) c a}) := by
  classical
  haveI : IsIntegral (Over.mk b).left := inferInstanceAs (IsIntegral B)
  have hempty_eq : ∀ {X : Scheme} [IsEmpty X] (I J : X.IdealSheafData), I = J := by
    intro X _ I J
    apply Scheme.IdealSheafData.ext
    funext U
    have hUb : U.val = ⊥ := by
      ext x
      exact ⟨fun _ => (IsEmpty.false x).elim, fun hx => by simp at hx⟩
    have hsub : Subsingleton Γ(X, U.val) := by
      rw [hUb]
      infer_instance
    exact Subsingleton.elim _ _
  have hOTaff : ∀ T : Q.left.affineOpens, IsAffineOpen (pi.left ⁻¹ᵁ T.val) :=
    fun T => hpi_aff.isAffine_preimage _ T.property
  have hnonempty : ∀ T : Q.left.affineOpens, (T.val : Set Q.left).Nonempty →
      Nonempty (pi.left ⁻¹ᵁ T.val).toScheme := by
    intro T ⟨q0, hq0⟩
    obtain ⟨x, rfl⟩ := hpi_surj q0
    exact ⟨⟨x, hq0⟩⟩
  have hinf : ∀ T T' : Q.left.affineOpens, IsAffineOpen (T.val ⊓ T'.val) := by
    intro T T'
    haveI : IsAffineHom (pullback.diagonal Q.hom) := by infer_instance
    exact (isAffineHom_diagonal_iff (f := Q.hom)).mp inferInstance ⊤ (isAffineOpen_top _)
      T.val le_top T'.val le_top T.property T'.property
  let IT : ∀ T : Q.left.affineOpens, (pi.left ⁻¹ᵁ T.val).toScheme.IdealSheafData :=
    fun T => letI := actT T
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {a : Γ((pi.left ⁻¹ᵁ T.val).toScheme, ⊤) |
          @IsWeightFunction K _ (Over.mk ((pi.left ⁻¹ᵁ T.val).ι ≫ b))
            (Mod.scalarRestriction (gmHom).hom.hom _) c a})
  have hhom : ∀ {U V : B.Opens} (h : U ≤ V), B.homOfLE h ≫ V.ι = U.ι :=
    fun h => IsOpenImmersion.lift_fac _ _ _
  -- compatibility of the local ideals on overlaps
  have hcompat : ∀ (T T' : {T : Q.left.affineOpens // (T.val : Set Q.left).Nonempty})
      {W : Scheme} (a : W ⟶ (pi.left ⁻¹ᵁ T.1.val).toScheme)
      (a' : W ⟶ (pi.left ⁻¹ᵁ T'.1.val).toScheme),
      a ≫ (pi.left ⁻¹ᵁ T.1.val).ι = a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι →
      (IT T.1).comap a = (IT T'.1).comap a' := by
    intro T T'
    set TI : Q.left.affineOpens := ⟨T.1.val ⊓ T'.1.val, hinf T.1 T'.1⟩ with hTIdef
    have hle : (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)) ≤ (pi.left ⁻¹ᵁ T.1.val) := fun _ hx => hx.1
    have hle' : (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)) ≤ (pi.left ⁻¹ᵁ T'.1.val) := fun _ hx => hx.2
    intro W a a' hab
    have hrange : Set.range ⇑(a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) ⊆ Set.range ⇑(pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι := by
      rintro _ ⟨w, rfl⟩
      have hmem : (a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) w ∈ (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)) := by
        have h1 : (a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) w ∈ (pi.left ⁻¹ᵁ T.1.val) := (a w).property
        have h2 : (a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) w ∈ (pi.left ⁻¹ᵁ T'.1.val) := by
          have h3 : (a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) w = (a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) w := by rw [hab]
          rw [h3]
          exact (a' w).property
        exact ⟨h1, h2⟩
      exact ⟨⟨(a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) w, hmem⟩, rfl⟩
    have hrange' : Set.range ⇑(a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) ⊆ Set.range ⇑(pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι := by
      rintro _ ⟨w, rfl⟩
      have hmem : (a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) w ∈ (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)) := by
        have h1 : (a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) w ∈ (pi.left ⁻¹ᵁ T'.1.val) := (a' w).property
        have h2 : (a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) w ∈ (pi.left ⁻¹ᵁ T.1.val) := by
          have h3 : (a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) w = (a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) w := by rw [hab]
          rw [h3]
          exact (a w).property
        exact ⟨h2, h1⟩
      exact ⟨⟨(a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) w, hmem⟩, rfl⟩
    let fc : W ⟶ (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme := IsOpenImmersion.lift (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι (a ≫ (pi.left ⁻¹ᵁ T.1.val).ι) hrange
    have hfc : fc ≫ (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι = a ≫ (pi.left ⁻¹ᵁ T.1.val).ι := IsOpenImmersion.lift_fac _ _ _
    have ha : a = fc ≫ B.homOfLE hle := by
      apply (cancel_mono (pi.left ⁻¹ᵁ T.1.val).ι).mp
      rw [Category.assoc, hhom hle, hfc]
    let fc' : W ⟶ (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme := IsOpenImmersion.lift (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι (a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) hrange'
    have hfc' : fc' ≫ (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι = a' ≫ (pi.left ⁻¹ᵁ T'.1.val).ι := IsOpenImmersion.lift_fac _ _ _
    have ha' : a' = fc' ≫ B.homOfLE hle' := by
      apply (cancel_mono (pi.left ⁻¹ᵁ T'.1.val).ι).mp
      rw [Category.assoc, hhom hle', hfc']
    have hfc_eq : fc = fc' := by
      apply (cancel_mono (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι).mp
      rw [hfc, hfc', hab]
    by_cases hOIne : ((T.1.val ⊓ T'.1.val : Q.left.Opens) : Set Q.left).Nonempty
    · -- the overlap is nonempty: the main case
      haveI : Nonempty (pi.left ⁻¹ᵁ T.1.val).toScheme := hnonempty T.1 T.2
      haveI : Nonempty (pi.left ⁻¹ᵁ T'.1.val).toScheme := hnonempty T'.1 T'.2
      haveI : Nonempty (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme := hnonempty TI hOIne
      haveI : IsAffine (pi.left ⁻¹ᵁ T.1.val).toScheme := hOTaff T.1
      haveI : IsAffine (pi.left ⁻¹ᵁ T'.1.val).toScheme := hOTaff T'.1
      haveI : IsAffine (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme := hOTaff TI
      haveI : IsIntegral (pi.left ⁻¹ᵁ T.1.val).toScheme := isIntegral_of_isOpenImmersion (pi.left ⁻¹ᵁ T.1.val).ι
      haveI : IsIntegral (pi.left ⁻¹ᵁ T'.1.val).toScheme := isIntegral_of_isOpenImmersion (pi.left ⁻¹ᵁ T'.1.val).ι
      haveI : IsIntegral (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme := isIntegral_of_isOpenImmersion (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι
      haveI : IsSeparated ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) := IsSeparated.comp_iff.2 inferInstance
      haveI : IsSeparated ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) := IsSeparated.comp_iff.2 inferInstance
      haveI : IsSeparated ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) := IsSeparated.comp_iff.2 inferInstance
      haveI : QuasiCompact ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) := inferInstance
      haveI : QuasiCompact ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) := inferInstance
      haveI : QuasiCompact ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) := inferInstance
      letI := actT T.1
      letI := actT T'.1
      letI := actT TI
      -- transported action instances on the overlap, for the two inclusions
      have eT : (B.homOfLE hle) ≫ ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) = (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b := by
        rw [← Category.assoc, hhom hle]
      have eObjT : Over.mk ((B.homOfLE hle) ≫ ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)) = Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) :=
        congrArg Over.mk eT
      letI actOI : ModObj 𝐆 (Over.mk ((B.homOfLE hle) ≫ ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b))) :=
        cast (congrArg (ModObj 𝐆) eObjT).symm (actT TI)
      have hactOI : HEq actOI (actT TI) := by
        show HEq (cast (congrArg (ModObj 𝐆) eObjT).symm (actT TI)) (actT TI)
        exact cast_heq _ _
      have eT' : (B.homOfLE hle') ≫ ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) = (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b := by
        rw [← Category.assoc, hhom hle']
      have eObjT' : Over.mk ((B.homOfLE hle') ≫ ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)) = Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) :=
        congrArg Over.mk eT'
      letI actOI' : ModObj 𝐆 (Over.mk ((B.homOfLE hle') ≫ ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b))) :=
        cast (congrArg (ModObj 𝐆) eObjT').symm (actT TI)
      have hactOI' : HEq actOI' (actT TI) := by
        show HEq (cast (congrArg (ModObj 𝐆) eObjT').symm (actT TI)) (actT TI)
        exact cast_heq _ _
      -- equivariance of the inclusion `OI ⟶ OT`
      have hi_incl : IsModHom 𝐆 (Over.homMk (B.homOfLE hle) rfl :
          Over.mk ((B.homOfLE hle) ≫ ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)) ⟶ Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)) := by
        have hf'eq : eqToHom eObjT.symm ≫ (Over.homMk (B.homOfLE hle) rfl :
            Over.mk ((B.homOfLE hle) ≫ ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)) ⟶ Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b))
            = (Over.homMk (B.homOfLE hle) eT :
              Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)) := by
          ext
          simp only [Over.comp_left, Over.homMk_left]
          have hl : (eqToHom eObjT.symm).left = 𝟙 (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme := by simp
          simp only [hl]
          exact Category.id_comp _
        refine isModHom_of_heq eObjT hactOI _ _ hf'eq ?_
        refine ⟨?_⟩
        apply (cancel_mono (Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
          Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b)).mp
        have hff : (Over.homMk (B.homOfLE hle) eT :
            Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b))
            ≫ (Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b)
            = (Over.homMk (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι rfl : Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk b) := by
          ext
          simp only [Over.comp_left, Over.homMk_left]
          exact hhom hle
        have hfacI := (hactT TI).1
        have hfacT := (hactT T.1).1
        calc γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b)]
              ≫ (Over.homMk (B.homOfLE hle) eT :
                Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b))
              ≫ (Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b)
            = γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b)]
              ≫ (Over.homMk (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι rfl : Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk b) := by
              rw [hff]
          _ = (𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι rfl : Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk b))
              ≫ γ[𝐆, Over.mk b] := hfacI
          _ = (𝐆 ◁ (Over.homMk (B.homOfLE hle) eT :
                Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)))
              ≫ γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)]
              ≫ (Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b) := by
              simp only [← hff, whiskerLeft_comp, Category.assoc]
              simp only [← MonoidalCategory.selfLeftAction_actionHomRight, ← hfacT]
      -- equivariance of the inclusion `OI ⟶ OT'`
      have hi_incl' : IsModHom 𝐆 (Over.homMk (B.homOfLE hle') rfl :
          Over.mk ((B.homOfLE hle') ≫ ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)) ⟶ Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)) := by
        have hf'eq : eqToHom eObjT'.symm ≫ (Over.homMk (B.homOfLE hle') rfl :
            Over.mk ((B.homOfLE hle') ≫ ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)) ⟶ Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b))
            = (Over.homMk (B.homOfLE hle') eT' :
              Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)) := by
          ext
          simp only [Over.comp_left, Over.homMk_left]
          have hl : (eqToHom eObjT'.symm).left = 𝟙 (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme := by simp
          simp only [hl]
          exact Category.id_comp _
        refine isModHom_of_heq eObjT' hactOI' _ _ hf'eq ?_
        refine ⟨?_⟩
        apply (cancel_mono (Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
          Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b)).mp
        have hff : (Over.homMk (B.homOfLE hle') eT' :
            Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b))
            ≫ (Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b)
            = (Over.homMk (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι rfl : Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk b) := by
          ext
          simp only [Over.comp_left, Over.homMk_left]
          exact hhom hle'
        have hfacI := (hactT TI).1
        have hfacT' := (hactT T'.1).1
        calc γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b)]
              ≫ (Over.homMk (B.homOfLE hle') eT' :
                Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b))
              ≫ (Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b)
            = γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b)]
              ≫ (Over.homMk (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι rfl : Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk b) := by
              rw [hff]
          _ = (𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι rfl : Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk b))
              ≫ γ[𝐆, Over.mk b] := hfacI
          _ = (𝐆 ◁ (Over.homMk (B.homOfLE hle') eT' :
                Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b) ⟶ Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)))
              ≫ γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)]
              ≫ (Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b) := by
              simp only [← hff, whiskerLeft_comp, Category.assoc]
              simp only [← MonoidalCategory.selfLeftAction_actionHomRight, ← hfacT']
      -- invariance of the restricted quotient maps
      have hpT : γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)]
          ≫ ((Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
              Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi)
          = snd 𝐆 (Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b))
            ≫ ((Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
              Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi) := by
        have hfacT := (hactT T.1).1
        calc γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)]
              ≫ ((Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi)
            = ((𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b))
              ≫ γ[𝐆, Over.mk b]) ≫ pi := by
              rw [← Category.assoc, hfacT, MonoidalCategory.selfLeftAction_actionHomRight]
          _ = (𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b))
              ≫ (γ[𝐆, Over.mk b] ≫ pi) := Category.assoc _ _ _
          _ = (𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b))
              ≫ (snd 𝐆 (Over.mk b) ≫ pi) := by rw [hp]
          _ = snd 𝐆 (Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b))
              ≫ ((Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi) := by
              simp only [← Category.assoc, whiskerLeft_snd]
      have hpT' : γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)]
          ≫ ((Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
              Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi)
          = snd 𝐆 (Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b))
            ≫ ((Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
              Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi) := by
        have hfacT' := (hactT T'.1).1
        calc γ[𝐆, Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)]
              ≫ ((Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi)
            = ((𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b))
              ≫ γ[𝐆, Over.mk b]) ≫ pi := by
              rw [← Category.assoc, hfacT', MonoidalCategory.selfLeftAction_actionHomRight]
          _ = (𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b))
              ≫ (γ[𝐆, Over.mk b] ≫ pi) := Category.assoc _ _ _
          _ = (𝐆 ◁ (Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b))
              ≫ (snd 𝐆 (Over.mk b) ≫ pi) := by rw [hp]
          _ = snd 𝐆 (Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b))
              ≫ ((Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl :
                Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi) := by
              simp only [← Category.assoc, whiskerLeft_snd]
      -- the range of the inclusion is the preimage of the other affine open
      have hT : Set.range (B.homOfLE hle)
          = ((Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi).left
            ⁻¹' (T'.1.val : Set Q.left) := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          have hx : (pi.left ⁻¹ᵁ T.1.val).ι ((B.homOfLE hle) y) = (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι y := by
            rw [← Scheme.Hom.comp_apply, hhom hle]
          show pi.left ((pi.left ⁻¹ᵁ T.1.val).ι ((B.homOfLE hle) y)) ∈ T'.1.val
          rw [hx]
          exact y.property.2
        · intro hx
          refine ⟨⟨(pi.left ⁻¹ᵁ T.1.val).ι x, ⟨x.property, hx⟩⟩, ?_⟩
          apply Subtype.ext
          show (pi.left ⁻¹ᵁ T.1.val).ι ((B.homOfLE hle) ⟨(pi.left ⁻¹ᵁ T.1.val).ι x, ⟨x.property, hx⟩⟩) = (pi.left ⁻¹ᵁ T.1.val).ι x
          calc (pi.left ⁻¹ᵁ T.1.val).ι ((B.homOfLE hle) ⟨(pi.left ⁻¹ᵁ T.1.val).ι x, ⟨x.property, hx⟩⟩)
              = ((B.homOfLE hle) ≫ (pi.left ⁻¹ᵁ T.1.val).ι) ⟨(pi.left ⁻¹ᵁ T.1.val).ι x, ⟨x.property, hx⟩⟩ := rfl
            _ = (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ⟨(pi.left ⁻¹ᵁ T.1.val).ι x, ⟨x.property, hx⟩⟩ := by
                rw [hhom hle]
            _ = (pi.left ⁻¹ᵁ T.1.val).ι x := rfl
      have hT' : Set.range (B.homOfLE hle')
          = ((Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi).left
            ⁻¹' (T.1.val : Set Q.left) := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          have hx : (pi.left ⁻¹ᵁ T'.1.val).ι ((B.homOfLE hle') y) = (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι y := by
            rw [← Scheme.Hom.comp_apply, hhom hle']
          show pi.left ((pi.left ⁻¹ᵁ T'.1.val).ι ((B.homOfLE hle') y)) ∈ T.1.val
          rw [hx]
          exact y.property.1
        · intro hx
          refine ⟨⟨(pi.left ⁻¹ᵁ T'.1.val).ι x, ⟨hx, x.property⟩⟩, ?_⟩
          apply Subtype.ext
          show (pi.left ⁻¹ᵁ T'.1.val).ι ((B.homOfLE hle') ⟨(pi.left ⁻¹ᵁ T'.1.val).ι x, ⟨hx, x.property⟩⟩) = (pi.left ⁻¹ᵁ T'.1.val).ι x
          calc (pi.left ⁻¹ᵁ T'.1.val).ι ((B.homOfLE hle') ⟨(pi.left ⁻¹ᵁ T'.1.val).ι x, ⟨hx, x.property⟩⟩)
              = ((B.homOfLE hle') ≫ (pi.left ⁻¹ᵁ T'.1.val).ι) ⟨(pi.left ⁻¹ᵁ T'.1.val).ι x, ⟨hx, x.property⟩⟩ := rfl
            _ = (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ⟨(pi.left ⁻¹ᵁ T'.1.val).ι x, ⟨hx, x.property⟩⟩ := by
                rw [hhom hle']
            _ = (pi.left ⁻¹ᵁ T'.1.val).ι x := rfl
      -- normality of the stalks on the two opens
      have hnormalOT : ∀ x : (pi.left ⁻¹ᵁ T.1.val).toScheme,
          IsIntegrallyClosed ((pi.left ⁻¹ᵁ T.1.val).toScheme.presheaf.stalk x) := by
        intro x
        have h1 : IsIntegrallyClosed
            ((Over.mk b).left.presheaf.stalk ((pi.left ⁻¹ᵁ T.1.val).ι x)) := normal _
        exact IsIntegrallyClosed.of_equiv
          (asIso ((pi.left ⁻¹ᵁ T.1.val).ι.stalkMap x)).commRingCatIsoToRingEquiv
      have hnormalOT' : ∀ x : (pi.left ⁻¹ᵁ T'.1.val).toScheme,
          IsIntegrallyClosed ((pi.left ⁻¹ᵁ T'.1.val).toScheme.presheaf.stalk x) := by
        intro x
        have h1 : IsIntegrallyClosed
            ((Over.mk b).left.presheaf.stalk ((pi.left ⁻¹ᵁ T'.1.val).ι x)) := normal _
        exact IsIntegrallyClosed.of_equiv
          (asIso ((pi.left ⁻¹ᵁ T'.1.val).ι.stalkMap x)).commRingCatIsoToRingEquiv
      -- restriction of the weight spans to the overlap
      have hrestrict := map_span_weight_eq ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) (B.homOfLE hle) hi_incl hnormalOT
        Q ((Over.homMk (pi.left ⁻¹ᵁ T.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi) hpT
        (T'.1.val : Set Q.left) hT c
      have hrestrict' := map_span_weight_eq ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) (B.homOfLE hle') hi_incl'
        hnormalOT' Q ((Over.homMk (pi.left ⁻¹ᵁ T'.1.val).ι rfl : Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b) ⟶ Over.mk b) ≫ pi)
        hpT' (T.1.val : Set Q.left) hT' c
      -- the transported span agrees with the span for the intersection instance
      have hspanOI : Ideal.span {a : Γ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme, ⊤) |
            @IsWeightFunction K _ (Over.mk ((B.homOfLE hle) ≫ ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)))
              (Mod.scalarRestriction (gmHom).hom.hom _) c a}
          = Ideal.span {a : Γ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme, ⊤) |
            @IsWeightFunction K _ (Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b))
              (Mod.scalarRestriction (gmHom).hom.hom _) c a} := by
        congr 1
        ext a
        exact IsWeightFunction.of_heq eObjT hactOI c
      have hspanOI' : Ideal.span {a : Γ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme, ⊤) |
            @IsWeightFunction K _ (Over.mk ((B.homOfLE hle') ≫ ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)))
              (Mod.scalarRestriction (gmHom).hom.hom _) c a}
          = Ideal.span {a : Γ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme, ⊤) |
            @IsWeightFunction K _ (Over.mk ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).ι ≫ b))
              (Mod.scalarRestriction (gmHom).hom.hom _) c a} := by
        congr 1
        ext a
        exact IsWeightFunction.of_heq eObjT' hactOI' c
      have hTIeq : IT TI = Scheme.IdealSheafData.ofIdealTop
          (Ideal.span {a : Γ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme, ⊤) |
            @IsWeightFunction K _ (Over.mk ((B.homOfLE hle) ≫ ((pi.left ⁻¹ᵁ T.1.val).ι ≫ b)))
              (Mod.scalarRestriction (gmHom).hom.hom _) c a}) :=
        congrArg Scheme.IdealSheafData.ofIdealTop hspanOI.symm
      have hTIeq' : IT TI = Scheme.IdealSheafData.ofIdealTop
          (Ideal.span {a : Γ((pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme, ⊤) |
            @IsWeightFunction K _ (Over.mk ((B.homOfLE hle') ≫ ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b)))
              (Mod.scalarRestriction (gmHom).hom.hom _) c a}) :=
        congrArg Scheme.IdealSheafData.ofIdealTop hspanOI'.symm
      have hIT' : IT T'.1 = Scheme.IdealSheafData.ofIdealTop
          (Ideal.span {a : Γ((pi.left ⁻¹ᵁ T'.1.val).toScheme, ⊤) |
            @IsWeightFunction K _ (Over.mk ((pi.left ⁻¹ᵁ T'.1.val).ι ≫ b))
              (Mod.scalarRestriction (gmHom).hom.hom _) c a}) := rfl
      calc (IT T.1).comap a = ((IT T.1).comap (B.homOfLE hle)).comap fc := by
            rw [ha, Scheme.IdealSheafData.comap_comp]
        _ = (IT TI).comap fc := by
            rw [hTIeq]
            congr 1
            show (Scheme.IdealSheafData.ofIdealTop _).comap (B.homOfLE hle)
              = Scheme.IdealSheafData.ofIdealTop _
            rw [Scheme.IdealSheafData.comap_ofIdealTop, hrestrict]
        _ = (IT TI).comap fc' := by rw [hfc_eq]
        _ = ((IT T'.1).comap (B.homOfLE hle')).comap fc' := by
            rw [hTIeq', hIT', Scheme.IdealSheafData.comap_ofIdealTop,
              Scheme.IdealSheafData.comap_ofIdealTop,
              Scheme.IdealSheafData.comap_ofIdealTop, hrestrict']
        _ = (IT T'.1).comap a' := by
            rw [ha', Scheme.IdealSheafData.comap_comp]
    · haveI : IsEmpty (pi.left ⁻¹ᵁ (T.1.val ⊓ T'.1.val)).toScheme :=
        ⟨fun x => hOIne ⟨pi.left x.val, x.property⟩⟩
      haveI : IsEmpty W := ⟨fun w => IsEmpty.false (fc w)⟩
      exact hempty_eq _ _
  -- the preimages of the nonempty affine opens cover `B`
  have hU : ⨆ T : {T : Q.left.affineOpens // (T.val : Set Q.left).Nonempty},
      pi.left ⁻¹ᵁ T.1.val = ⊤ := by
    have hcover : (⨆ T : {T : Q.left.affineOpens // (T.val : Set Q.left).Nonempty},
        T.1.val) = ⊤ := by
      apply le_antisymm le_top
      rw [← iSup_affineOpens_eq_top Q.left]
      apply iSup_le
      intro T
      by_cases hT : (T.val : Set Q.left).Nonempty
      · exact le_iSup (fun T : {T : Q.left.affineOpens //
          (T.val : Set Q.left).Nonempty} => T.1.val) ⟨T, hT⟩
      · have hTb : T.val = ⊥ := by
          ext x
          exact ⟨fun hx => (hT ⟨x, hx⟩).elim, fun hx => by simp at hx⟩
        rw [hTb]
        exact bot_le
    rw [← Scheme.Hom.preimage_iSup, hcover]
    ext x
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  let ITsub : ∀ T : {T : Q.left.affineOpens // (T.val : Set Q.left).Nonempty},
      (pi.left ⁻¹ᵁ T.1.val).toScheme.IdealSheafData := fun T => IT T.1
  refine ⟨Scheme.IdealSheafData.glue _ ITsub hcompat hU, fun T => ?_⟩
  by_cases hTne : (T.val : Set Q.left).Nonempty
  · exact Scheme.IdealSheafData.comap_glue _ ITsub hcompat hU ⟨T, hTne⟩
  · haveI : IsEmpty (pi.left ⁻¹ᵁ T.val).toScheme :=
      ⟨fun x => hTne ⟨pi.left x.val, x.property⟩⟩
    exact hempty_eq _ _

end HodgeAtoms
