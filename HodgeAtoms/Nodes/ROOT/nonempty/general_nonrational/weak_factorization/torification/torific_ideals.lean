module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.c_torific_ideal_nonzero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_prod_is_integral
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Torific ideals and torific blowing up

This file defines:
- the local character ideal `J_(c,p) ⊆ O_(V,p)` for an algebraic variety `V` over an
  algebraically closed field `K` of characteristic zero with a `G_m`-action, a closed point
  `p ∈ V`, and an integer `c`;
- the `c`-torific ideal `I_c` on a quasi-elementary birational cobordism `B` with a relatively
  affine, locally toric `G_m`-action, selected via `torific_ideal_exists_unique`;
- the character-coverage condition on a finite indexed family `c₁, …, c_μ` for the stabilizer
  actions on the Zariski tangent spaces `T_p B` when `B` is nonsingular;
- the torific ideal `I = I_(c₁) ⋯ I_(c_μ)` (product of `Scheme.IdealSheafData`); and
- the torific blowing up `π : B^tor → B`, the normalized blowup of `B` along `I`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable (K : Type) [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

/-- Local character ideals, `c`-torific ideals, stabilizer tangent-character coverage,
torific ideals, and torific blowups (AKMW, TeX 219-220, 1810-1820, 1856-1873, 2077-2095,
2130-2132). -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals"]
def torificIdeals :=
  -- 1. Local character ideal J_(c,p) ⊆ O_(V,p)
  let localCharacterIdeal :
      ∀ (V : Scheme) (v : V ⟶ 𝐒)
        [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
        [ModObj 𝐆 (Over.mk v)] (p : closedPoints V) (c : ℤ),
        Ideal (V.presheaf.stalk p.val) :=
    fun V v _ _ _ _ _ p c =>
      Ideal.span {f : V.presheaf.stalk p.val |
        letI := ClosedPointAction.action v
        ∀ t (ht : t ∈ MulAction.stabilizer Kˣ p),
          let ht' : (ClosedPointAction.translation v t).hom.left p.val = p.val :=
            (ClosedPointAction.translation_apply v t p).symm.trans (congrArg Subtype.val ht)
          ((eqToHom (congrArg V.presheaf.stalk ht'.symm) ≫
            (ClosedPointAction.translation v t).hom.left.stalkMap p.val) :
            V.presheaf.stalk p.val ⟶ V.presheaf.stalk p.val) f =
            v.stalkMap p.val
              ((letI : Algebra K (𝐒.presheaf.stalk (v p.val)) :=
                StructureSheaf.stalkAlgebra K (v p.val)
                algebraMap K (𝐒.presheaf.stalk (v p.val)) ((t ^ c : Kˣ) : K))) * f}
  -- 2. The c-torific ideal I_c selected by `torific_ideal_exists_unique`
  let cTorificIdeal :
      ∀ (B : Scheme) (b : B ⟶ 𝐒)
        [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
        (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
        [ModObj 𝐆 (Over.mk b)]
        (X₁ X₂ : Scheme) (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
        [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
        [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
        (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
        (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
        (hQE :
          let (_, _, _, _, _, _, _, _, _, _, precedes) :=
            (OrbitLimits.construction b normal).val
          letI := ClosedPointAction.action b
          ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
            ¬ precedes F₁ F₂)
        (Q : Over 𝐒)
        [IsIntegral Q.left] [IsSeparated Q.hom]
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
        (hloc :
          letI : IsIntegral (Over.mk b).left := ‹_›
          letI : IsSeparated (Over.mk b).hom := ‹_›
          letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
          letI : QuasiCompact (Over.mk b).hom := ‹_›
          let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
            (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
              (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
                (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
          let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
          locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
        (c : ℤ),
        B.IdealSheafData :=
    fun B b _ _ _ _ normal _ X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ cob hQE Q _ _ _ _ pi hpi hpi_good hloc c =>
      Classical.choose
        (torific_ideal_exists_unique b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc c).exists
  -- 3. Stabilizer tangent-character coverage predicate for a finite indexed family c : Fin n → ℤ
  let coversTangentCharacters :
      ∀ (B : Scheme) (b : B ⟶ 𝐒)
        [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
        [Smooth b] [ModObj 𝐆 (Over.mk b)]
        (n : ℕ) (c : Fin n → ℤ), Prop :=
    fun B b _ _ _ _ _ _ n c =>
      letI := ClosedPointAction.action b
      ∀ (p : closedPoints B) (χ : MulAction.stabilizer Kˣ p →* Kˣ),
        (∃ v : TauCeti.AlgebraicGeometry.ZariskiTangentSpace B p.val,
          v ≠ 0 ∧
          ∀ (t : MulAction.stabilizer Kˣ p),
            let ht' : (ClosedPointAction.translation b t.val).hom.left p.val = p.val :=
              (ClosedPointAction.translation_apply b t.val p).symm.trans (congrArg Subtype.val t.property)
            let φt : B.presheaf.stalk p.val ⟶ B.presheaf.stalk p.val :=
              eqToHom (congrArg B.presheaf.stalk ht'.symm) ≫
                (ClosedPointAction.translation b t.val).hom.left.stalkMap p.val
            have hlocal : IsLocalHom φt.hom := by
              have hEqToHom : ∀ {R S : CommRingCat} (h : R = S), IsLocalHom (eqToHom h).hom := by
                rintro R _ rfl
                change IsLocalHom (RingHom.id _)
                infer_instance
              have h1 : IsLocalHom (eqToHom (congrArg B.presheaf.stalk ht'.symm)).hom :=
                hEqToHom _
              have h2 : IsLocalHom ((ClosedPointAction.translation b t.val).hom.left.stalkMap p.val).hom :=
                inferInstance
              exact RingHom.isLocalHom_comp _ _
            have hle : IsLocalRing.maximalIdeal (B.presheaf.stalk p.val) ≤
                (IsLocalRing.maximalIdeal (B.presheaf.stalk p.val)).comap φt.hom := by
              intro x hx
              rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
              intro hu
              exact (IsLocalRing.mem_maximalIdeal x).mp hx (hlocal.map_nonunit x hu)
            let cotMap :
                TauCeti.AlgebraicGeometry.ZariskiCotangentSpace B p.val →ₗ[ℤ]
                  TauCeti.AlgebraicGeometry.ZariskiCotangentSpace B p.val :=
              Ideal.mapCotangent
                (IsLocalRing.maximalIdeal (B.presheaf.stalk p.val))
                (IsLocalRing.maximalIdeal (B.presheaf.stalk p.val))
                (RingHom.toIntAlgHom φt.hom) hle
            ∀ ω : TauCeti.AlgebraicGeometry.ZariskiCotangentSpace B p.val,
              v (cotMap ω) =
                IsLocalRing.residue (B.presheaf.stalk p.val)
                  (b.stalkMap p.val
                    ((letI : Algebra K (𝐒.presheaf.stalk (b p.val)) :=
                      StructureSheaf.stalkAlgebra K (b p.val)
                      algebraMap K (𝐒.presheaf.stalk (b p.val)) ((χ t : Kˣ) : K)))) * v ω) →
        ∃ j : Fin n, ∀ t : MulAction.stabilizer Kˣ p, χ t = t.val ^ (c j)
  -- 4 & 5. Torific ideal I = I_(c_1) ⋯ I_(c_n) and normalized blowup π : B^tor → B of I
  let torificData :
      ∀ (B : Scheme) (b : B ⟶ 𝐒)
        [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
        [Smooth b]
        (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
        [ModObj 𝐆 (Over.mk b)]
        (X₁ X₂ : Scheme) (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
        [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
        [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
        (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
        (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
        (hQE :
          let (_, _, _, _, _, _, _, _, _, _, precedes) :=
            (OrbitLimits.construction b normal).val
          letI := ClosedPointAction.action b
          ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
            ¬ precedes F₁ F₂)
        (Q : Over 𝐒)
        [IsIntegral Q.left] [IsSeparated Q.hom]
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
        (hloc :
          letI : IsIntegral (Over.mk b).left := ‹_›
          letI : IsSeparated (Over.mk b).hom := ‹_›
          letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
          letI : QuasiCompact (Over.mk b).hom := ‹_›
          let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
            (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
              (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
                (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
          let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
          locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
        (n : ℕ) (c : Fin n → ℤ)
        (_hc : coversTangentCharacters B b n c),
        B.IdealSheafData × (Σ' Btor : Scheme, Btor ⟶ B) :=
    fun B b _ _ _ _ _ normal _ X₁ X₂ x₁ x₂ _ _ _ _ _ _ _ _ φ hφ cob hQE Q _ _ _ _ pi hpi hpi_good hloc n c _hc =>
      let I : B.IdealSheafData :=
        ∏ j : Fin n, cTorificIdeal B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc (c j)
      letI : IsIntegral I.blowUp :=
        blowup_prod_is_integral B
          (fun j => cTorificIdeal B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc (c j))
          (fun j => c_torific_ideal_nonzero b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc (c j))
      let f := I.blowUp.fromSpecStalk (genericPoint I.blowUp)
      (I, ⟨f.normalization, f.fromNormalization ≫ I.blowUpπ⟩)
  PProd.mk localCharacterIdeal
    (PProd.mk cTorificIdeal
      (PSigma.mk
        (α := ∀ (B : Scheme) (b : B ⟶ 𝐒)
          [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
          [Smooth b] [ModObj 𝐆 (Over.mk b)]
          (n : ℕ) (c : Fin n → ℤ), Prop)
        (β := fun cov =>
        ∀ (B : Scheme) (b : B ⟶ 𝐒)
          [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
          [Smooth b]
          (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
          [ModObj 𝐆 (Over.mk b)]
          (X₁ X₂ : Scheme) (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
          [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
          [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
          (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
          (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
          (hQE :
            let (_, _, _, _, _, _, _, _, _, _, precedes) :=
              (OrbitLimits.construction b normal).val
            letI := ClosedPointAction.action b
            ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
              ¬ precedes F₁ F₂)
          (Q : Over 𝐒)
          [IsIntegral Q.left] [IsSeparated Q.hom]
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
          (hloc :
            letI : IsIntegral (Over.mk b).left := ‹_›
            letI : IsSeparated (Over.mk b).hom := ‹_›
            letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
            letI : QuasiCompact (Over.mk b).hom := ‹_›
            let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
              (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
                (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
                  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
            let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
            locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
          (n : ℕ) (c : Fin n → ℤ)
          (_hc : cov B b n c),
          B.IdealSheafData × (Σ' Btor : Scheme, Btor ⟶ B))
        coversTangentCharacters torificData))

end

end HodgeAtoms
