module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.Concepts.AkmwBalancedTorificIdeal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.end_blow_up
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.end_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.leaf1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideal_normalized_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ)

/-- Let `B` be a nonsingular quasi-elementary birational cobordism over `ℂ` with a relatively
affine, locally toric `G_m`-action and good quotient `q : B ⟶ Q`, and let `c₀` cover all
stabilizer characters on all tangent spaces. Some finite enlargement `c` of `c₀` has sum zero.
For the resulting balanced torific product `I` with normalized blow-up `π : B^tor ⟶ B`, the
invariant local generators of `I` define a coherent ideal `J` on `Q` with `J · O_B = I`. The
natural maps `s_± : W_± ⟶ Q` from the geometric sign quotients exist and are unique. The action
lifts to `B^tor` so that `π` is equivariant, with a cobordism structure whose sign loci are
`π⁻¹(B_±)`; and for every such lift, the unique induced maps `f_± : (B^tor)_±/G_m ⟶ W_±` are the
normalized blow-ups of the ideals `J · O_(W_±)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent"]
theorem balancedCanonicalDescent
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    [Smooth b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE : quasiElementary b normal)
    (Q : Over 𝐒)
    [AlgebraicGeometry.IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      letI : AlgebraicGeometry.IsIntegral (Over.mk b).left := ‹_›
      letI : IsSeparated (Over.mk b).hom := ‹_›
      letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      letI : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction ℂ (Over.mk b) actB Q pi hpi hpi_good)
    (m : ℕ) (c₀ : Fin m → ℤ)
    (_hc₀ : (torificIdeals ℂ).2.2.1 B b m c₀) :
    ∃ (ν : ℕ) (e : Fin m ↪ Fin ν) (c : Fin ν → ℤ)
      (hc : (torificIdeals ℂ).2.2.1 B b ν c),
      (∀ j, c (e j) = c₀ j) ∧
      let data := (torificIdeals ℂ).2.2.2 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good
        hloc ν c hc
      let I : B.IdealSheafData := data.1
      let Btor : Scheme := data.2.1
      let π : Btor ⟶ B := data.2.2
      let bt : Btor ⟶ 𝐒 := π ≫ b
      let q : B ⟶ Q.left := pi.left
      have hq : IsAffineHom q := hpi_good.1
      let preimage : Q.left.affineOpens → B.affineOpens :=
        fun U => ⟨q ⁻¹ᵁ U.1, U.2.preimage q⟩
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      let invariantInclusion :=
        (invariantFunctions (G := 𝐆ₘ) (Q := Q.left) b Q.hom actB pi hpi).2.2.1
      let invariantGenerators : ∀ U : Q.left.affineOpens, Set Γ(B, q ⁻¹ᵁ U.1) := fun U =>
        {s | s ∈ I.ideal (preimage U) ∧ s ∈ Set.range (invariantInclusion.hom.app (.op U.1))}
      akmwBalancedTorificIdeal
        ((torificIdeals ℂ).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc)
        ν c I ∧
      (∀ U : Q.left.affineOpens, I.ideal (preimage U) = Ideal.span (invariantGenerators U)) ∧
      ∃ J : Q.left.IdealSheafData,
        (∀ U : Q.left.affineOpens,
          J.ideal U = Ideal.span {g : Γ(Q.left, U.1) | q.app U.1 g ∈ invariantGenerators U}) ∧
        SheafOfModules.IsCoherent J.toModules ∧
        J.comap q = I ∧
        ∃ (sminus : cob.Qminus ⟶ Q.left) (splus : cob.Qplus ⟶ Q.left),
          (∀ s : cob.Qminus ⟶ Q.left,
            cob.piMinus.left ≫ s = cob.sourceOpen.ι ≫ q ↔ s = sminus) ∧
          (∀ s : cob.Qplus ⟶ Q.left,
            cob.piPlus.left ≫ s = cob.targetOpen.ι ≫ q ↔ s = splus) ∧
          (∃ (_hInt : AlgebraicGeometry.IsIntegral Btor) (_hSep : IsSeparated bt)
            (_hLft : LocallyOfFiniteType bt) (_hQc : QuasiCompact bt)
            (normalTor : ∀ x : Btor, IsIntegrallyClosed (Btor.presheaf.stalk x))
            (actTor : ModObj 𝐆 (Over.mk bt)),
            letI := actTor
            IsModHom 𝐆 (Over.homMk π rfl : Over.mk bt ⟶ Over.mk b) ∧
            ∃ (X₁t X₂t : Scheme) (x₁t : X₁t ⟶ 𝐒) (x₂t : X₂t ⟶ 𝐒)
              (_ : AlgebraicGeometry.IsIntegral X₁t) (_ : IsSeparated x₁t)
              (_ : LocallyOfFiniteType x₁t) (_ : QuasiCompact x₁t)
              (_ : AlgebraicGeometry.IsIntegral X₂t) (_ : IsSeparated x₂t)
              (_ : LocallyOfFiniteType x₂t) (_ : QuasiCompact x₂t)
              (φt : X₁t.PartialIso X₂t) (hφt : φt.IsOver x₁t x₂t)
              (cobT : BirationalCobordism bt normalTor x₁t x₂t φt hφt),
              cobT.sourceOpen = π ⁻¹ᵁ cob.sourceOpen ∧
              cobT.targetOpen = π ⁻¹ᵁ cob.targetOpen) ∧
          ∀ (_hInt : AlgebraicGeometry.IsIntegral Btor) (_hSep : IsSeparated bt)
            (_hLft : LocallyOfFiniteType bt) (_hQc : QuasiCompact bt)
            (normalTor : ∀ x : Btor, IsIntegrallyClosed (Btor.presheaf.stalk x))
            (actTor : ModObj 𝐆 (Over.mk bt)),
            letI := actTor
            IsModHom 𝐆 (Over.homMk π rfl : Over.mk bt ⟶ Over.mk b) →
            ∀ (X₁t X₂t : Scheme) (x₁t : X₁t ⟶ 𝐒) (x₂t : X₂t ⟶ 𝐒)
              (_ : AlgebraicGeometry.IsIntegral X₁t) (_ : IsSeparated x₁t)
              (_ : LocallyOfFiniteType x₁t) (_ : QuasiCompact x₁t)
              (_ : AlgebraicGeometry.IsIntegral X₂t) (_ : IsSeparated x₂t)
              (_ : LocallyOfFiniteType x₂t) (_ : QuasiCompact x₂t)
              (φt : X₁t.PartialIso X₂t) (hφt : φt.IsOver x₁t x₂t)
              (cobT : BirationalCobordism bt normalTor x₁t x₂t φt hφt)
              (hsource : cobT.sourceOpen = π ⁻¹ᵁ cob.sourceOpen)
              (htarget : cobT.targetOpen = π ⁻¹ᵁ cob.targetOpen),
              ∃ (fminus : cobT.Qminus ⟶ cob.Qminus) (fplus : cobT.Qplus ⟶ cob.Qplus),
                (∀ f : cobT.Qminus ⟶ cob.Qminus,
                  cobT.piMinus.left ≫ f =
                      Btor.homOfLE hsource.le ≫ (π ∣_ cob.sourceOpen) ≫ cob.piMinus.left ↔
                    f = fminus) ∧
                (∀ f : cobT.Qplus ⟶ cob.Qplus,
                  cobT.piPlus.left ≫ f =
                      Btor.homOfLE htarget.le ≫ (π ∣_ cob.targetOpen) ≫ cob.piPlus.left ↔
                    f = fplus) ∧
                IsNormalizedBlowUp (J.comap sminus) fminus ∧
                  IsNormalizedBlowUp (J.comap splus) fplus := by
  let c : Fin (m + 1) → ℤ := Fin.lastCases (-(∑ j, c₀ j)) c₀
  have hleaf := balancedCanonicalDescent_leaf1 b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good
    hloc m c₀ _hc₀
  refine hleaf.elim fun hc h0 => ?_
  have hnbl := torificIdeals_blowup b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
    (m + 1) c hc
  have hbal := (akmwBalancedTorificIdeal_iff _ (m + 1) c _).mpr ⟨hnbl.1, h0.1⟩
  have hdesc := balancedTorificIdeal_descends b normal x₁ x₂ φ hφ cob hQE
    Q pi hpi hpi_good hloc (m + 1) c hc _ hbal
  have hs₁ := exists_end_morphism_to_goodQuotient b normal Q pi hpi hpi_good false
    cob.sourceOpen_represents_no_limit cob.sourceOpen_nonempty cob.sourceOpen_invariant cob.qminus
    cob.piMinus cob.geometricMinus
  have hs₂ := exists_end_morphism_to_goodQuotient b normal Q pi hpi hpi_good true
    cob.targetOpen_represents_no_limit cob.targetOpen_nonempty cob.targetOpen_invariant cob.qplus
    cob.piPlus cob.geometricPlus
  have htor := torificIdealNormalizedBlowup b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good
    hloc (m + 1) c hc
  refine hdesc.elim fun hgen hJ => hJ.elim fun J hJ _ => ?_
  refine hs₁.elim fun sminus hsminus => hs₂.elim fun splus hsplus => ?_
  refine ⟨m + 1, ⟨Fin.castSucc, Fin.castSucc_injective m⟩, c, hc,
    fun j => Fin.lastCases_castSucc (motive := fun _ => ℤ) j, hbal, hgen, J, hJ.1, hJ.2.2.1,
    hJ.2.2.2, sminus, splus, hsminus, hsplus, ?_, ?_⟩
  · refine htor.elim fun i₁ h => h.elim fun i₂ h => h.elim fun i₃ h => h.elim fun i₄ h => ?_
    refine h.elim fun nT h => h.elim fun aT h => ?_
    refine ⟨i₁, i₂, i₃, i₄, nT, aT, h.1, ?_⟩
    refine h.2.2.elim fun X₁t h => h.elim fun X₂t h => h.elim fun x₁t h => h.elim fun x₂t h => ?_
    refine ⟨X₁t, X₂t, x₁t, x₂t, ?_⟩
    refine h.elim fun j₁ h => h.elim fun j₂ h => h.elim fun j₃ h => h.elim fun j₄ h => ?_
    refine h.elim fun j₅ h => h.elim fun j₆ h => h.elim fun j₇ h => h.elim fun j₈ h => ?_
    refine ⟨j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈, ?_⟩
    exact h.elim fun φt h => h.elim fun hφt h => h.elim fun cobT h => ⟨φt, hφt, cobT, h.1, h.2.1⟩
  · have hf : IsNormalizedBlowUp (J.comap pi.left) _ := Eq.mpr (congrArg
      (fun I => IsNormalizedBlowUp I _) hJ.2.2.2) hnbl.2
    exact hf.exists_end_morphisms b normal x₁ x₂ φ hφ cob Q pi hpi hpi_good J sminus splus
      ((hsminus sminus).2 rfl) ((hsplus splus).2 rfl)

end HodgeAtoms
