module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_torifying_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.Concepts.AkmwToroidalGmAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_cobordism.of_torific_product

/-!
# The torific blow-up of a quasi-elementary cobordism

AKMW, *Torification and factorization of birational maps*, arXiv:math/9904135v4,
Proposition `prop:torifying` with its setup (TeX 2077-2087) and Corollary
`Cor:quotient-toroidal` (TeX 2245-2252).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ)

/-- Let `B` be a nonsingular quasi-elementary birational cobordism over `ℂ` with a relatively
affine, locally toric `G_m`-action, let `c₁, …, c_n` represent all stabilizer characters on all
tangent spaces, let `I` be the product of the `c_j`-torific ideals and `π : B^tor ⟶ B` the
normalized blow-up of `I`. Then the action lifts to `B^tor`, which is a quasi-elementary
cobordism whose negative and positive loci are the inverse images of `B₋` and `B₊`. The open
`U = B^tor ∖ D`, for `D` the total transform of `Supp I`, is a toroidal embedding on which
`G_m` acts toroidally. The images of `U ∩ B^tor_±` in the geometric quotients are toroidal
embeddings, and the induced birational map of quotients is tightly toroidal. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideal_normalized_blowup"]
theorem torificIdealNormalizedBlowup
    {B : Scheme} (b : B ⟶ 𝐒)
    [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    [Smooth b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE : quasiElementary b normal)
    (Q : Over 𝐒)
    [IsIntegral Q.left] [IsSeparated Q.hom]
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
      letI : IsIntegral (Over.mk b).left := ‹_›
      letI : IsSeparated (Over.mk b).hom := ‹_›
      letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      letI : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction ℂ (Over.mk b) actB Q pi hpi hpi_good)
    (n : ℕ) (c : Fin n → ℤ)
    (hc : (torificIdeals ℂ).2.2.1 B b n c) :
    let data := (torificIdeals ℂ).2.2.2 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good
      hloc n c hc
    let I : B.IdealSheafData := data.1
    let Btor : Scheme := data.2.1
    let π : Btor ⟶ B := data.2.2
    let bt : Btor ⟶ 𝐒 := π ≫ b
    let Utor : Btor.Opens := canonicalTorifyingOpen I π
    let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
      (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
        (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
    ∃ (_hInt : IsIntegral Btor) (_hSep : IsSeparated bt)
      (_hLft : LocallyOfFiniteType bt) (_hQc : QuasiCompact bt)
      (normalTor : ∀ x : Btor, IsIntegrallyClosed (Btor.presheaf.stalk x))
      (actTor : ModObj 𝐆 (Over.mk bt)),
      letI := actTor
      IsModHom 𝐆 (Over.homMk π rfl : Over.mk bt ⟶ Over.mk b) ∧
      quasiElementary bt normalTor ∧
      ∃ (X₁t X₂t : Scheme) (x₁t : X₁t ⟶ 𝐒) (x₂t : X₂t ⟶ 𝐒)
        (_ : IsIntegral X₁t) (_ : IsSeparated x₁t)
        (_ : LocallyOfFiniteType x₁t) (_ : QuasiCompact x₁t)
        (_ : IsIntegral X₂t) (_ : IsSeparated x₂t)
        (_ : LocallyOfFiniteType x₂t) (_ : QuasiCompact x₂t)
        (φt : X₁t.PartialIso X₂t) (hφt : φt.IsOver x₁t x₂t)
        (cobT : BirationalCobordism bt normalTor x₁t x₂t φt hφt),
        cobT.sourceOpen = π ⁻¹ᵁ cob.sourceOpen ∧
        cobT.targetOpen = π ⁻¹ᵁ cob.targetOpen ∧
        (∃ (Qt : Over 𝐒) (_ : IsIntegral Qt.left) (_ : IsSeparated Qt.hom)
          (_ : LocallyOfFiniteType Qt.hom) (_ : QuasiCompact Qt.hom)
          (pit : Over.mk bt ⟶ Qt)
          (hpit :
            let actT : ModObj 𝐆ₘ (Over.mk bt) := Mod.scalarRestriction gmToSplit (Over.mk bt)
            actT.smul ≫ pit = snd 𝐆ₘ (Over.mk bt) ≫ pit)
          (hgoodt :
            let actT : ModObj 𝐆ₘ (Over.mk bt) := Mod.scalarRestriction gmToSplit (Over.mk bt)
            affineGoodQuotient 𝐆ₘ (Over.mk bt) Qt actT pit hpit),
          letI : IsIntegral (Over.mk bt).left := ‹IsIntegral Btor›
          letI : IsSeparated (Over.mk bt).hom := ‹IsSeparated bt›
          letI : LocallyOfFiniteType (Over.mk bt).hom := ‹LocallyOfFiniteType bt›
          letI : QuasiCompact (Over.mk bt).hom := ‹QuasiCompact bt›
          akmwToroidalGmAction (Over.mk bt) Utor
            (Mod.scalarRestriction gmToSplit (Over.mk bt)) Qt pit hpit hgoodt) ∧
        ∃ (hUminus : IsOpen (cobT.piMinus.left '' {x : cobT.sourceOpen.toScheme | x.val ∈ Utor}))
          (hUplus : IsOpen (cobT.piPlus.left '' {x : cobT.targetOpen.toScheme | x.val ∈ Utor})),
          letI : IsIntegral (Over.mk cobT.qminus).left := cobT.geometricMinus.1
          letI : IsSeparated (Over.mk cobT.qminus).hom := cobT.geometricMinus.2.1
          letI : LocallyOfFiniteType (Over.mk cobT.qminus).hom := cobT.geometricMinus.2.2.1
          letI : QuasiCompact (Over.mk cobT.qminus).hom := cobT.geometricMinus.2.2.2.1
          letI : IsIntegral (Over.mk cobT.qplus).left := cobT.geometricPlus.1
          letI : IsSeparated (Over.mk cobT.qplus).hom := cobT.geometricPlus.2.1
          letI : LocallyOfFiniteType (Over.mk cobT.qplus).hom := cobT.geometricPlus.2.2.1
          letI : QuasiCompact (Over.mk cobT.qplus).hom := cobT.geometricPlus.2.2.2.1
          let Uminus : (Over.mk cobT.qminus).left.Opens := ⟨_, hUminus⟩
          let Uplus : (Over.mk cobT.qplus).left.Opens := ⟨_, hUplus⟩
          let overlap := (quotients bt normalTor).2.2.2 cobT.sourceOpen cobT.targetOpen
            cobT.sourceOpen_nonempty cobT.targetOpen_nonempty
            cobT.sourceOpen_invariant cobT.targetOpen_invariant
            cobT.qminus cobT.qplus cobT.piMinus cobT.piPlus
            cobT.geometricMinus cobT.geometricPlus
            cobT.overlapOpenMinus cobT.overlapOpenPlus cobT.theta cobT.theta_compatible
          IsToroidalEmbedding (Over.mk cobT.qminus) Uminus ∧
            IsToroidalEmbedding (Over.mk cobT.qplus) Uplus ∧
            IsTightlyToroidalBirationalMap (W₁ := Over.mk cobT.qminus)
              (W₂ := Over.mk cobT.qplus) Uminus Uplus overlap.1.toRationalMap :=
  have h := torificIdeals_blowup b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc n c hc
  h.2.exists_toroidal_birationalCobordism_of_prod b normal cob Q pi hpi hpi_good n c hc _
    (fun j => torificIdeals_character_ideal b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
      (c j))
    h.1 _

end HodgeAtoms
