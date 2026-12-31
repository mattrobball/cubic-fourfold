module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-! # The line of a character over a classified torsor -/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The values of a finite locally free module at isomorphic test objects over the same scheme are
isomorphic. -/
private theorem stackFiniteLocallyFree_pullback_iso_of_fiber {Z : StackInGroupoids.{u}}
    (E : StackFiniteLocallyFreeModule Z) {X : Scheme.{u}}
    {z z₀ : Z.toSchPseudofunctor.obj ⟨op X⟩} (φ : z ≅ z₀) :
    Nonempty ((E.pullback ⟨X, z⟩).obj ≅ (E.pullback ⟨X, z₀⟩).obj) := by
  let f : (⟨X, z⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨X, z₀⟩ :=
    ⟨𝟙 X, φ.hom ≫ (Z.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app z₀⟩
  exact ⟨(ObjectProperty.ι _).mapIso ((stackFiniteLocallyFree_trans E f).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackId X).app (E.pullback ⟨X, z₀⟩))⟩

variable {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "BG" => quotientSlice (Grp.X Tgrp) (Over.mk (𝟙 S))

/-- Over a scheme with a map to the classifying stack given by a torsor `P`, the character line is
the line bundle glued by the values of the character on the differences of the points of `P`. -/
theorem torusCharacterLine_classified (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    {B : Over S} (P : QuotientStackObj T (Over.mk (𝟙 S)) B)
    (z : (quotientStackOver T (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩)
    (hz : Nonempty (z ≅
      (show (quotientStackOver T (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P))) :
    ∃ (b : B.left ≅ B.left) (_ : b.hom = 𝟙 B.left)
      (D : CocycleLine (P.π.left ≫ b.hom) (torsorCocycle P.π b split χ)),
      Nonempty (((torusCharacterLine split χ).pullback ⟨B.left, z⟩).obj ≅ D.line.obj) := by
  obtain ⟨φ⟩ := hz
  let y₀ : (sliceExtension BG).CoGrothendieck := ⟨B.left, SliceExtension.mk B.hom P⟩
  obtain ⟨D, ⟨e⟩⟩ := torusCharacterLine_cocycleLine split χ y₀
  obtain ⟨e'⟩ := stackFiniteLocallyFree_pullback_iso_of_fiber (torusCharacterLine split χ) φ
  exact ⟨(sliceExtensionTotalComparisonProjection BG).app y₀, rfl, D, ⟨e' ≪≫ e⟩⟩

end HodgeAtoms.Stack
