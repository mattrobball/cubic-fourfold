module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_cocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.«def».chow.torus_character_line.line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.quotient_elements
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {σ : Type u} [Finite σ]

variable {Tgrp : Grp (Over S)}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "BT" => quotientStackOver T (Over.mk (𝟙 S))
local notation "BG" => quotientSlice T (Over.mk (𝟙 S))
local notation "Ω" => sliceExtensionTotalComparison (quotientSlice T (Over.mk (𝟙 S)))
local notation "A1" => Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)

/-- The associated line for a character of a split torus over `S`, specified by the
rank-one bundle whose total space is the quotient of the affine line by the character action. On
the base of each torsor it is the line bundle glued by the values of the character. -/
@[blueprint "torus_character_line"]
theorem torusCharacterLine_exists (split : Tgrp ≅ splitTorusOver S σ)
    (χ : σ →₀ ℤ) :
    ∃ E : StackFiniteLocallyFreeModule (BT).X,
      (∀ x : (BT).X.toSchPseudofunctor.CoGrothendieck, ∀ t : x.base, (E.pullback x).rank t = 1) ∧
      (∀ y : (sliceExtension BG).CoGrothendieck,
        let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
        ∃ D : CocycleLine
            (P.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom)
            (torsorCocycle P.π ((sliceExtensionTotalComparisonProjection BG).app y) split χ),
          Nonempty ((E.pullback y).obj ≅ D.line.obj)) ∧
      ∃ (act : ModObj (M := T) A1)
        (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) X.val),
        letI := act
        X.val = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A1) ∧
        A.action = (schemeActionPoints Tgrp A1 ⋙ discreteCat.{u, u + 1}).toPseudofunctor' ∧
        (∀ (R : Type u) [CommRing R] (f : Spec (CommRingCat.of R) ⟶ S)
          (g : Over.mk f ⟶ T) (v : Over.mk f ⟶ A1),
          letI : (Spec (CommRingCat.of R)).Over S := ⟨f⟩
          let coord (p : Over.mk f ⟶ A1) : R :=
            (Scheme.ΓSpecIso (CommRingCat.of R)).hom
              (AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩)
          letI : Algebra (ULift.{u} ℤ) R :=
            ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
          let gℤ : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶
              (SplitTorus.groupScheme (ULift.{u} ℤ) σ).X :=
            Over.homMk ((g ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
              (specULiftZIsTerminal.hom_ext _ _)
          let scalar := DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv
            (R := ULift.{u} ℤ) (A := R)
            (gℤ ≫ (SplitTorus.characterGroupSchemeMap (R := ULift.{u} ℤ) χ).hom.hom)
          coord (g • v) = (scalar : R) * coord v) ∧
        let Sec := E.carrier.val.presheaf ⋙ forget AddCommGrpCat
        ∃ e : (stackActionQuotient Tgrp X A).X.toSchPseudofunctor.CoGrothendieckᵒᵖ ≌
            Sec.Elements,
          e.functor ⋙ Functor.Elements.π Sec =
            (Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget Tgrp X A).left).op := by
  obtain ⟨E, hrank, hline, ε, hε, hnat⟩ := exists_characterModule split χ
  let := characterAct split χ
  obtain ⟨X, A, hX, hA, -⟩ := stackActionQuotient_ofScheme Tgrp A1
  refine ⟨E, hrank, hline, characterAct split χ, X, A, hX, hA,
    fun R _ f g v => characterAct_coord_spec split χ R f g v, ?_⟩
  exact exists_quotient_elements_equivalence A1 X A hA _ ε hε hnat

/-- The equivariant line of character `χ` as a finite locally free module on `BT`. -/
def torusCharacterLine (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) :
    StackFiniteLocallyFreeModule (BT).X :=
  characterLineModule split χ

/-- On the base of a torsor, the character line is the line bundle glued by the values of the
character on the differences of the points of the torsor. -/
theorem torusCharacterLine_cocycleLine (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)
    (y : (sliceExtension BG).CoGrothendieck) :
    let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
    ∃ D : CocycleLine
        (P.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom)
        (torsorCocycle P.π ((sliceExtensionTotalComparisonProjection BG).app y) split χ),
      Nonempty (((torusCharacterLine split χ).pullback y).obj ≅ D.line.obj) :=
  characterLineModule_cocycleLine split χ y

end HodgeAtoms.Stack
