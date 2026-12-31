module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-! # The labelled translations at the marked atlas points -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The labelled cell translates every atlas point of the quotient by the trivial action of the
split torus, with the point written as the image of the point of the stack. -/
@[blueprint "HodgeAtoms.splitTorus_labelled_cell_translation_marked"]
theorem splitTorus_labelled_cell_translation_marked {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) :
    ∃ d : Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left ⋙ sliceExtensionTotalComparison (stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).1 ≅
        sliceExtensionTotalComparison F.val ⋙ Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose,
      (∀ z, (∃ h, (d.hom.app z).base = eqToHom h) ∧ ∃ h, (d.inv.app z).base = eqToHom h) ∧
      ∀ (V : Scheme.{u}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩),
        ∃ (s : ((stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.val.functor.obj ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1)).base.base ⟶ ((stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.val.functor.obj ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1)).base.fiber.E)
          (hs : s ≫ ((stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.val.functor.obj ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1)).base.fiber.π = 𝟙 _),
        ∀ g : (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (op b.1.base),
        ∃ τ : ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1) ⟶ ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1), τ.base = 𝟙 b.1.base ∧
          ((stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.val.functor.map τ).base =
            verticalBaseAt (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) ((stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.val.functor.obj ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1)).base.fiber
              (pointedTorsorTranslation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) ((stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.val.functor.obj ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1)).base.fiber s hs
                (eqToHom (Functor.congr_obj (stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.property ((Pseudofunctor.CoGrothendieck.map (stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).choose).obj b.1)) ≫ (show b.1.base ⟶ (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X from g))) ∧
          ∀ (w : StackActionQuotientLabelledCellWitness (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F T e
              (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
              (trivialDmStackGroupAction T F).smul rfl rfl)
            (a) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
              ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b),
            (((yonedaGrp.map e.hom).app (op b.1.base)).hom
              (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩))⁻¹ = g →
            ((Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app
              ⟨a, b, i⟩).val ≫ (d.hom.app ⟨V, b⟩) = (d.hom.app ⟨V, b⟩) ≫ τ :=
  splitTorus_labelled_cell_translation F T e

end HodgeAtoms
