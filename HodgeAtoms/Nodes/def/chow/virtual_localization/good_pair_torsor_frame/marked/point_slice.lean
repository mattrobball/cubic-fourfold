module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.atlas_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_at_point
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_point
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.cell_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
  stackActionQuotientAtlasMap sliceExtensionTotalComparison
/-- The inverse of a labelled cell acts by the positive image of the label in any neutral trivialization. -/
theorem fixedLabelAtPointSlice {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let P := stackActionQuotientSlicePresentation G F A
    let q : sliceExtension P.1 ⟶ sliceExtension H := (stackActionQuotientForget G F A).left
    let J := map q ⋙ sliceExtensionTotalComparison H
    let t : (OnBase F).X.toSchPseudofunctor ⟶ sliceExtension P.1 := (stackActionQuotientAtlasMap G F A).left
    ∀ (w : StackActionQuotientLabelledCellWitness G F T e
          (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
          (trivialDmStackGroupAction T F).smul rfl rfl)
      (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩)
      (B : Over S),
      let a : (totalProj P.1).Fiber V := (t.app ⟨op V⟩).toFunctor.obj z.snd
      let u : a ≅ a := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩)).app z
      ∀ (l : (trivialTorsorFunctor G).obj B ≅ J.obj ⟨V,a⟩)
      (_ : ∃ h, l.hom.base.left = eqToHom h),
      let g : z.snd.1.base ⟶ G.X := ((yonedaGrp.map e.hom).app (op z.snd.1.base)).hom
        (sliceExtensionActionGroupPoint F.property.1 F.property.2 V z)
      ∃ p : B = z.snd.1.base, l.hom ≫ J.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension P.1) V).map
        u.inv) ≫ l.inv =
        trivialTorsorRightTranslation G (eqToHom p ≫ g) := by
  dsimp only
  intro w V z B l hl
  refine (fixedLabelPointComparison F T e w V z).elim fun y h => ?_
  refine h.elim fun j h => h.elim fun hj h => h.elim fun hy h => h.elim fun τ h => ?_
  refine h.elim fun s h => h.elim fun hs h => ?_
  exact fixedLabelProjection (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) splitTorusGroupScheme_mul_comm F
    (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))) F.val)
    V _ B l hl y j hj z.snd.1.base hy
    (((yonedaGrp.map e.hom).app (op z.snd.1.base)).hom (sliceExtensionActionGroupPoint F.property.1 F.property.2 V z))
    τ s hs h.1 ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩)).app z) h.2
end HodgeAtoms.Stack
