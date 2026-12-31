module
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
  stackActionQuotientAtlasMap
/-- A labelled cell compares with a vertical translation by the inverse label at each point. -/
theorem fixedLabelPointComparison {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let t := (stackActionQuotientAtlasMap G F A).left
    ∀ (w : StackActionQuotientLabelledCellWitness G F T e
          (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
          (trivialDmStackGroupAction T F).smul rfl rfl)
      (V : Scheme.{0}) (z : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),

      let a := (t.app ⟨op V⟩).toFunctor.obj z.snd
      let g : z.snd.1.base ⟶ G.X := ((yonedaGrp.map e.hom).app (op z.snd.1.base)).hom
        (sliceExtensionActionGroupPoint F.property.1 F.property.2 V z)
      let m := ((Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app z).val
      ∃ (y : P.1.CoGrothendieck) (j : a.val ≅ y) (_ : ∃ h, j.hom.base = eqToHom h)
        (hy : (P.2.val.functor.obj y).base.base = z.snd.1.base) (τ : y ⟶ y),
        let R := (P.2.val.functor.obj y).base
        ∃ (s : R.base ⟶ R.fiber.E) (hs : s ≫ R.fiber.π = 𝟙 _),
          (P.2.val.functor.map τ).base = verticalBaseAt G R.fiber
            (pointedTorsorTranslation G R.fiber s hs (eqToHom hy ≫ g⁻¹)) ∧
          m ≫ j.hom = j.hom ≫ τ := by
  intro G A P t w V z a g m
  let I := sliceExtensionTotalComparison P.1
  let W := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  refine (atlas_marked_comparison G F A).elim fun d hd => ?_
  let b := z.snd
  let x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck := ⟨V,b⟩
  let y : P.1.CoGrothendieck := ⟨b.1.base,
    (((stackActionQuotient_unit_marked_exists G F A).choose).app ⟨op b.1.base⟩).toFunctor.obj b.1.fiber⟩
  let j : I.obj ((map t).obj x) ≅ y := d.app x
  have hy : (W.obj y).base = b.1.base := Functor.congr_obj P.2.property y
  refine (splitTorus_labelled_cell_at_point F T e V b j (hd x).2).elim fun s h => h.elim fun hs ht => ?_
  refine (ht (g⁻¹)).elim fun τ h => ?_
  have hτ := h.2.1
  have hw := h.2.2
  have hhww := hw w z.fst z.iso rfl
  refine ⟨y,j,(hd x).1,hy,τ,s,hs,?_,?_⟩
  · exact hτ
  · exact hhww
end HodgeAtoms.Stack
