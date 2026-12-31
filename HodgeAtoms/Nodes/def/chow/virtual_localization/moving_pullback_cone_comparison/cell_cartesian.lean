module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian.bijective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian.factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian.torsor_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian.translation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_conjugation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_point
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Every arrow between two atlas points of the quotient by the trivial action of the split torus
is uniquely the translation by a point of the torus followed by the image of an arrow of the
stack. Here `t` lists the translations, by labels in bijection with the points of the torus. -/
theorem existsUnique_translation_comp_unit {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let j := (stackActionQuotient_unit_marked_exists G F A).choose
    ∀ (z z' : F.val.CoGrothendieck),
      let X : P.1.CoGrothendieck := (Pseudofunctor.CoGrothendieck.map j).obj z
      let R := P.2.val.functor.obj X
      let p : QuotientStackObj G.X (Over.mk (𝟙 _)) R.base.base := R.base.fiber
      ∀ (s : R.base.base ⟶ p.E) (hs : s ≫ p.π = 𝟙 _) {Γ : Type*}
        (lbl : Γ → (z.base ⟶ G.X)) (_ : Function.Bijective lbl) (t : Γ → (X ⟶ X))
        (_ : ∀ g, IsIso (t g)) (_ : ∀ g, (t g).base = 𝟙 _)
        (_ : ∀ g, (P.2.val.functor.map (t g)).base =
          verticalBaseAt G p (pointedTorsorTranslation G p s hs
            (eqToHom (Functor.congr_obj P.2.property X) ≫ lbl g)))
        (K : X ⟶ (Pseudofunctor.CoGrothendieck.map j).obj z'),
        ∃! v : Γ × (z ⟶ z'), t v.1 ≫ (Pseudofunctor.CoGrothendieck.map j).map v.2 = K := by
  intro G A P j z z' X R p s hs Γ lbl hlbl t ht htb htr K
  obtain ⟨Φ, hΦ, θ, hθ, lift, -⟩ := markedUnit_cartesian G F A
  refine existsUnique_label_comp (Pseudofunctor.CoGrothendieck.map j) P.2.val.functor
    (Pseudofunctor.CoGrothendieck.forget _) (Pseudofunctor.CoGrothendieck.forget _)
    (Pseudofunctor.CoGrothendieck.forget P.1) P.2.property (trivialTorsorFunctor G)
    (trivialTorsorFunctor_forget G) Φ hΦ θ hθ (fun n g h => lift n g h) t ht htb ?_ K
  intro a c hac
  obtain ⟨g, hg, hg'⟩ := existsUnique_translation_comp G p s hs a c hac
  let i : R.base.base ≅ z.base := eqToIso (Functor.congr_obj P.2.property X)
  obtain ⟨v, hv⟩ := hlbl.2 (i.inv ≫ g)
  have key (v : Γ) : (P.2.val.functor.map (t v)).base ≫ a =
      verticalBaseAt G p (pointedTorsorTranslation G p s hs (i.hom ≫ lbl v)) ≫ a :=
    congrArg (fun k => k ≫ a) (htr v)
  refine ⟨v, ?_, fun v' h' => hlbl.1 ?_⟩
  · refine (key v).trans ?_
    rw [hv, Iso.hom_inv_id_assoc]
    exact hg
  · have h₁ := hg' _ ((key v').symm.trans h')
    rw [hv, ← h₁, Iso.inv_hom_id_assoc]

/-- The atlas square of the quotient by the trivial action of the split torus is Cartesian for
the canonical labelled cell. -/
theorem splitTorus_labelledCell_cartesian {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
    (w : StackActionQuotientLabelledCellWitness
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    IsTwoCartesianWithCell (F := (OnBase F).X)
      (X := (stackActionQuotient G F A).X)
      (F' := (groupSchemeActionProduct T.X (OnBase F)).X) (X' := (OnBase F).X)
      (stackActionQuotientAtlasMap G F A).left (stackActionQuotientAtlasMap G F A).left
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul w.cell := by
  dsimp only
  have main : ∀ (a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X)
      (_ : a = (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))) (c : ((groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) ≫ (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
        (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).X.toSchPseudofunctor) ≅ a ≫ (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left), HEq c w.cell →
      IsTwoCartesianWithCell (F := (OnBase F).X) (X := (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).X)
        (F' := (groupSchemeActionProduct T.X (OnBase F)).X) (X' := (OnBase F).X) (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) a c := by
    rintro _ rfl c hc
    refine (isTwoCartesianWithCell_iff_label_bijective T.X (OnBase F) (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left c).mpr ?_
    intro V x y
    obtain ⟨d, hd, H⟩ := splitTorus_labelled_cell_translation_marked F T e
    obtain ⟨s, hs, H⟩ := H V x
    choose τ _ hτr hτ using H
    let Γ := Σ g, ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj g ≅
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj x
    let eU : (yonedaGrp.obj T).obj (op x.1.base) ≃ (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (op x.1.base) :=
      ((yonedaGrp.mapIso e).app (op x.1.base)).groupIsoToMulEquiv.toEquiv
    let lbl : Γ → (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (op x.1.base) := fun v =>
      (eU (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨v.1, x, v.2⟩))⁻¹
    have hlbl : Function.Bijective lbl :=
      inv_involutive.bijective.comp (eU.bijective.comp (label_groupPoint_bijective F T V x))
    let m (v : Γ) : ((stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left.app ⟨op V⟩).toFunctor.obj x ⟶ ((stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).left.app ⟨op V⟩).toFunctor.obj x :=
      cellAt c.hom ⟨op V⟩ ⟨v.1, x, v.2⟩
    -- The stacks and maps are read off the type of `d`, which is how the translations are
    -- written too: comparing two spellings of them is very slow.
    refine bijective_cell_comp _ _ _ _
      d hd x y m (fun v => ?_) (fun v => τ (lbl v)) (fun v => ?_)
      (fun hiso hbase => existsUnique_translation_comp_unit F x.1 y.1 s hs lbl hlbl
        (fun v => τ (lbl v)) hiso hbase (fun v => hτr (lbl v)))
    · have := (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
        (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).X.isGroupoid V
      have h₁ : IsIso (m v) := IsGroupoid.all_isIso _
      exact inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map (m v)))
    · have h₁ : m v = cellAt w.cell.hom ⟨op V⟩ ⟨v.1, x, v.2⟩ := eq_of_heq
        (cellAt_heq_of_heq (trivialDmStackGroupAction_smul_eq_proj T F).symm c w.cell hc
          ⟨op V⟩ ⟨v.1, x, v.2⟩)
      have h₂ := hτ (lbl v) w v.1 v.2 rfl
      rw [Pseudofunctor.StrongTrans.isoApp_hom] at h₂
      exact (congrArg (fun n => n.val ≫ (d.hom.app ⟨V, x⟩)) h₁).trans h₂
  exact main _ (trivialDmStackGroupAction_smul_eq_proj T F) w.cell HEq.rfl

end HodgeAtoms
