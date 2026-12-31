module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_lift
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_comparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_total
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.mixed_section_arrow
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square.api
import StacksFrontier.CategoryTheory.Sites.Localization.StackOfCompForget
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget


/-- Unit-test consequence of the atlas group label: at a unit point the
conjugated comparison is an identity transport. -/
theorem mixedLabelNormalize_unitTest {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n)
      (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp A)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp A)),
      (∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op V⟩),
        let W := LocallyDiscrete.mk (op V)
        let a := (act.smul.app W).toFunctor.obj y
        let b := ((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y
        let u : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
          ⟨V, (M.toBase.app W).toFunctor.obj a⟩
        let v : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
          ⟨V, (M.toBase.app W).toFunctor.obj b⟩
        let R := schemeStackTotalFunctor S
        let f := cellAt β.inv W a ≫ (q.left.app W).toFunctor.map (cellAt c.hom W y)
          ≫ cellAt β.hom W b
        ∃ (h : (R.obj u).left = V) (d : R.obj u = R.obj v) (g : R.obj u ⟶ T.X),
          g.left = eqToHom h ≫ (((actFst (G := T.X) M.toBase).app W).toFunctor.obj y).down.as ∧
          E.inv.app u ≫ (sliceExtensionTotalComparison F).map
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map f) ≫ E.hom.app v =
            trivialTorsorRightTranslation T g ≫ (trivialTorsorFunctor T).map (eqToHom d)) →
 ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
      ∃ e : ((n.app W).toFunctor.obj ((M.toBase.app W).toFunctor.obj
            ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))))
          = ((n.app W).toFunctor.obj ((M.toBase.app W).toFunctor.obj
            (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
              ((act.unitMap.app W).toFunctor.obj b)))),
        cellAt β.inv W ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))
          ≫ (q.left.app W).toFunctor.map
            (cellAt c.hom W ((act.unitMap.app W).toFunctor.obj b))
          ≫ cellAt β.hom W
            (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
              ((act.unitMap.app W).toFunctor.obj b))
        = eqToHom e := by
  intro S T M q F A act n E β c hLab
  have hsmulObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      (act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj x) = x := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.one_smul
  have hprojObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      ((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
          ((act.unitMap.app W).toFunctor.obj x) = x := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.unitMap_snd
  have hfstObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      ((actFst (G := T.X) M.toBase).app W).toFunctor.obj
          ((act.unitMap.app W).toFunctor.obj x)
        = ((schemeStackMap ((Over.forget S).map η[T.X])).app W).toFunctor.obj
          ((M.toBase.app W).toFunctor.obj x) := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.unitMap_fst
  intro W b
  obtain ⟨h₀, d₀, g₀, hg₀, hEq₀⟩ :=
    hLab (W.as.unop) ((act.unitMap.app W).toFunctor.obj b)
  have hg1 : g₀ = 1 := by
    apply Over.OverMorphism.ext
    rw [hg₀, hfstObj (LocallyDiscrete.mk (op W.as.unop)) b,
      schemeStackMap_point_down_as]
    have h1left : (1 : (schemeStackTotalFunctor S).obj
          ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
            ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩
          ⟶ T.X).left
        = ((schemeStackTotalFunctor S).obj
            ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
              ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩).hom
          ≫ (Over.forget S).map η[T.X] := rfl
    rw [h1left]
    have hhom : ((schemeStackTotalFunctor S).obj
          ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
            ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩).hom
        = eqToHom (congrArg Over.left (schemeStackTotalFunctor_obj S
            ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
              ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩))
          ≫ ((M.toBase.app W).toFunctor.obj
            ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))).down.as :=
      Stacks.CategoryTheory.Over.hom_eq_eqToHom_comp (schemeStackTotalFunctor_obj S
        ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
          ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩)
    rw [hhom]
    have hdown : ((M.toBase.app W).toFunctor.obj
          ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))).down.as
        = ((M.toBase.app (LocallyDiscrete.mk (op W.as.unop))).toFunctor.obj b).down.as := by
      rw [hsmulObj W b]
    have hh : eqToHom h₀ = eqToHom (congrArg Over.left (schemeStackTotalFunctor_obj S
        ⟨W.as.unop, (M.toBase.app W).toFunctor.obj ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩)) :=
      congrArg eqToHom (proof_irrel _ _)
    calc eqToHom h₀ ≫ ((M.toBase.app (LocallyDiscrete.mk (op W.as.unop))).toFunctor.obj b).down.as
          ≫ (Over.forget S).map η[T.X]
        = eqToHom (congrArg Over.left (schemeStackTotalFunctor_obj S ⟨W.as.unop, (M.toBase.app W).toFunctor.obj ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩))
          ≫ ((M.toBase.app (LocallyDiscrete.mk (op W.as.unop))).toFunctor.obj b).down.as
          ≫ (Over.forget S).map η[T.X] := by rw [hh]
      _ = (eqToHom (congrArg Over.left (schemeStackTotalFunctor_obj S ⟨W.as.unop, (M.toBase.app W).toFunctor.obj ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩))
          ≫ ((M.toBase.app W).toFunctor.obj
            ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))).down.as)
          ≫ (Over.forget S).map η[T.X] := by
          rw [← hdown, Category.assoc]
  rw [hg1, trivialTorsorRightTranslation_one] at hEq₀
  simp only [Category.id_comp] at hEq₀
  have hst : (⟨W.as.unop, (M.toBase.app W).toFunctor.obj
        ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩ :
        (schemeStack S).toSchPseudofunctor.CoGrothendieck)
      = ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
        (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
          ((act.unitMap.app W).toFunctor.obj b))⟩ := by
    rw [hsmulObj W b, hprojObj W b]
  obtain ⟨eJ, hJeq⟩ : ∃ e : ((map n ⋙ sliceExtensionTotalComparison F).obj
        ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
          ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩)
      = ((map n ⋙ sliceExtensionTotalComparison F).obj
        ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
          (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
            ((act.unitMap.app W).toFunctor.obj b))⟩),
      (sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W.as.unop).map
          (cellAt β.inv W ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))
            ≫ (q.left.app W).toFunctor.map
              (cellAt c.hom W ((act.unitMap.app W).toFunctor.obj b))
            ≫ cellAt β.hom W
              (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
                ((act.unitMap.app W).toFunctor.obj b)))) = eqToHom e := by
    refine ⟨congrArg (map n ⋙ sliceExtensionTotalComparison F).obj hst, ?_⟩
    have hnat := E.hom.naturality (eqToHom hst)
    simp only [eqToHom_map] at hnat
    have hd₀eq : d₀ = congrArg (schemeStackTotalFunctor S).obj hst :=
      proof_irrel _ _
    rw [hd₀eq] at hEq₀
    have step : (sliceExtensionTotalComparison F).map
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W.as.unop).map
            (cellAt β.inv W ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))
              ≫ (q.left.app W).toFunctor.map
                (cellAt c.hom W ((act.unitMap.app W).toFunctor.obj b))
              ≫ cellAt β.hom W
                (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
                  ((act.unitMap.app W).toFunctor.obj b))))
        = (E.hom.app ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
              ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩
            ≫ eqToHom (congrArg ((schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T).obj) hst))
          ≫ E.inv.app ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
              (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
                ((act.unitMap.app W).toFunctor.obj b))⟩ := by
      apply (cancel_epi (E.inv.app
        ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
          ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))⟩)).mp
      apply (cancel_mono (E.hom.app
        ⟨W.as.unop, (M.toBase.app W).toFunctor.obj
          (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
            ((act.unitMap.app W).toFunctor.obj b))⟩)).mp
      rw [eqToHom_map] at hEq₀
      simp only [Category.assoc] at hEq₀ ⊢
      simp only [Category.assoc, Iso.inv_hom_id_app, Iso.hom_inv_id_app, Category.id_comp,
        Category.comp_id]
      erw [hEq₀]
      simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      try exact congrArg eqToHom (proof_irrel _ _)
    rw [step, ← hnat]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : (sliceExtensionTotalComparison F).Faithful := by
    haveI := sliceExtensionTotalComparison_isEquivalence F
    infer_instance
  haveI : ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W.as.unop)).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful _
  have e₂w : ((n.app W).toFunctor.obj ((M.toBase.app W).toFunctor.obj
        ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))))
      = ((n.app W).toFunctor.obj ((M.toBase.app W).toFunctor.obj
        (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
          ((act.unitMap.app W).toFunctor.obj b)))) := by
    rw [hsmulObj W b, hprojObj W b]
  refine ⟨e₂w, ?_⟩
  apply ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W.as.unop)).map_injective
  rw [eqToHom_map]
  apply (sliceExtensionTotalComparison F).map_injective
  rw [eqToHom_map, hJeq]

/-- Unit consequence for the transported cell: the conjugate by the neutral
square of the transported unit cell is the identity. -/
theorem mixedLabelNormalize_key1 {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n)
      (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp A)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp A))
      (d : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := M.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor)) A A),
      (∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : M.X.toSchPseudofunctor.obj W),
        ∃ e₁ e₂, cellAt d.hom W x
          = eqToHom e₁ ≫ cellAt c.hom W ((act.unitMap.app W).toFunctor.obj x)
            ≫ eqToHom e₂) →
      (∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
        ∃ e : ((n.app W).toFunctor.obj ((M.toBase.app W).toFunctor.obj
              ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))))
            = ((n.app W).toFunctor.obj ((M.toBase.app W).toFunctor.obj
              (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
                ((act.unitMap.app W).toFunctor.obj b)))),
          cellAt β.inv W ((act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj b))
            ≫ (q.left.app W).toFunctor.map
              (cellAt c.hom W ((act.unitMap.app W).toFunctor.obj b))
            ≫ cellAt β.hom W
              (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
                ((act.unitMap.app W).toFunctor.obj b))
          = eqToHom e) →
    ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
      cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.hom W b)
          ≫ cellAt β.hom W b = 𝟙 _ := by
  intro S T M q F A act n β c d hdComp hUnit0
  have hcellAtComp {X' Y' : SchPseudofunctor.{0}} {a b' c' : X' ⟶ Y'}
      (m₁ : a ⟶ b') (m₂ : b' ⟶ c') (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : X'.obj V) :
      cellAt (m₁ ≫ m₂) V x = cellAt m₁ V x ≫ cellAt m₂ V x := rfl
  have hcellAtId {X' Y' : SchPseudofunctor.{0}} {a : X' ⟶ Y'}
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X'.obj V) :
      cellAt (𝟙 a) V x = 𝟙 _ := rfl
  have hcellAtNatural {X' Y' : SchPseudofunctor.{0}} {a b' : X' ⟶ Y'}
      (δ : a ⟶ b') (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : X'.obj V} (m : x ⟶ y) :
      (a.app V).toFunctor.map m ≫ cellAt δ V y
        = cellAt δ V x ≫ (b'.app V).toFunctor.map m :=
    (δ.as.app V).toNatTrans.naturality m
  have hsmulObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      (act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj x) = x := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.one_smul
  have hprojObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      ((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
          ((act.unitMap.app W).toFunctor.obj x) = x := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.unitMap_snd
  intro W b
  obtain ⟨e₁, e₂, hd⟩ := hdComp W b
  obtain ⟨ef, hf0⟩ := hUnit0 W b
  have nat1 := hcellAtNatural β.inv W (eqToHom (hsmulObj W b).symm)
  have nat2 := hcellAtNatural β.hom W (eqToHom (hprojObj W b))
  simp only [eqToHom_map] at nat1 nat2
  have hEqId : ∀ p : ((M.toBase ≫ n).app W).toFunctor.obj b
      = ((M.toBase ≫ n).app W).toFunctor.obj b, eqToHom p = 𝟙 _ := by
    intro p
    cases p
    rfl
  rw [hd]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  erw [reassoc_of% nat1.symm, nat2, reassoc_of% hf0, eqToHom_trans, eqToHom_trans]
  exact hEqId _
/-- Cancellation form: from the identity conjugate for the transported cell,
the conjugate for its inverse is the identity, and whiskering by the inverse
does not change the conjugated atlas cell. -/
theorem mixedLabelNormalize_key2 {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n)
      (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp A)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp A))
      (d : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := M.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor)) A A),
      (∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
        cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.hom W b)
          ≫ cellAt β.hom W b = 𝟙 _) →
    ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
      cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.inv W b)
          ≫ cellAt β.hom W b = 𝟙 _ ∧
      ∀ (y : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj W),
        cellAt β.inv W ((act.smul.app W).toFunctor.obj y)
          ≫ ((q.left.app W).toFunctor.map (cellAt c.hom W y)
            ≫ (q.left.app W).toFunctor.map (cellAt d.inv W
              (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)))
          ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)
        = cellAt β.inv W ((act.smul.app W).toFunctor.obj y)
          ≫ (q.left.app W).toFunctor.map (cellAt c.hom W y)
          ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y) := by
  intro S T M q F A act n β c d hHom
  have hcellAtComp {X' Y' : SchPseudofunctor.{0}} {a b' c' : X' ⟶ Y'}
      (m₁ : a ⟶ b') (m₂ : b' ⟶ c') (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : X'.obj V) :
      cellAt (m₁ ≫ m₂) V x = cellAt m₁ V x ≫ cellAt m₂ V x := rfl
  have hcellAtId {X' Y' : SchPseudofunctor.{0}} {a : X' ⟶ Y'}
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X'.obj V) :
      cellAt (𝟙 a) V x = 𝟙 _ := rfl
  have hcancel : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      cellAt d.hom W x ≫ cellAt d.inv W x = 𝟙 _ := by
    intro W x
    have h := congrArg (fun m => cellAt m W x) d.hom_inv_id
    rw [hcellAtComp, hcellAtId] at h
    exact h
  have hβcand : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
      cellAt β.hom W b ≫ cellAt β.inv W b = 𝟙 _ := by
    intro W b
    have h := congrArg (fun m => cellAt m W b) β.hom_inv_id
    rw [hcellAtComp, hcellAtId] at h
    exact h
  have hβcand' : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
      cellAt β.inv W b ≫ cellAt β.hom W b = 𝟙 _ := by
    intro W b
    have h := congrArg (fun m => cellAt m W b) β.inv_hom_id
    rw [hcellAtComp, hcellAtId] at h
    exact h
  have hKeyInv : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (b : M.X.toSchPseudofunctor.obj W),
      cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.inv W b)
        ≫ cellAt β.hom W b = 𝟙 _ := by
    intro W b
    have h1 := hHom W b
    have hmap : (q.left.app W).toFunctor.map (cellAt d.hom W b)
        ≫ (q.left.app W).toFunctor.map (cellAt d.inv W b) = 𝟙 _ := by
      rw [← Functor.map_comp, hcancel W b, CategoryTheory.Functor.map_id]
    have hs1 : (cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.hom W b)
          ≫ cellAt β.hom W b)
        ≫ (cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.inv W b)
          ≫ cellAt β.hom W b) = 𝟙 _ := by
      simp only [Category.assoc]
      rw [reassoc_of% hβcand W b, reassoc_of% hmap, hβcand' W b]
    calc cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.inv W b)
          ≫ cellAt β.hom W b
        = 𝟙 _ ≫ (cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.inv W b)
          ≫ cellAt β.hom W b) := (Category.id_comp _).symm
      _ = (cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.hom W b)
            ≫ cellAt β.hom W b)
          ≫ (cellAt β.inv W b ≫ (q.left.app W).toFunctor.map (cellAt d.inv W b)
            ≫ cellAt β.hom W b) := by rw [h1]
      _ = 𝟙 _ := hs1
  intro W b
  refine ⟨hKeyInv W b, ?_⟩
  intro y
  have hQ : (q.left.app W).toFunctor.map (cellAt d.inv W
        (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y))
      ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)
    = cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y) := by
    calc (q.left.app W).toFunctor.map (cellAt d.inv W
            (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y))
          ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)
        = (cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)
            ≫ cellAt β.inv W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y))
          ≫ (q.left.app W).toFunctor.map (cellAt d.inv W
            (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y))
          ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y) := by
          rw [hβcand W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y),
            Category.id_comp]
      _ = cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)
          ≫ (cellAt β.inv W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)
            ≫ (q.left.app W).toFunctor.map (cellAt d.inv W
              (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y))
            ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)) := by
          simp only [Category.assoc]
      _ = cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y) := by
          rw [hKeyInv W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y),
            Category.comp_id]
  simp only [Category.assoc]
  rw [hQ]
/-- An action comparison carrying the prescribed atlas group label can be normalized to the identity on the unit while preserving its label. -/
theorem mixedLabelNormalize {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase),
    let label := fun (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
        (E : map n ⋙ sliceExtensionTotalComparison F ≅
          schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
        (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n)
        (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
            (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
          (act.smul.vcomp A)
          ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp A)) =>
      ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj ⟨op V⟩),
        let W := LocallyDiscrete.mk (op V)
        let a := (act.smul.app W).toFunctor.obj y
        let b := ((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y
        let u : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
          ⟨V, (M.toBase.app W).toFunctor.obj a⟩
        let v : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
          ⟨V, (M.toBase.app W).toFunctor.obj b⟩
        let R := schemeStackTotalFunctor S
        let f := cellAt β.inv W a ≫ (q.left.app W).toFunctor.map (cellAt c.hom W y)
          ≫ cellAt β.hom W b
        ∃ (h : (R.obj u).left = V) (d : R.obj u = R.obj v) (g : R.obj u ⟶ T.X),
          g.left = eqToHom h ≫ (((actFst (G := T.X) M.toBase).app W).toFunctor.obj y).down.as ∧
          E.inv.app u ≫ (sliceExtensionTotalComparison F).map
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map f) ≫ E.hom.app v =
            trivialTorsorRightTranslation T g ≫ (trivialTorsorFunctor T).map (eqToHom d)
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T),
    ∀ (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n) (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
      label n E β actAtlasCell →
    ∃ (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
      label n E β c ∧
      ∀ V x, ∃ h, cellAt c.hom V ((act.unitMap.app V).toFunctor.obj x) = eqToHom h := by
  intro S T M q F A act label n E β c hLab
  have hcellAtComp {X' Y' : SchPseudofunctor.{0}} {a b' c' : X' ⟶ Y'}
      (m₁ : a ⟶ b') (m₂ : b' ⟶ c') (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : X'.obj V) :
      cellAt (m₁ ≫ m₂) V x = cellAt m₁ V x ≫ cellAt m₂ V x := rfl
  have hcellAtId {X' Y' : SchPseudofunctor.{0}} {a : X' ⟶ Y'}
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X'.obj V) :
      cellAt (𝟙 a) V x = 𝟙 _ := rfl
  have hLeftUnitorHom {X' Y' : SchPseudofunctor.{0}} (f : X' ⟶ Y')
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X'.obj V) :
      cellAt (Pseudofunctor.StrongTrans.leftUnitor f).hom V x = 𝟙 _ := rfl
  have hLeftUnitorInv {X' Y' : SchPseudofunctor.{0}} (f : X' ⟶ Y')
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X'.obj V) :
      cellAt (Pseudofunctor.StrongTrans.leftUnitor f).inv V x = 𝟙 _ := rfl
  have hEqIsoHom {X' Y' : SchPseudofunctor.{0}} {a b' : X' ⟶ Y'} (h : a = b')
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X'.obj V) :
      cellAt (eqToIso h).hom V x
        = eqToHom (congrArg (fun φ => (φ.app V).toFunctor.obj x) h) := by
    cases h; rfl
  have hEqIsoInv {X' Y' : SchPseudofunctor.{0}} {a b' : X' ⟶ Y'} (h : a = b')
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X'.obj V) :
      cellAt (eqToIso h).inv V x
        = eqToHom (congrArg (fun φ => (φ.app V).toFunctor.obj x) h.symm) := by
    cases h; rfl
  have hWhiskerRightInv {X' Y' Z' : SchPseudofunctor.{0}} {f g : X' ⟶ Y'}
      (σ : f ≅ g) (k' : Y' ⟶ Z') (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : X'.obj V) :
      cellAt (Bicategory.whiskerRightIso σ k').inv V x
        = (k'.app V).toFunctor.map (cellAt σ.inv V x) := rfl
  have hcellAtNatural {X' Y' : SchPseudofunctor.{0}} {a b' : X' ⟶ Y'}
      (δ : a ⟶ b') (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : X'.obj V} (m : x ⟶ y) :
      (a.app V).toFunctor.map m ≫ cellAt δ V y
        = cellAt δ V x ≫ (b'.app V).toFunctor.map m :=
    (δ.as.app V).toNatTrans.naturality m
  have hsmulObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      (act.smul.app W).toFunctor.obj ((act.unitMap.app W).toFunctor.obj x) = x := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.one_smul
  have hprojObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      ((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj
          ((act.unitMap.app W).toFunctor.obj x) = x := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.unitMap_snd
  have hfstObj : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      ((actFst (G := T.X) M.toBase).app W).toFunctor.obj
          ((act.unitMap.app W).toFunctor.obj x)
        = ((schemeStackMap ((Over.forget S).map η[T.X])).app W).toFunctor.obj
          ((M.toBase.app W).toFunctor.obj x) := by
    intro W x
    exact congrArg (fun φ => (φ.app W).toFunctor.obj x) act.unitMap_fst
  obtain ⟨d, hdComp⟩ : ∃ d : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M.X.toSchPseudofunctor)
        (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor)) A A,
      ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : M.X.toSchPseudofunctor.obj W),
        ∃ e₁ e₂, cellAt d.hom W x
          = eqToHom e₁ ≫ cellAt c.hom W ((act.unitMap.app W).toFunctor.obj x)
            ≫ eqToHom e₂ := by
    let A' : M.X.toSchPseudofunctor ⟶
        (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor := A
    let u' : M.X.toSchPseudofunctor ⟶
        (groupSchemeActionProduct T.X M).X.toSchPseudofunctor := act.unitMap
    let s' : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor ⟶
        M.X.toSchPseudofunctor := act.smul
    have hrfl : (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor ≫ A' :
          M.X.toSchPseudofunctor ⟶
            (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor)
        = (𝟙 M.X.toSchPseudofunctor ≫ A' :
          M.X.toSchPseudofunctor ⟶
            (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor) := rfl
    refine ⟨?_, ?_⟩
    · refine (Pseudofunctor.StrongTrans.leftUnitor A').symm.trans ?_
      refine (Bicategory.whiskerRightIso (eqToIso act.one_smul) A').symm.trans ?_
      refine (Pseudofunctor.StrongTrans.associator u' s' A').trans ?_
      refine (Bicategory.whiskerLeftIso u' c).trans ?_
      refine (Pseudofunctor.StrongTrans.associator u'
        (groupSchemeActionProjectionPseudofunctor T.X M) A').symm.trans ?_
      refine (Bicategory.whiskerRightIso (eqToIso act.unitMap_snd) A').trans ?_
      exact (eqToIso hrfl).trans (Pseudofunctor.StrongTrans.leftUnitor A')
    · intro W x
      have e₁w : (A.app W).toFunctor.obj x
          = ((act.smul.vcomp A).app W).toFunctor.obj
            ((act.unitMap.app W).toFunctor.obj x) :=
        congrArg ((A.app W).toFunctor.obj)
          (congrArg (fun φ => (φ.app W).toFunctor.obj x) act.one_smul.symm)
      have e₂w : (((groupSchemeActionProjectionPseudofunctor T.X M).vcomp A).app W).toFunctor.obj
            ((act.unitMap.app W).toFunctor.obj x)
          = (A.app W).toFunctor.obj x :=
        congrArg ((A.app W).toFunctor.obj)
          (congrArg (fun φ => (φ.app W).toFunctor.obj x) act.unitMap_snd)
      simp only [Iso.trans_hom, Iso.symm_hom, hcellAtComp,
        DmSquare.cellAt_whiskerLeftIso_hom, DmSquare.cellAt_whiskerRightIso_hom,
        hWhiskerRightInv, DmSquare.cellAt_associator_hom,
        DmSquare.cellAt_associator_inv, hLeftUnitorHom, hLeftUnitorInv,
        hEqIsoHom, hEqIsoInv, eqToHom_map]
      refine ⟨e₁w, e₂w, ?_⟩
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id,
        eqToHom_trans] <;> rfl
  have hcancel : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : M.X.toSchPseudofunctor.obj W),
      cellAt d.hom W x ≫ cellAt d.inv W x = 𝟙 _ := by
    intro W x
    have h := congrArg (fun m => cellAt m W x) d.hom_inv_id
    rw [hcellAtComp, hcellAtId] at h
    exact h
  have hUnit0 := mixedLabelNormalize_unitTest X act n E β c hLab
  have hKeyW1 := mixedLabelNormalize_key1 X act n β c d hdComp hUnit0
  have hKeyW := mixedLabelNormalize_key2 X act n β c d hKeyW1
  have hf' : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (y : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj W),
      cellAt β.inv W ((act.smul.app W).toFunctor.obj y)
        ≫ ((q.left.app W).toFunctor.map (cellAt c.hom W y)
          ≫ (q.left.app W).toFunctor.map (cellAt d.inv W
            (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)))
        ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)
      = cellAt β.inv W ((act.smul.app W).toFunctor.obj y)
        ≫ (q.left.app W).toFunctor.map (cellAt c.hom W y)
        ≫ cellAt β.hom W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y) :=
    fun W y => (hKeyW W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)).2 y
  have hmapc : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (y : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj W),
      (q.left.app W).toFunctor.map (cellAt c.hom W y
        ≫ cellAt d.inv W (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y))
      = (q.left.app W).toFunctor.map (cellAt c.hom W y)
        ≫ (q.left.app W).toFunctor.map (cellAt d.inv W
          (((groupSchemeActionProjectionPseudofunctor T.X M).app W).toFunctor.obj y)) :=
    fun W y => Functor.map_comp _ _ _
  refine ⟨c ≪≫ Bicategory.whiskerLeftIso
    (groupSchemeActionProjectionPseudofunctor T.X M) d.symm, ?_, ?_⟩
  · refine fun V y => ?_
    obtain ⟨h, d₀, g, hg, hEq⟩ := hLab V y
    refine ⟨h, d₀, g, hg, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, hcellAtComp, DmSquare.cellAt_whiskerLeftIso_hom,
      hmapc]
    erw [hf']
    exact hEq
  · intro V x
    obtain ⟨e₁, e₂, hd⟩ := hdComp _ x
    refine ⟨e₁.symm.trans e₂.symm, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, hcellAtComp, DmSquare.cellAt_whiskerLeftIso_hom]
    have hnat : cellAt d.inv V
          (((groupSchemeActionProjectionPseudofunctor T.X M).app V).toFunctor.obj
            ((act.unitMap.app V).toFunctor.obj x))
        = eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x))
          ≫ cellAt d.inv V x
          ≫ eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x).symm) := by
      have h := hcellAtNatural d.inv V (eqToHom (hprojObj V x))
      simp only [eqToHom_map] at h
      apply (cancel_mono (eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x)))).mp
      calc cellAt d.inv V
            (((groupSchemeActionProjectionPseudofunctor T.X M).app V).toFunctor.obj
              ((act.unitMap.app V).toFunctor.obj x))
            ≫ eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x))
          = eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x))
            ≫ cellAt d.inv V x := h.symm
        _ = (eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x))
              ≫ cellAt d.inv V x
              ≫ eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x).symm))
            ≫ eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x)) := by
            simp [Category.assoc]
    rw [hnat]
    apply (cancel_epi (eqToHom e₁)).mp
    apply (cancel_mono (eqToHom e₂)).mp
    rw [show eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x)) = eqToHom e₂
      from congrArg eqToHom (proof_irrel _ _)]
    calc (eqToHom e₁ ≫ cellAt c.hom V ((act.unitMap.app V).toFunctor.obj x)
          ≫ eqToHom e₂ ≫ cellAt d.inv V x
          ≫ eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x).symm))
          ≫ eqToHom e₂
        = (eqToHom e₁ ≫ cellAt c.hom V ((act.unitMap.app V).toFunctor.obj x)
            ≫ eqToHom e₂) ≫ cellAt d.inv V x
          ≫ (eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x).symm)
            ≫ eqToHom e₂) := by
          (repeat erw [Category.assoc]) <;> rfl
      _ = (cellAt d.hom V x ≫ cellAt d.inv V x)
          ≫ (eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x).symm)
            ≫ eqToHom e₂) := by
          rw [hd]
          (repeat erw [Category.assoc]) <;> rfl
      _ = eqToHom (congrArg ((A.app V).toFunctor.obj) (hprojObj V x).symm)
          ≫ eqToHom e₂ := by rw [hcancel, Category.id_comp]
      _ = (eqToHom e₁ ≫ eqToHom (e₁.symm.trans e₂.symm)) ≫ eqToHom e₂ := by
          erw [eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_refl]
            <;> exact (eqToHom_refl _ _).symm
end
end HodgeAtoms
