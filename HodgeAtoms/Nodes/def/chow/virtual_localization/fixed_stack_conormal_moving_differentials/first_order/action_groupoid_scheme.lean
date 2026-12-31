module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.chart_isom_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.isom_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.action_translation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.trivial_loops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.translated_loops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.groupoid_of_translation
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.vertical_label
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.labelled_cancel

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- The split torus of rank `r` over `R`. -/
local notation "Tor(" R ", " r ")" => splitTorusOver (Spec (CommRingCat.of R)) (ULift (Fin r))
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)
/-- The map of stacks given by a map of schemes over the base. -/
local notation "sch(" f ")" => ofPresheafHom (yoneda.map (CommaMorphism.left f))
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)
local notation "GProd(" G ", " Y ")" => StackOver.X (groupSchemeActionProduct (Grp.X G) (OnBase Y))
/-- The unit section of `G ×_S V`. -/
local notation "unitSec(" G "," V ")" => (λ_ V).inv ≫ η[Grp.X G] ▷ V
/-- The global functions vanishing on a closed subscheme of an affine scheme. -/
local notation "van(" j ")" =>
  (Scheme.Hom.ker j).ideal ⟨⊤, isAffineOpen_top _⟩
/-- The pullback to the source chart of the differential of a function on the target chart. -/
local notation "sec(" i "; " hX ", " hF "; " t "; " c ", " b ")" =>
  dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (RelativeDifferentialChart.square c))
    (((dmModulePullbackAdj i hX hF).unit.app (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).1).val.app
        (op (SchemeChartEtaleObjectData.object (RelativeDifferentialChart.target c)))
      ((sheafDifferentialPair
        (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).2.d
          (dmChartFunction (RelativeDifferentialChart.target c) b)))

attribute [local irreducible] sliceExtension in
/-- The scheme of isomorphisms between the points of a chart and their translates, with its units, its
composition, and the section over the fixed points given by an equivariant map from the trivial
action. -/
theorem exists_action_groupoidScheme {k : Type u} [Field k] {r : ℕ}
    {F X : FppfSliceStack (Spec (CommRingCat.of k))}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tor(k, r)) X.val)
    (α : (BaseAct(Tor(k, r),F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(Tor(k, r),F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj Tor(k, r)).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX)) (hAff : IsAffine c.target.U)
    (incl : Chart(c.source, (OnBase F).toBase) ⟶ Chart(c.target, (OnBase X).toBase))
    (hincl : incl.left = c.schemeMap) :
    ∃ (V : Over (Spec (CommRingCat.of k))) (m : V ⟶ Tor(k, r).X ⊗ Chart(c.target, (OnBase X).toBase))
      (n : V ⟶ Chart(c.target, (OnBase X).toBase))
      (s₀ : Tor(k, r).X ⊗ Chart(c.source, (OnBase F).toBase) ⟶ V)
      (u : Chart(c.target, (OnBase X).toBase) ⟶ V)
      (comp : ∀ (T : Over (Spec (CommRingCat.of k))) (v v' : T ⟶ V),
        v ≫ n = v' ≫ m ≫ snd _ _ → (T ⟶ V)),
      IsAffine V.left ∧ Etale m.left ∧
      Nonempty (Cell(schemeStack V.left, (OnBase X).X; sch(n).vcomp c.target.toX,
        sch(m).vcomp (GLift(Tor(k, r), X, c.target).vcomp (coherentActionMorphism A).left))) ∧
      s₀ ≫ m = Tor(k, r).X ◁ incl ∧ s₀ ≫ n = snd _ _ ≫ incl ∧
      u ≫ m = unitSec(Tor(k, r), Chart(c.target, (OnBase X).toBase)) ∧ u ≫ n = 𝟙 _ ∧
      incl ≫ u = unitSec(Tor(k, r), Chart(c.source, (OnBase F).toBase)) ≫ s₀ ∧
      (∀ T v v' h, comp T v v' h ≫ m =
        lift ((v' ≫ m ≫ fst _ _) * (v ≫ m ≫ fst _ _)) (v ≫ m ≫ snd _ _)) ∧
      (∀ T v v' h, comp T v v' h ≫ n = v' ≫ n) ∧
      (∀ (T T' : Over (Spec (CommRingCat.of k))) (f : T' ⟶ T) (v v' : T ⟶ V) (h h'),
        f ≫ comp T v v' h = comp T' (f ≫ v) (f ≫ v') h') ∧
      ∀ (T : Over (Spec (CommRingCat.of k))) (g g' : T ⟶ Tor(k, r).X)
        (x : T ⟶ Chart(c.source, (OnBase F).toBase)) (h),
        comp T (lift g x ≫ s₀) (lift g' x ≫ s₀) h = lift (g' * g) x ≫ s₀ := by
  obtain ⟨Xv, hG, hS⟩ := X
  obtain ⟨B, hB⟩ := A
  change _ = Xv at hB
  obtain ⟨Fv, hFG, hFS⟩ := F
  rw [coherentActionMorphism_left]
  have hact : Pseudofunctor.StrongTrans.vcomp (coherentActionSliceMorphism hG hS ⟨B, hB⟩)
        (StackOver.ofSlice _ hG hS).toBase =
      (groupSchemeActionProduct Tor(k, r).X (StackOver.ofSlice _ hG hS)).toBase := by
    rw [← coherentActionMorphism_left (X := ⟨_, hG, hS⟩) ⟨B, hB⟩]
    exact Over.w (coherentActionMorphism (X := ⟨_, hG, hS⟩) ⟨B, hB⟩)
  have : IsAffine Tor(k, r).X.left := isAffine_of_isAffineHom Tor(k, r).X.hom
  obtain ⟨V, m, n, E, hVaff, hm, hE⟩ := exists_chart_isomScheme Tor(k, r)
    (X := ⟨_, hG, hS⟩) hX hsep (coherentActionSliceMorphism hG hS ⟨B, hB⟩) hact c.target hAff
  let W : Over (Spec (CommRingCat.of k)) := Chart(c.target, (StackOver.ofSlice _ hG hS).toBase)
  let Φ := actionProductLiftOfSchemes Tor(k, r) (X := ⟨_, hG, hS⟩) c.target
    (fst Tor(k, r).X W).left (snd Tor(k, r).X W).left ((Over.w _).trans (Over.w _).symm)
  obtain ⟨ρ, -⟩ := exists_isomArrows (snd (Tor(k, r).X ⊗ W) W).left
    (fst (Tor(k, r).X ⊗ W) W).left _ rfl _ rfl c.target.toX
    (Pseudofunctor.StrongTrans.vcomp Φ (coherentActionSliceMorphism hG hS ⟨B, hB⟩))
    (lift m n).left E hE
  have hcell := nonempty_sch_cell c.target.toX
    (Pseudofunctor.StrongTrans.vcomp Φ (coherentActionSliceMorphism hG hS ⟨B, hB⟩))
    n.left m.left _ rfl _ rfl (ρ (𝟙 V.left) n.left m.left
      (by rw [Category.id_comp, ← Over.comp_left, lift_snd])
      (by rw [Category.id_comp, ← Over.comp_left, lift_fst]))
  -- restate the chart maps with slice extensions as targets while the slices are still variables
  obtain ⟨τ, σ', iL, θ₀, E', hE', e', vertical', hτ⟩ :
      ∃ (τ : (schemeStack c.target.U).toSchPseudofunctor ⟶ sliceExtension Xv)
        (σ' : (schemeStack c.source.U).toSchPseudofunctor ⟶ sliceExtension Fv)
        (iL : sliceExtension Fv ⟶ sliceExtension Xv)
        (_ : Cell(schemeStack c.source.U, StackOver.X (StackOver.ofSlice Xv hG hS);
          Pseudofunctor.StrongTrans.vcomp (sch(incl)) τ, Pseudofunctor.StrongTrans.vcomp σ' iL))
        (E' : yoneda.obj V.left ≅ isomPointwise
          (Pseudofunctor.StrongTrans.vcomp
            (ofPresheafHom (yoneda.map (snd (Tor(k, r).X ⊗ W) W).left)) τ)
          (Pseudofunctor.StrongTrans.vcomp
            (ofPresheafHom (yoneda.map (fst (Tor(k, r).X ⊗ W) W).left))
            (Pseudofunctor.StrongTrans.vcomp Φ (coherentActionSliceMorphism hG hS ⟨B, hB⟩) :
              (schemeStack (Tor(k, r).X ⊗ W).left).toSchPseudofunctor ⟶ sliceExtension Xv)))
        (_ : E'.hom ≫ isomPointwiseToBase _ _ = yoneda.map (lift m n).left)
        (e' : CoGrothendieck.map iL ⋙ sliceExtensionTotalComparison Xv ≅
          sliceExtensionTotalComparison Fv ⋙ CoGrothendieck.map
            (show Fv ⟶ Xv from (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) Fv).restrict ▸ hB ▸
              (yonedaGrp.obj Tor(k, r)).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
        (_ : ∀ z, (CoGrothendieck.forget Xv).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison Fv).obj z).base) (e'.hom.app z)),
        τ = c.target.toX :=
    ⟨c.target.toX, c.source.toX, i.left,
      eqToIso (congrArg (fun f => Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map f)) c.target.toX) hincl) ≪≫
        chartSquareCell c, E, hE, e, by with_unfolding_all exact vertical, rfl⟩
  subst hB
  have hΦ : ∀ (Q : Scheme) (t : Q ⟶ (Tor(k, r).X ⊗ W).left),
      ((Φ.app ⟨op Q⟩).toFunctor.obj (mapObj t)).fst.down.as = t ≫ (fst Tor(k, r).X W).left := by
    intro Q t
    have h := ((actionProductLiftOfSchemes_fstIso Tor(k, r) (X := ⟨_, hG, hS⟩) c.target
      (fst Tor(k, r).X W).left (snd Tor(k, r).X W).left
      ((Over.w _).trans (Over.w _).symm)).hom.as.app ⟨op Q⟩).toNatTrans.app (mapObj t) ≫
      eqToHom (app_mapObj_of_eq_sch (fst Tor(k, r).X W).left _ rfl t)
    have h' := Discrete.eq_of_hom h
    refine h'.trans ?_
    rw [mapObj_eq]
  obtain ⟨θ, hθ⟩ := exists_point_translation Tor(k, r) (B := B) hG hS τ
    (Tor(k, r).X ⊗ W) (fst _ _) (ofPresheafHom (yoneda.map (snd Tor(k, r).X W).left)) Φ
    (hτ ▸ actionProductLiftOfSchemes_sndIso Tor(k, r) (X := ⟨_, hG, hS⟩) c.target _ _ _) hΦ
  obtain ⟨σ₀, l₁, l₂, l₃, l₄, l₅⟩ := exists_total_loops (P := yonedaGrp.obj Tor(k, r))
    (K := Fv) (B := B) α (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) Fv).restrict _ rfl
  obtain ⟨σ, s₁, s₂, s₃, s₄, s₅⟩ := exists_translated_loops Tor(k, r) (K := Fv)
    (labelledTotalInclusion B (yonedaGrp.obj Tor(k, r)).singleObjSection.toFunctor)
    (fun {T} g {x y} φ => HasVerticalLabel T.left (b := T)
      (show (yonedaGrp.obj Tor(k, r)).obj (op T) from g) (x := x) (y := y) φ)
    _ σ₀
    (fun x h T δ hδ g hh => by
      have hx : x.base.left = T.left := IsHomLift.domain_eq (Over.forget _) (𝟙 T.left) δ
      refine HasVerticalLabel.of_map (b := T) δ hδ hh
        ((hasVerticalLabel_iff _ _ _).mpr ⟨?_, 𝟙 x.base, ?_, ?_⟩)
      · rw [l₂]
        exact IsHomLift.id (p := Over.forget _) hx
      · exact IsHomLift.id (p := Over.forget _) hx
      · rw [l₁]
        exact (congrArg (fun z => z h) (congrArg GrpCat.Hom.hom
          ((yonedaGrp.obj Tor(k, r)).map_id (op x.base)))).symm)
    (fun hφ e he he' => (hφ.comp_map e.inv he').map_comp e.hom he)
    l₃ l₄ l₅ incl τ σ' iL
    (ofPresheafHom (yoneda.map incl.left)) rfl
    θ₀ e' vertical' (fun T z => by
      have h := hθ T (lift 1 z)
      obtain ⟨h₁, δ, hδ, -⟩ := (hasVerticalLabel_iff _ _ _).mp h
      obtain ⟨b', hb', -, -⟩ := over_vertical_exists_inv _ h₁
      have key : ∀ (y : (((yonedaGrp.obj Tor(k, r)).singleObjSection.toFunctor.toPseudofunctor.comp
          B)).CoGrothendieck), (sliceExtensionTotalComparison _).obj
            ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp
              (ofPresheafHom (yoneda.map (snd Tor(k, r).X W).left)) τ)).obj
              ⟨T.left, mapObj (lift 1 z).left⟩) = y →
          ∃ d : y.base ⟶ T, (Over.forget _).IsHomLift (𝟙 T.left) d := by
        intro y hy
        subst hy
        with_unfolding_all exact ⟨b' ≫ δ, over_vertical_comp _ _ hb' hδ⟩
      refine key _ ?_
      have e₁ := coGrothendieck_obj_vcomp_sch (snd Tor(k, r).X W).left _ rfl τ
        (lift 1 z).left
      have e₂ : (lift 1 z).left ≫ (snd Tor(k, r).X W).left = z.left := by
        rw [← Over.comp_left, lift_snd]
      rw [e₂] at e₁
      exact congrArg (sliceExtensionTotalComparison _).obj e₁)
  obtain ⟨s₀, u, comp, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    exists_groupoid_of_translation Tor(k, r)
      (labelledTotalInclusion B (yonedaGrp.obj Tor(k, r)).singleObjSection.toFunctor) hG
      (fun {T} g {x y} φ => HasVerticalLabel T.left (b := T)
        (show (yonedaGrp.obj Tor(k, r)).obj (op T) from g) (x := x) (y := y) φ)
      (fun h h' => h.comp h') (fun h h' hφ => HasVerticalLabel.inv h h' hφ)
      (fun hψ f hf => hψ.map_comp f hf) (fun h => h.exists_map_eq)
      (fun hφ hψ k e => hasVerticalLabel_cancel hG hφ hψ k e)
      incl m n τ
      (Pseudofunctor.StrongTrans.vcomp Φ (coherentActionSliceMorphism hG hS ⟨B, rfl⟩))
      _ rfl _ rfl E' hE' _ rfl θ (by with_unfolding_all exact hθ) σ s₁ s₂ s₃ s₄ s₅
  exact ⟨V, m, n, s₀, u, comp, hVaff, hm, hcell, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

end HodgeAtoms
