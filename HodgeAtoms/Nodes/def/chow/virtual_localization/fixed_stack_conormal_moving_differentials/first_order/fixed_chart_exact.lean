module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.chart_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.chart_neighbourhood
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.exact_of_first_order_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.semiinvariant_projector
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.restrict_cell

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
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

/-- On a Cartesian chart with affine target whose source contains every nearby point which is
isomorphic to its translates, the projector of the trivial character vanishes on the conormal module,
the conormal differential is injective, and its image contains the kernel of the projector on the
restricted differentials. -/
theorem conormal_exact_of_fixedChart {k : Type u} [Field k] {r : ℕ}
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
    (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (hGF : IsDeligneMumford GProd(Tor(k, r), F)) (hGX : IsDeligneMumford GProd(Tor(k, r), X))
    (hGGF : IsDeligneMumford (tripDom (G := Tor(k, r).X) (OnBase F).toBase))
    (cl : DmStackModuleLinearization (Spec (CommRingCat.of k)) Tor(k, r).X hF
      (trivialDmStackGroupAction Tor(k, r) F) hGF hGGF (dmConormalModule i.left hX hF))
    (dl : DmStackModuleLinearization (Spec (CommRingCat.of k)) Tor(k, r).X hF
      (trivialDmStackGroupAction Tor(k, r) F) hGF hGGF
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (hLin : IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF
      { conormal := dmConormalModule i.left hX hF
        differentials := (dmModulePullback i.left hX hF).obj
          (dmBaseDifferentials hX (OnBase X).toBase)
        differential := dmConormalDifferential hF hX (schemeStack_isDeligneMumford _)
          i.left (OnBase X).toBase
        conormalLinearization := cl
        differentialsLinearization := dl })
    (qc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))
      ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c) (hAff : IsAffine c.target.U)
    (hfactor : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ Chart(c.target, (OnBase X).toBase)),
      Nonempty (Cell(schemeStack (Tor(k, r).X ⊗ T).left, (OnBase X).X;
        sch(snd _ _ ≫ x).vcomp c.target.toX, sch(Tor(k, r).X ◁ x).vcomp
          (GLift(Tor(k, r), X, c.target).vcomp (coherentActionMorphism A).left))) →
      Set.range x.left ⊆ Set.range c.schemeMap →
      ∃ g : T.left ⟶ c.source.U, g ≫ c.schemeMap = x.left)
    (q : dmConormalModule i.left hX hF ⟶ dmConormalModule i.left hX hF)
    (hcomm : dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i.left (OnBase X).toBase ≫
        moduleWeightProjector r F hF _ qc dl 1 =
      q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i.left (OnBase X).toBase) :
    (∀ s, q.val.app (op c.source.object) s = 0) ∧
      Function.Injective ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i.left
        (OnBase X).toBase).val.app (op c.source.object)) ∧
      ∀ t, (moduleWeightProjector r F hF _ qc dl 1).val.app (op c.source.object) t = 0 →
        ∃ s, (dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i.left
          (OnBase X).toBase).val.app (op c.source.object) s = t := by
  have hci : IsClosedImmersion c.schemeMap :=
    (isClosedImmersion_dmCartesianChart (hF := hF) (hX := hX) hi).2 c hc
  let incl : Chart(c.source, (OnBase F).toBase) ⟶ Chart(c.target, (OnBase X).toBase) :=
    Over.homMk c.schemeMap (chartSchemeMap_comp_toBase i.w c)
  have : IsClosedImmersion incl.left := hci
  refine Exists.elim (exists_firstOrder_chartAction A α i e vertical hF hX hsep c hAff incl rfl)
    fun V h => ?_
  refine Exists.elim h fun m h => ?_
  refine Exists.elim h fun n h => ?_
  refine Exists.elim h fun u h => ?_
  refine Exists.elim h fun P₁ h => ?_
  refine Exists.elim h fun κ h => ?_
  refine Exists.elim h fun M h => ?_
  refine Exists.elim h fun j h => ?_
  refine Exists.elim h fun s h => ?_
  have hVaff := h.1
  have hmet := h.2.1
  refine Nonempty.elim h.2.2.1 fun θ => ?_
  have h := h.2.2.2
  have hκ := h.2.2.1
  have hι := h.2.2.2.1
  have hr := h.2.2.2.2.1
  have hj := h.2.2.2.2.2.1
  have hfix := h.2.2.2.2.2.2.1
  have hs₁ := h.2.2.2.2.2.2.2.1
  have hs₂ := h.2.2.2.2.2.2.2.2.1
  have hs₃ := h.2.2.2.2.2.2.2.2.2
  have hfac : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ P₁),
      (Tor(k, r).X ◁ x) ≫ γ[Tor(k, r).X, P₁] = snd _ _ ≫ x →
        ∃ g : T.left ⟶ c.source.U, g ≫ c.schemeMap = (x ≫ κ).left := fun T x hx =>
    hfactor T (x ≫ κ) (nonempty_restrict_cell ((Tor(k, r).X ◁ x) ≫ s) θ
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs₂).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ) hx).trans (Category.assoc _ _ _)))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs₁).trans
        (MonoidalCategory.whiskerLeft_comp _ _ _).symm)))
      ((Set.range_comp_subset_range x.left κ.left).trans hr)
  exact conormal_exact_of_firstOrderChart r (OnBase X).toBase i.left hi hF hX c hc hAff
    (schemeChartToBase c.source (OnBase F).toBase) κ hι j (congrArg CommaMorphism.left hj) hfix hfac q (moduleWeightProjector r F hF _ qc dl 1) hcomm
    (fun b ψ hb => weightProjector_of_firstOrder_semiinvariant A α i e vertical hF hX hsep hGF hGX hGGF
      cl dl hLin qc c hAff incl rfl m n θ u h.1 h.2.1 κ hι j hj hfix s hs₁ hs₂ hs₃ b ψ hb)

end HodgeAtoms
