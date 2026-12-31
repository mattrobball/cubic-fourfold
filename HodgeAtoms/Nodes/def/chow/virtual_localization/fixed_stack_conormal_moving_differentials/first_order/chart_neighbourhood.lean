module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.action_groupoid_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.exists_action

/-!
# The action of the torus on the first-order neighbourhood of a fixed chart
-/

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

/-- Let `G` be the split torus acting on a separated Deligne–Mumford stack `X`, let `i : F ⟶ X` be
equivariant for the trivial action on `F`, and take a relative chart of `i` with source `U`, closed in the
affine target `W`. Then `G` acts on the first-order neighbourhood `P₁` of `U` in `W`, trivially on `U`,
and the point `g • x` of `W` is identified in `X` with the translate of `x` by `g`, through an affine
étale scheme `V` over `G × W`. -/
theorem exists_firstOrder_chartAction {k : Type u} [Field k] {r : ℕ}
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
    (hincl : incl.left = c.schemeMap) [IsClosedImmersion incl.left] :
    ∃ (V : Over (Spec (CommRingCat.of k))) (m : V ⟶ Tor(k, r).X ⊗ Chart(c.target, (OnBase X).toBase))
      (n : V ⟶ Chart(c.target, (OnBase X).toBase)) (u : Chart(c.target, (OnBase X).toBase) ⟶ V)
      (P₁ : Over (Spec (CommRingCat.of k))) (κ : P₁ ⟶ Chart(c.target, (OnBase X).toBase))
      (_ : ModObj Tor(k, r).X P₁) (j : Chart(c.source, (OnBase F).toBase) ⟶ P₁)
      (s : Tor(k, r).X ⊗ P₁ ⟶ V),
      IsAffine V.left ∧ Etale m.left ∧
      Nonempty (Cell(schemeStack V.left, (OnBase X).X; sch(n).vcomp c.target.toX,
        sch(m).vcomp (GLift(Tor(k, r), X, c.target).vcomp (coherentActionMorphism A).left))) ∧
      u ≫ m = unitSec(Tor(k, r), Chart(c.target, (OnBase X).toBase)) ∧ u ≫ n = 𝟙 _ ∧
      IsClosedImmersion κ.left ∧ (κ.left.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ =
        (incl.left.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ ^ 2 ∧
      Set.range κ.left ⊆ Set.range incl.left ∧ j ≫ κ = incl ∧
      (Tor(k, r).X ◁ j) ≫ γ[Tor(k, r).X, P₁] = snd _ _ ≫ j ∧ s ≫ m = Tor(k, r).X ◁ κ ∧
      s ≫ n = γ[Tor(k, r).X, P₁] ≫ κ ∧
      incl ≫ u = unitSec(Tor(k, r), Chart(c.source, (OnBase F).toBase)) ≫ (Tor(k, r).X ◁ j) ≫ s := by
  have : IsAffine (Chart(c.target, (OnBase X).toBase)).left := hAff
  have : IsAffine Tor(k, r).X.left := isAffine_of_isAffineHom Tor(k, r).X.hom
  refine Exists.elim (exists_action_groupoidScheme A α i e vertical hF hX hsep c hAff incl hincl)
    fun V h => ?_
  refine Exists.elim h fun m h => ?_
  refine Exists.elim h fun n h => ?_
  refine Exists.elim h fun s₀ h => ?_
  refine Exists.elim h fun u h => ?_
  refine Exists.elim h fun comp h => ?_
  have hVaff := h.1
  have hmet := h.2.1
  have hθ := h.2.2.1
  have h := h.2.2.2
  obtain ⟨P₁, κ, M, j, s, hιc, hι, hιr, hj, hfix, hs₁, hs₂, hs₃⟩ :=
    exists_firstOrder_action Tor(k, r) incl m n s₀ h.1 h.2.1 u h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 comp
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
  exact ⟨V, m, n, u, P₁, κ, M, j, s, hVaff, hmet, hθ, h.2.2.1, h.2.2.2.1, hιc, hι, hιr, hj, hfix, hs₁,
    hs₂, h.2.2.2.2.1.trans (congrArg (fun t =>
      unitSec(Tor(k, r), Chart(c.source, (OnBase F).toBase)) ≫ t) hs₃.symm)⟩

end HodgeAtoms
