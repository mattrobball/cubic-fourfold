module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import Mathlib.CategoryTheory.Monoidal.Mod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.chart_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_sections_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.exact_of_chart_action
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.torus_exact

/-!
# Exactness of the conormal differential on a chart, from an action on the first-order neighbourhood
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

open scoped Classical in
/-- Let the split torus act on the first-order neighbourhood `P₁` of the source of a Cartesian chart in its
affine target, trivially on the source, such that every fixed point of `P₁` lies in the source. Let `q` and
`p` be endomorphisms of the conormal module and of the restricted differentials which commute with the
conormal differential, such that `p` is the projector of the trivial character on the differentials of
functions which are semi-invariant on `P₁`. On the source of the chart `q` is zero, the conormal
differential is injective, and its image contains the kernel of `p`. -/
theorem conormal_exact_of_firstOrderChart (r : ℕ) {R : Type u} [CommRing R]
    {F X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack (Spec (CommRingCat.of R))))
    (i : StackInGroupoids.Hom F X) (hi : Stack.IsClosedImmersion i)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c) (hAff : IsAffine c.target.U)
    (z : c.source.U ⟶ Spec (CommRingCat.of R))
    {P₁ : Over (Spec (CommRingCat.of R))} (κ : P₁ ⟶ Chart(c.target, toBaseX))
    [IsClosedImmersion κ.left] (hι : (κ.left.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ =
      (c.schemeMap.ker).ideal ⟨⊤, @isAffineOpen_top _ hAff⟩ ^ 2)
    [ModObj Tor(R, r).X P₁] (j : Over.mk z ⟶ P₁)
    (hj : j.left ≫ κ.left = c.schemeMap)
    (hfix : (Tor(R, r).X ◁ j) ≫ γ[Tor(R, r).X, P₁] = snd _ _ ≫ j)
    (hfactor : ∀ (T : Over (Spec (CommRingCat.of R))) (x : T ⟶ P₁),
      (Tor(R, r).X ◁ x) ≫ γ[Tor(R, r).X, P₁] = snd _ _ ≫ x →
        ∃ g : T.left ⟶ c.source.U, g ≫ c.schemeMap = (x ≫ κ).left)
    (q : dmConormalModule i hX hF ⟶ dmConormalModule i hX hF)
    (p : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX) ⟶
      (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX))
    (hpq : dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i toBaseX ≫ p =
      q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i toBaseX)
    (hp : ∀ (b : Γ(c.target.U, ⊤)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r)),
      (γ[Tor(R, r).X, P₁]).left.appTop (κ.left.appTop b) =
        (fst Tor(R, r).X P₁).left.appTop (splitTorusMonomial (Spec (CommRingCat.of R)) ψ) *
          (snd Tor(R, r).X P₁).left.appTop (κ.left.appTop b) →
      p.val.app (op c.source.object) sec(i; hX, hF; toBaseX; c, b) =
        if ψ = 1 then sec(i; hX, hF; toBaseX; c, b) else 0) :
    (∀ s : (dmConormalModule i hX hF).val.obj (op c.source.object),
      q.val.app (op c.source.object) s = 0) ∧
    Function.Injective ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i
      toBaseX).val.app (op c.source.object)) ∧
    ∀ t : ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)).val.obj
        (op c.source.object), p.val.app (op c.source.object) t = 0 →
      ∃ s : (dmConormalModule i hX hF).val.obj (op c.source.object),
        (dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i toBaseX).val.app
          (op c.source.object) s = t := by
  have : IsClosedImmersion c.schemeMap :=
    (isClosedImmersion_dmCartesianChart (hF := hF) (hX := hX) hi).2 c hc
  let _ : c.target.U.Over (Spec (CommRingCat.of R)) := ⟨schemeChartToBase c.target toBaseX⟩
  obtain ⟨eC, eM, hC, hM, hd, hb⟩ := exists_chart_sections_equiv toBaseX i hi hF hX c hc rfl
  obtain ⟨P_C, hP_C⟩ := exists_linearMap_of_addEquiv _ eC hC (q.val.app (op c.source.object)).hom
  obtain ⟨P_M, hP_M⟩ := exists_linearMap_of_addEquiv _ eM hM (p.val.app (op c.source.object)).hom
  have hAff' : IsAffine (Chart(c.target, toBaseX)).left := hAff
  have key := ordinaryConormalDifferential_exact_of_firstOrderAction r Chart(c.target, toBaseX) rfl
    c.schemeMap z κ hι j hj hfix hfactor P_C P_M (fun b ψ h => by
      have h2 := hp b ψ h
      refine (congrArg P_M (hb b).symm).trans ((hP_M _).trans ?_)
      refine (congrArg eM h2).trans ?_
      by_cases hψ : ψ = 1
      · exact (congrArg eM (ite_eq_left hψ)).trans ((hb b).trans (ite_eq_left hψ).symm)
      · exact (congrArg eM (ite_eq_right hψ)).trans ((map_zero eM).trans (ite_eq_right hψ).symm)) (fun x => by
      obtain ⟨s, rfl⟩ := eC.surjective x
      have h3 := congrArg (fun k => k.val.app (op c.source.object) s) hpq
      refine (congrArg _ (hP_C s)).trans ((hd _).symm.trans ?_)
      refine (congrArg eM h3.symm).trans ((hP_M _).symm.trans (congrArg P_M (hd s))))
  obtain ⟨h0, hinj, hex⟩ := key
  refine ⟨fun s => ?_, fun s t hst => ?_, fun t ht => ?_⟩
  · apply eC.injective
    refine (hP_C s).symm.trans ?_
    rw [h0, map_zero]
    rfl
  · apply eC.injective
    apply hinj
    exact (hd s).symm.trans ((congrArg eM hst).trans (hd t))
  · obtain ⟨x, hx⟩ := hex (eM t) ((hP_M t).trans ((congrArg eM ht).trans (map_zero eM)))
    obtain ⟨s, rfl⟩ := eC.surjective x
    exact ⟨s, eM.injective ((hd s).trans hx)⟩

end HodgeAtoms
