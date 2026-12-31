module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_cover_exact

/-!
# Exactness of the conormal differential from a covering family of charts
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
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)

/-- If the charts of a covering family of Cartesian charts with affine targets satisfy the three
exactness conditions for the conormal differential and a pair of compatible endomorphisms, then so do
étale covers of all affine étale charts of `F`. -/
theorem conormal_exact_etaleCover_of_family {R : Type u} [CommRing R]
    {F X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack (Spec (CommRingCat.of R))))
    (i : StackInGroupoids.Hom F X) (hi : Stack.IsClosedImmersion i)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (d : dmConormalModule i hX hF ⟶
      (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX))
    (q : dmConormalModule i hX hF ⟶ dmConormalModule i hX hF)
    (p : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX) ⟶
      (dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX))
    (hpq : d ≫ p = q ≫ d) {J : Type*}
    (c : J → RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hcov : (etaleTopology F.toSchPseudofunctor).CoversTop (fun a : J => (c a).source.object))
    (hc : ∀ a, IsDmCartesianChart (c a)) (hAff : ∀ a, IsAffine (c a).target.U)
    (h : ∀ a, (∀ s, q.val.app (op (c a).source.object) s = 0) ∧
      Function.Injective (d.val.app (op (c a).source.object)) ∧
      ∀ t, p.val.app (op (c a).source.object) t = 0 →
        ∃ s, d.val.app (op (c a).source.object) s = t) :
    ∀ U : AffineEtaleChart F,
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
        (g : ∀ k : I, W k ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage F.toSchPseudofunctor U.object ∧
        (∀ k : I, ∀ s, q.val.app (op (W k)) s = 0) ∧
        (∀ k : I, Function.Injective (d.val.app (op (W k)))) ∧
        (∀ k : I, ∀ t, p.val.app (op (W k)) t = 0 → ∃ s, d.val.app (op (W k)) s = t) := by
  refine exact_etaleCover_of_realizationCover hF _ _ d q p hpq (fun a : J => (c a).source) ?_ hcov ?_
  · intro a
    have := (isClosedImmersion_dmCartesianChart hi).2 (c a) (hc a)
    have := hAff a
    exact isAffine_of_isAffineHom (c a).schemeMap
  · intro a
    let : (c a).target.U.Over (Spec (CommRingCat.of R)) := ⟨schemeChartToBase (c a).target toBaseX⟩
    have := (isClosedImmersion_dmCartesianChart hi).2 (c a) (hc a)
    have := hAff a
    obtain ⟨e, he, _⟩ := existsUnique_isDmConormalChartComparison hi (c a) (hc a)
    obtain ⟨b, _, _⟩ := dmConormalDifferential_chart toBaseX hi (c a) (hc a)
      (𝟙 (Spec (CommRingCat.of R))) (Category.comp_id _) e he
    exact ⟨_, _, conormalSheaf_isQuasicoherent (c a).schemeMap,
      chartDifferentials_isQuasicoherent (CommRingCat.of R) (c a).schemeMap, ⟨e⟩, ⟨b⟩, h a⟩

end HodgeAtoms
