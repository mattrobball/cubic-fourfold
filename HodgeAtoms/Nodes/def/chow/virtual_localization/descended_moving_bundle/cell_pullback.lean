module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


theorem cell_pullback_comm {F Q P : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {p₁ p₂ : StackInGroupoids.Hom P F}
    (cell : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (N : StackFiniteLocallyFreeModule Q)
    {x y : P.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y)
    {T S : Scheme.{u}} {i : y.base ⟶ T} {k : x.base ⟶ S} {b : S ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion k]
    (sq : IsPullback k a.base b i)
    (sy : IsPullback i (squareCellComponent p₁ t p₂ t cell y).base (𝟙 T) i)
    (sx : IsPullback k (squareCellComponent p₁ t p₂ t cell x).base (𝟙 S) k)
    (q : (N.pullback ((CoGrothendieck.map t).obj ((CoGrothendieck.map p₂).obj y))).dual.obj ⟶
      i.conormal.obj) :
    let M₁ := stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback t N)
    let M₂ := stackFiniteLocallyFree_pullback p₂ (stackFiniteLocallyFree_pullback t N)
    let u := squareCellComponent p₁ t p₂ t cell x
    let v := squareCellComponent p₁ t p₂ t cell y
    (dualPullbackIsoOfIso a.base (M₁.pullback y) (M₁.pullback x)
      (stackFiniteLocallyFree_trans M₁ a)).inv ≫
      (Scheme.Modules.pullback a.base).map
        ((dualPullbackIsoOfIso v.base _ _ (stackFiniteLocallyFree_trans N v)).inv ≫
         (Scheme.Modules.pullback v.base).map q ≫ conormalCartesianMap sy) ≫
      conormalCartesianMap sq =
    (dualPullbackIsoOfIso u.base _ _ (stackFiniteLocallyFree_trans N u)).inv ≫
      (Scheme.Modules.pullback u.base).map
        ((dualPullbackIsoOfIso a.base (M₂.pullback y) (M₂.pullback x)
          (stackFiniteLocallyFree_trans M₂ a)).inv ≫
         (Scheme.Modules.pullback a.base).map q ≫ conormalCartesianMap sq) ≫
      conormalCartesianMap sx := by
  intro M₁ M₂ u v
  let a₁ := (CoGrothendieck.map t).map ((CoGrothendieck.map p₁).map a)
  let a₂ := (CoGrothendieck.map t).map ((CoGrothendieck.map p₂).map a)
  have hn : a₁ ≫ v = u ≫ a₂ := squareCellComponent_naturality p₁ t p₂ t cell a
  have both : IsPullback k (a₁ ≫ v).base b i := by
    change IsPullback k (a.base ≫ (squareCellComponent p₁ t p₂ t cell y).base) b i
    rw [squareCellComponent_base]
    change IsPullback k (a.base ≫ 𝟙 y.base) b i
    rw [Category.comp_id]
    exact sq
  dsimp only [M₁, M₂]
  simp only [stackFiniteLocallyFree_trans_pullback]
  exact (dual_to_conormal_pullback_comp N a₁ v sy sq (a₁ ≫ v) rfl
    (Category.comp_id b).symm both q).trans
    (dual_to_conormal_pullback_comp N u a₂ sq sx (a₁ ≫ v) hn (Category.id_comp b).symm both q).symm

end HodgeAtoms
