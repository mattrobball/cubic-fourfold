module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedInclusion
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack_isDM
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.isogeny_presheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.separated_isom_of_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_image.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.chart_cell_loop
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.fixed_of_chart_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.fixed_stage_point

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

/-- The action of the coordinate torus on the ambient stack. -/
local notation "CoordAct(" D ", " k ", " r ")" =>
  (((EquivariantDMStack.action (EquivariantFixedComponentData.space D)).restrictGroup
    (yonedaGrp.map (EquivariantFixedComponentData.isogeny D))).restrictGroup
      (yonedaGrp.map (Iso.hom (splitTorusOverSpecIso k (ULift.{0} (Fin r))))))

/-- Let `T` be a scheme with a map to an étale chart of the ambient stack of a fixed component. If
the resulting object over `T` is isomorphic to its translates by the coordinate torus, then it comes
from an object of the fixed stack. -/
theorem EquivariantFixedComponentData.exists_fixedStack_point_of_iso {k : Type} [Field k] {r : ℕ}
    (D : EquivariantFixedComponentData k r)
    (W : SchemeChartEtaleObjectData (OnBase D.space.stack).X.toSchPseudofunctor)
    (T : Over (Spec (CommRingCat.of k)))
    (x : T ⟶ Chart(W, (OnBase D.space.stack).toBase))
    (hx : Nonempty (Cell(schemeStack (Tor(k, r).X ⊗ T).left, (OnBase D.space.stack).X;
      sch(snd _ _ ≫ x).vcomp W.toX, sch(Tor(k, r).X ◁ x).vcomp
        (GLift(Tor(k, r), D.space.stack, W).vcomp
          (coherentActionMorphism (X := D.space.stack) CoordAct(D, k, r)).left)))) :
    letI := (torusReparametrizations_isFiltered D.torus.property).1
    ∃ z : D.fixedStackPresentation.stackOver.X.toSchPseudofunctor.obj ⟨op T.left⟩,
      Nonempty ((D.fixedStackPresentation.toOriginalOver.left.app ⟨op T.left⟩).toFunctor.obj z ≅
        (W.toX.app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk x.left))) := by
  obtain ⟨y, ⟨e⟩, n, hn⟩ := exists_loop_of_chart_cell D.space.stack CoordAct(D, k, r) W T x hx
  have hH : IsSplitTorusOver Tor(k, r) :=
    ⟨ULift.{0} (Fin r), inferInstance, ⟨Iso.refl _⟩⟩
  have h1 := splitTorus_essImage_of_loop hH D.space.stack D.space.isDM.1
    (fun U a b h P =>
      isSeparatedHom_isomToBase_of_hasSeparatedUnramifiedDiagonal _ D.diagonal a b h P)
    CoordAct(D, k, r) T y n hn
  rw [bigJFixed_fixed_image, bigJFixed_fixed_image] at h1
  let i : TorusReparametrizations D.torus.val := TorusReparametrizations.ofIsogeny D.isogeny
    ⟨ULift.{0} (Fin r), inferInstance,
      ⟨(splitTorusOverSpecIso k (ULift.{0} (Fin r))).symm⟩⟩ D.isIsogeny
  have hsrc : i.source = TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)) :=
    TorusReparametrizations.source_ofIsogeny _ _ _
  have hρ : HEq (i.presheafIso.inv ≫ i.overTarget) (yonedaGrp.map D.isogeny) :=
    (heq_of_eq (TorusReparametrizations.ofIsogeny_presheafIso_inv_overTarget
      D.isogeny _ D.isIsogeny)).trans (cast_heq _ _)
  have transport : ∀ {H₀ H : Grp (Over (Spec (CommRingCat.of k)))} (_ : H₀ = H)
      (φ₀ : yonedaGrp.obj H₀ ⟶ yonedaGrp.obj D.torus.val)
      (φ : yonedaGrp.obj H ⟶ yonedaGrp.obj D.torus.val) (_ : HEq φ₀ φ),
      ∃ τ : yonedaGrp.obj H₀ ⟶ yonedaGrp.obj H, τ ≫ φ = φ₀ := by
    intro H₀ H hH φ₀ φ hφ
    subst hH
    exact ⟨𝟙 _, (Category.id_comp _).trans (eq_of_heq hφ).symm⟩
  obtain ⟨τ, hτ⟩ := transport hsrc _ _ hρ
  let j := splitTorusOverSpecIso k (ULift.{0} (Fin r))
  have hj : yonedaGrp.map j.inv ≫ yonedaGrp.map j.hom = 𝟙 _ := by
    rw [← yonedaGrp.map_comp, j.inv_hom_id, yonedaGrp.map_id]
  have h2 := HomotopyFixedFiber.essImage_restrict _
    (i.presheafIso.hom ≫ τ ≫ yonedaGrp.map j.inv) i.overTarget (by
      change (i.presheafIso.hom ≫ τ ≫ yonedaGrp.map j.inv) ≫
        (𝟙 _ ≫ yonedaGrp.map j.hom) ≫ yonedaGrp.map D.isogeny = i.overTarget
      rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc (yonedaGrp.map j.inv),
        hj, Category.id_comp, hτ, Iso.hom_inv_id_assoc]) D.space.action T y h1
  obtain ⟨z, ⟨a⟩⟩ := D.exists_fixedStack_point_of_essImage i T y h2
  exact ⟨z, ⟨a ≪≫ e.symm⟩⟩

end HodgeAtoms
