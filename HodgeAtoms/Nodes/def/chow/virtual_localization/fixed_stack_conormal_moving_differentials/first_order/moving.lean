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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.conormal_data_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.conormal_exact_of_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.conormal_qc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.equivariant
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.moving_of_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.fixed_chart_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.affine_charts_cover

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

attribute [local irreducible] HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension in
/-- Let `F` be a closed substack of `X` with the trivial action of the split torus and an equivariant
inclusion, and suppose that on every Cartesian chart each nearby point isomorphic to its translates
lies on `F`. Then the conormal differential identifies the conormal module of `F` with the moving part
of the restricted differentials of `X`. -/
theorem coherentFixedConormal_moving_of_fixedCharts {k : Type u} [Field k] {r : ℕ}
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
    (hfactor : ∀ c : RelativeDifferentialChart (f := i.left) (hX := hF) (hY := hX),
      IsDmCartesianChart c → IsAffine c.target.U →
      ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ Chart(c.target, (OnBase X).toBase)),
      Nonempty (Cell(schemeStack (Tor(k, r).X ⊗ T).left, (OnBase X).X;
        sch(snd _ _ ≫ x).vcomp c.target.toX, sch(Tor(k, r).X ◁ x).vcomp
          (GLift(Tor(k, r), X, c.target).vcomp (coherentActionMorphism A).left))) →
      Set.range x.left ⊆ Set.range c.schemeMap →
      ∃ g : T.left ⟶ c.source.U, g ≫ c.schemeMap = x.left) :
    let D := coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF
    ∃ (qc : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) D.differentials)
      (u : D.conormal ≅ moduleMovingSubsheaf r F hF D.differentials qc D.differentialsLinearization),
      u.hom ≫ moduleMovingSubsheafInclusion r F hF D.differentials qc D.differentialsLinearization =
        D.differential := by
  intro D
  have hqc := coherentFixedConormalDifferential_isQuasicoherent A α i e vertical hi hF hX hGF hGX hGGF
  have hD := coherentFixedConormalDifferential_spec A α i e vertical hi hF hX hGF hGX hGGF
  have hEq := coherentFixedConormalDifferential_isEquivariant r A α i e vertical hi hF hX hGF hGX hGGF
  refine Exists.elim (exists_affine_cartesianCharts_cover i.left hi hF hX) fun J h => ?_
  refine Exists.elim h fun c h => ?_
  have hcover : ∀ (D : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction Tor(k, r) F)
        hGF hGGF)
      (_ : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D)
      (_ : IsEquivariantModuleHom r F hF D.conormalLinearization D.differentialsLinearization
        D.differential)
      (qcC : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) D.conormal)
      (qcM : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) D.differentials),
      ∀ U : AffineEtaleChart (OnBase F).X,
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor)
        (g : ∀ k : I, W k ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage (OnBase F).X.toSchPseudofunctor U.object ∧
        (∀ k : I, ∀ s : D.conormal.val.obj (op (W k)),
          (moduleWeightProjector r F hF D.conormal qcC D.conormalLinearization 1).val.app
            (op (W k)) s = 0) ∧
        (∀ k : I, Function.Injective (D.differential.val.app (op (W k)))) ∧
        (∀ k : I, ∀ t : D.differentials.val.obj (op (W k)),
          (moduleWeightProjector r F hF D.differentials qcM D.differentialsLinearization 1).val.app
            (op (W k)) t = 0 →
          ∃ s : D.conormal.val.obj (op (W k)), D.differential.val.app (op (W k)) s = t) := by
    intro D hD hEq qcC qcM
    refine Exists.elim (isCoherentFixedConormal_exists_eq A α i e vertical hF hX hGF hGX hGGF D hD)
      fun cl h' => ?_
    refine Exists.elim h' fun dl h' => ?_
    have hLin := h'.2
    obtain rfl := h'.1
    have hcomm := (splitTorus_moduleWeightProjectors r F hF).2.2.1 qcC qcM cl dl _ hEq 1
    exact conormal_exact_etaleCover_of_family (OnBase X).toBase i.left hi hF hX
      (dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i.left (OnBase X).toBase) _ _
      hcomm c h.1 (fun a => (h.2 a).1) (fun a => (h.2 a).2) fun a =>
        conormal_exact_of_fixedChart A α i e vertical hi hF hX hsep hGF hGX hGGF cl dl hLin qcM (c a)
          (h.2 a).1 (h.2 a).2 (hfactor (c a) (h.2 a).1 (h.2 a).2) _ hcomm
  have h := (coherentFixedConormal_moving_of_etaleCover r A α i e vertical hi hF hX hGF hGX hGGF hqc.1
    hqc.2 (hcover D hD hEq hqc.1 hqc.2)).2.2.2
  refine Exists.elim h fun u h => ?_
  refine Exists.elim h fun _ h => ?_
  exact ⟨hqc.2, u, h.1⟩

end HodgeAtoms
