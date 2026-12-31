module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_chart_cover
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open CategoryTheory.Functor.Monoidal
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
local notation "Oet[" X "]" => structureSheafCommRing (St[X])
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := St[Y]) (G := St[X])) f g

variable {C M : StackOver Ground} {π : StackOver.Hom C M}
    {A : GWSmoothingAmbient π}
local notation "Z₀" U => pullback (BigJFixedChartModel.g U) A.inclusion
local notation "s₀" U => pullback.snd (BigJFixedChartModel.g U) A.inclusion
local notation "n₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ (id (α := St[schemeStack A.locus] ⟶ St[A.nodes.X]) A.toNodes)
local notation "y₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ sm(A.inclusion;A.locus,A.chart.curve)
local notation "j₀" U => (BigJFixedChartModel.l U ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {BigJFixedChartModel.r U}))))
set_option quotPrecheck false in
local notation "v₀" => ((show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≫ (show St[A.total.X] ⟶ St[A.base.X] from A.family.left))
set_option quotPrecheck false in
local notation "b₀" U => sm(BigJFixedChartModel.b U;Spec (BigJFixedChartModel.P U),A.chart.base) ≫
  (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)
set_option quotPrecheck false in
local notation "W₀[" U "," O "," E "," hK "]" => BigJFixedAffineFrame A.nodesDM.1 A.baseDM.1.isAlgebraicStack v₀ E
  hK (BigJFixedChartModel.P U) (BigJFixedChartModel.r U) (Z₀ U) (n₀ U) (b₀ U)
  (BigJFixedChartModel.l U) (bigJFixed_origin_unwrap (show St[schemeStack (Z₀ U)] ⟶ St[schemeStack (Spec (BigJFixedChartModel.P U))] from schemeStackMap (j₀ U)) (BigJFixedOriginModel.B O))
set_option cleanup.letToHave false in
/-- Choose the Cartesian cells and a full family of normalized origin
frames on an affine étale cover of the marked test. -/
theorem bigJFixed_smoothing_family (E : RelativeDmCotangentPresentation v₀)
    (hK : (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack).IsLE (-1))
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q) (z : St[Q] ⟶ St[A.nodes.X]) :
    ∃ (c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase))
    (e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve))
    (_hc : IsTwoCartesianWithCell (F := A.total.X) (X := A.base.X)
      (F' := schemeStack A.chart.curve) (X' := schemeStack A.chart.base)
      A.family.left A.chart.toBase A.chart.toCurve (schemeStackMap A.chart.family) c)
    (I : Type) (B : I → CommRingCat.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (B i))) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i)),
    (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (Spec (B i)), t i, ht i⟩) ∧
    ∃ (H : ∀ i, BigJFixedMarkedChart A z (t i))
      (D : ∀ i, BigJFixedChartModel A c e (H i)) (O : ∀ i, BigJFixedOriginModel (D i)),
      Nonempty (∀ i, W₀[(D i),(O i),E,hK]) := by
  have hchartCart : IsTwoCartesian A.chart.toCurve (schemeStackMap A.chart.family)
      A.family.left A.chart.toBase :=
    ⟨A.chart.cartesian.square, A.chart.cartesian.apex_eq,
      A.chart.cartesian.fst_heq, A.chart.cartesian.snd_heq⟩
  obtain ⟨c,hc⟩ := exists_twoCartesianCell hchartCart
  obtain ⟨e,_⟩ := exists_twoCartesianCell A.nodeSquare
  obtain ⟨I,B,t,ht,cov,h⟩ := bigJFixed_marked_chart_cover A c e hc hQ z
  let H := fun i => (h i).choose
  have hH : ∀ i, Nonempty (BigJFixedChartModel A c e (H i)) := fun i => (h i).choose_spec
  clear_value H
  let D := fun i => (hH i).some
  clear_value D
  let O := fun i => (bigJFixed_origin_model (D i)).some
  refine ⟨c,e,hc,I,B,t,ht,cov,H,D,O,⟨fun i => ?_⟩⟩
  exact (bigJFixed_origin_basis E hK (D i) (O i)).some
end HodgeAtoms.Stack
