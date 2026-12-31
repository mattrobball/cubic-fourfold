module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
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

variable {N B : StackInGroupoids.{0}} (hN : IsDeligneMumford N) (hB : IsAlgebraicStack B)
  (v : St[N] ⟶ St[B]) (E : RelativeDmCotangentPresentation v)
  (hK : (E.cotangentObject hN hB).IsLE (-1))
  (P₀ : CommRingCat.{0}) (r : P₀) (Z : Scheme.{0})
  (n : St[schemeStack Z] ⟶ St[N]) (b : St[schemeStack (Spec P₀)] ⟶ St[B])
  (l : Z ⟶ Spec (.of (P₀ ⧸ Ideal.span {r})))
  (e : n ≫ v ≅ (show St[schemeStack Z] ⟶ St[schemeStack (Spec P₀)] from schemeStackMap (l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r}))))) ≫ b)

/-- Origin frames indexed by the bundled coordinate ring of an affine chart. -/
abbrev BigJFixedAffineFrame := BigJFixedOriginFrame hN hB v E hK r Z n b l e


/-- A regular affine parameter with étale chart maps gives a normalized frame. -/
theorem bigJFixed_affine_basis (hr : IsSMulRegular P₀ r)
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b) (hl : Etale l) :
    Nonempty (BigJFixedAffineFrame hN hB v E hK P₀ r Z n b l e) :=
  bigJFixed_origin_frame hN hB v E hK r Z n b l e hr hn hb hl

/-- Transport a frame on the origin to its marked test. -/
def bigJFixed_origin_trivialization {N Q : StackInGroupoids.{0}} (hN : IsDeligneMumford N)
    (hQ : IsDeligneMumford Q) (Z : Scheme.{0}) (R : CommRingCat.{0})
    (n : St[schemeStack Z] ⟶ St[N]) (z : St[Q] ⟶ St[N]) (a : Spec R ⟶ Z)
    (t : St[schemeStack (Spec R)] ⟶ St[Q]) (ν : sm(a;Spec R,Z) ≫ n ≅ t ≫ z)
    (L : Mod[N]) (F : 𝟙_ Mod[schemeStack Z] ≅ (P(E[n,hN,DM[Z]])).obj L) :
    𝟙_ Mod[schemeStack (Spec R)] ≅ (P(E[t,hQ,DM[Spec R]])).obj ((P(E[z,hN,hQ])).obj L) :=
  let u := sm(a;Spec R,Z)
  let P₀ := modulePullback.{1} _ _ E[u,DM[Z],DM[Spec R]]
  letI := modulePullbackMonoidal.{1} _ _ E[u,DM[Z],DM[Spec R]]
  let κ := (etaleModuleCompIso n u hN DM[Z] DM[Spec R]).symm ≪≫
    etaleModuleTwoIso ν hN DM[Spec R] ≪≫ etaleModuleCompIso z t hN hQ DM[Spec R]
  (εIso P₀ ≪≫ P₀.mapIso F) ≪≫ κ.app L
/-- Read a Cartesian comparison using the underlying first arrow of its base leg. -/
abbrev bigJFixed_origin_unwrap {Z P B : StackInGroupoids.{0}} {y : St[Z] ⟶ St[B]}
    (j : St[Z] ⟶ St[P]) {b : St[P] ⟶ St[B]} (e : y ≅ id j ≫ b) : y ≅ j ≫ b := e

variable {C M : StackOver Ground} {π : StackOver.Hom C M}
    {A : GWSmoothingAmbient π}
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R : CommRingCat.{0}}
    {t : St[schemeStack (Spec R)] ⟶ St[Q]} {H : BigJFixedMarkedChart A z t}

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
/-- On the full origin of a marked chart the étale parameter comparison
gives a frame for the degree minus one relative cotangent module. -/
theorem bigJFixed_origin_basis (E : RelativeDmCotangentPresentation v₀)
    (hK : (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack).IsLE (-1)) (U : BigJFixedChartModel A c e H) (O : BigJFixedOriginModel U) :
    Nonempty (W₀[U,O,E,hK]) := by
  have := U.hg
  have := U.hb
  have hn := compositionRepresentableEtale _ _ (schemeStackMap_representableEtale (s₀ U))
    (bigJFixed_smoothing_atlas A).1
  have hb := compositionRepresentableEtale _ _ (schemeStackMap_representableEtale U.b) A.etale
  exact bigJFixed_affine_basis A.nodesDM.1 A.baseDM.1.isAlgebraicStack v₀ E
    hK U.P U.r (Z₀ U) (n₀ U) (b₀ U) U.l (bigJFixed_origin_unwrap (show St[schemeStack (Z₀ U)] ⟶ St[schemeStack (Spec U.P)] from schemeStackMap (j₀ U)) O.B) U.reg hn hb U.hl

end HodgeAtoms.Stack
