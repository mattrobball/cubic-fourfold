module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_joint_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_joint_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_coordinate_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

set_option quotPrecheck false in
local notation "m(" f ")" => (id (α := St[schemeStack _] ⟶ St[schemeStack _]) (schemeStackMap f))
open CategoryTheory.Bicategory
attribute [local instance] smallEtaleHasDerivedCategory
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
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
theorem bigJFixed_loop_chart_test {B C D Q : StackInGroupoids.{0}}
    {q : St[C] ⟶ St[B]} {γ : St[D] ⟶ St[B]}
    (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    (E : RelativeDmCotangentPresentation v₀)
    (hK : (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack).IsLE (-1))
    {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {R : CommRingCat.{0}} {t : St[schemeStack (Spec R)] ⟶ St[Q]}
    (W : BigJFixedMarkedChart A r t)
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    (y : h ≫ q ≅ A.family.left ≫ g)
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    (U₀ : BigJFixedChartModel A c e W) (O : BigJFixedOriginModel U₀) (w₀ : W₀[U₀,O,E,hK])
    (η : p ≅ p) (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (G : RelativeDmCotangentPresentation (p ≫ γ)) (B₀ : RelativeDmCotangentPresentation (r ≫ v₀))
    {K : DerivedCategory (DifferentialStackModules Q)} (k : K ⟶ G.cotangentObject hQ hB)
    {S₀ : Scheme.{0}} (f₀ : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S₀ (ULift.{0} (Fin 1))).X.left))
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) :
    let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
    let j := r ≫ l
    let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
    let v : St[schemeStack A.chart.curve] ⟶ St[A.total.X] := A.chart.toCurve
    let l' : St[schemeStack A.chart.base] ⟶ St[A.base.X] := A.chart.toBase
    ∀ (b : p ≫ γ ≅ (r ≫ l ≫ π) ≫ g)
      (D : (v ≫ h) ≫ q ≅ m(A.chart.family) ≫ (l' ≫ g)),
    (∀ V x, cellAt D.hom V x = cellAt y.hom V (fib[v,V].obj x) ≫ fib[g,V].map (cellAt c.hom V x)) →
    ∀ ε : sm((𝟙 (Spec R) ≫ W.a ≫ A.inclusion);Spec R,A.chart.curve) ≫ (v ≫ h) ≅ sm((𝟙 (Spec R) ≫ W.a ≫ A.inclusion);Spec R,A.chart.curve) ≫ (v ≫ h),
    (∀ V x (m : fib[schemeStackMap (𝟙 (Spec R) ≫ W.a ≫ A.inclusion),V].obj x ⟶
        fib[schemeStackMap A.inclusion,V].obj (fib[schemeStackMap W.a,V].obj x)),
      let z := fib[t,V].obj x
      let α := fib[h,V].map (fib[v,V].map m ≫ cellAt e.inv V (fib[schemeStackMap W.a,V].obj x) ≫
        fib[l,V].map (cellAt W.ζ.hom V x))
      (fib[q,V].map α ≫ cellAt y.hom V (fib[j,V].obj z) ≫ cellAt b.inv V z) ≫
        fib[γ,V].map (cellAt η.inv V z) =
      fib[q,V].map (cellAt ε.hom V x) ≫ fib[q,V].map α ≫
        cellAt y.hom V (fib[j,V].obj z) ≫ cellAt b.inv V z) →
    ∀ L : BigJFixedSmoothJoint A U₀ U₀ (𝟙 _) (𝟙 _) q (l' ≫ g) (v ≫ h) D ε,
    let t' := m(L.E) ≫ t
    let z := ((t'.vcomp f₀).app ⟨op (Spec L.T)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
    (Scheme.ΓSpecIso L.T).inv (L.k L.m) = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S₀ χ) →
    let σ := derivedUnitAction (Z := Q) (dmMonomialEndo f₀ χ) K
    let P := dmStackDerivedPullback t' hQ DM[Spec L.T]
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack (Spec L.T))) (-1)
    let a := bigJFixed_loop_map hQ hB hB (𝟙 _) ((λ_ (p ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ _).symm) G G
    let f := bigJFixed_loop_map hQ hB A.baseDM.1.isAlgebraicStack g ((λ_ (p ≫ γ)) ≪≫ b) G B₀
    (∃ x, k ≫ f = x ≫ (RelativeDmCotangentDescent A.nodesDM.1 hQ A.baseDM.1.isAlgebraicStack A.baseDM.1.isAlgebraicStack v₀ (r ≫ v₀) r (𝟙 _) (ρ_ (r ≫ v₀)).symm E B₀).val) →
    H.map (P.map (k ≫ a ≫ f)) = H.map (P.map (σ ≫ k ≫ f)) := by
  intro l j π v l' b D hd ε hε L t' z hr₀ σ P H a f hr
  let J : RelativeDmCotangentPresentation (show St[schemeStack (Spec L.T)] ⟶ St[schemeStack (Spec (.of (↥L.L)))] from schemeStackMap (Spec.map (CommRingCat.ofHom L.k))) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas DM[Spec L.T] (DM[Spec (.of (↥L.L))]).isAlgebraicStack (schemeStackSmoothAtlas (Spec (.of (↥L.L))))
  obtain ⟨c₁,c₂,F,δ,hd',hF⟩ := bigJFixed_loop_joint_local E hK U₀ O w₀ L J
  have legs := bigJFixed_loop_joint_square W y U₀ O η b D hd ε hε L
  have := L.he
  have := U₀.hb
  have := L.et₁
  have ht' := compositionRepresentableEtale _ _ (schemeStackMap_representableEtale L.E) ht
  have hb := compositionRepresentableSmooth _ _
    (schemeStackMap_isRepresentableWith_smooth (Spec.map (CommRingCat.ofHom L.φ₁)))
    (isRepresentableWith_smooth_of_etale (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale U₀.b) A.etale))
  exact bigJFixed_loop_coordinate_test (T := L.T) (Y := schemeStack (Spec (.of (↥U₀.P))))
    (R := schemeStack (Spec (.of (↥L.L)))) A.nodesDM.1 hQ DM[Z₀ U₀] A.baseDM.1.isAlgebraicStack
    (DM[Spec (.of (↥U₀.P))]).isAlgebraicStack (DM[Spec (.of (↥L.L))]).isAlgebraicStack
    (w := schemeStackMap (j₀ U₀)) (s := schemeStackMap (Spec.map (CommRingCat.ofHom L.k)))
    (j := schemeStackMap ((L.E ≫ 𝟙 _) ≫ U₀.a))
    (φ₁ := schemeStackMap (Spec.map (CommRingCat.ofHom L.φ₁)))
    (φ₂ := schemeStackMap (Spec.map (CommRingCat.ofHom L.φ₂)))
    O.B c₁ c₂ E B₀ (BigJFixedOriginFrame.J w₀) J hB (whiskerRightIso η γ) b legs ht' hb G k f₀ χ δ (L.k L.m) hd' hr₀ hr F hF
end HodgeAtoms.Stack
