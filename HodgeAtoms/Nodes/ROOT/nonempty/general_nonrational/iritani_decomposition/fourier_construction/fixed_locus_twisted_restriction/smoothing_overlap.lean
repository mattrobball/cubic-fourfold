module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_test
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
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R₁ R₂ : CommRingCat.{0}}
    {t₁ : St[schemeStack (Spec R₁)] ⟶ St[Q]} {t₂ : St[schemeStack (Spec R₂)] ⟶ St[Q]}
    {H₁ : BigJFixedMarkedChart A z t₁} {H₂ : BigJFixedMarkedChart A z t₂}
    {U₁ : BigJFixedChartModel A c e H₁} {U₂ : BigJFixedChartModel A c e H₂}
    {S : Scheme.{0}} {g₁ : S ⟶ Spec R₁} {g₂ : S ⟶ Spec R₂}
    {η : sm(g₁ ≫ H₁.a ≫ A.inclusion;S,A.chart.curve) ≫
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≅
      sm(g₂ ≫ H₂.a ≫ A.inclusion;S,A.chart.curve) ≫
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
local notation "Z₀" U => pullback (BigJFixedChartModel.g U) A.inclusion
local notation "s₀" U => pullback.snd (BigJFixedChartModel.g U) A.inclusion
local notation "n₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ (id (α := St[schemeStack A.locus] ⟶ St[A.nodes.X]) A.toNodes)
local notation "y₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ sm(A.inclusion;A.locus,A.chart.curve)
local notation "j₀" U => (BigJFixedChartModel.l U ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {BigJFixedChartModel.r U}))))
local notation "m(" f ")" => (id (α := St[schemeStack _] ⟶ St[schemeStack _]) (schemeStackMap f))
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
seal Sheaf.modulePullback modulePullbackMonoidal structureSheafCommRing inducedEtaleRingedToposMorphism in
/-- A pair of marked origin frames admits simultaneous pointed coordinates
with the prescribed descent comparison and its normalized multiplier. -/
theorem bigJFixed_smoothing_overlap
    (E : RelativeDmCotangentPresentation v₀)
    (hK : (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack).IsLE (-1))
    (hQ : IsDeligneMumford Q)
    (O₁ : BigJFixedOriginModel U₁) (O₂ : BigJFixedOriginModel U₂)
    (w₁ : W₀[U₁,O₁,E,hK]) (w₂ : W₀[U₂,O₂,E,hK])
    (hc : IsTwoCartesianWithCell (F := A.total.X) (X := A.base.X)
      (F' := schemeStack A.chart.curve) (X' := schemeStack A.chart.base)
      A.family.left A.chart.toBase A.chart.toCurve (schemeStackMap A.chart.family) c)
    {R : CommRingCat.{0}} (f : Spec R ⟶ Spec R₁) (g : Spec R ⟶ Spec R₂)
    [Etale f] [Etale g] (α : m(f) ≫ t₁ ≅ m(g) ≫ t₂) (x : Spec R) :
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj
      (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack)
    let L' := (P(E[z,A.nodesDM.1,hQ])).obj L
    let e₁ := bigJFixed_origin_trivialization A.nodesDM.1 hQ (Z₀ U₁) R₁ (n₀ U₁) z U₁.a t₁ O₁.ν L w₁.f
    let e₂ := bigJFixed_origin_trivialization A.nodesDM.1 hQ (Z₀ U₂) R₂ (n₀ U₂) z U₂.a t₂ O₂.ν L w₂.f
    ∃ (P : CommRingCat.{0}) (v : Spec P ⟶ Spec R) (y : Spec P),
    Etale v ∧ v y = x ∧
    ∃ β : m(v ≫ f) ≫ t₁ ≅ m(v ≫ g) ≫ t₂,
    β ≪≫ (eqToIso (congrArg (fun h : St[schemeStack (Spec P)] ⟶ St[schemeStack (Spec R₂)] => h ≫ t₂)
      (schemeStackMap_comp_eq v g)) ≪≫ (α_ m(v) m(g) t₂)) =
    (eqToIso (congrArg (fun h : St[schemeStack (Spec P)] ⟶ St[schemeStack (Spec R₁)] => h ≫ t₁)
      (schemeStackMap_comp_eq v f)) ≪≫ (α_ m(v) m(f) t₁)) ≪≫ (m(v) ◁ᵢ α) ∧
    ∃ (D : CommRingCat.{0}) (_ : Algebra P D) (τ : D →ₐ[P] P)
      (m₁ : H₁.B →+* D) (m₂ : H₂.B →+* D) (a b c d : D),
    let _ := H₁.alg
    let _ := H₂.alg
    let h₁ := Spec.map (CommRingCat.ofHom m₁)
    let h₂ := Spec.map (CommRingCat.ofHom m₂)
    let r := Spec.algebraMap P D
    Etale h₁ ∧ Etale h₂ ∧ (h₁ ≫ H₁.k) ≫ H₁.s = r ≫ v ≫ f ∧
      (h₂ ≫ H₂.k) ≫ H₂.s = r ≫ v ≫ g ∧
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ h₁ = (v ≫ f) ≫ Spec.map (CommRingCat.ofHom H₁.σ.toRingHom) ∧
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ h₂ = (v ≫ g) ≫ Spec.map (CommRingCat.ofHom H₂.σ.toRingHom) ∧
      m₂ H₂.x = a*m₁ H₁.x + b*m₁ H₁.y ∧
      m₂ H₂.y = c*m₁ H₁.x + d*m₁ H₁.y ∧ τ (a*c) = 0 ∧ τ (b*d) = 0 ∧
    let F := E[schemeStackMap (v ≫ f),DM[Spec R₁],DM[Spec P]]
    let G := E[schemeStackMap (v ≫ g),DM[Spec R₂],DM[Spec P]]
    let P₁ := modulePullback.{1} _ _ F
    let P₂ := modulePullback.{1} _ _ G
    letI := modulePullbackMonoidal _ _ F
    letI := modulePullbackMonoidal _ _ G
    let c₁ := etaleModuleCompIso t₁ (schemeStackMap (v ≫ f)) hQ DM[Spec R₁] DM[Spec P]
    let c₂ := etaleModuleCompIso t₂ (schemeStackMap (v ≫ g)) hQ DM[Spec R₂] DM[Spec P]
    let m := etaleModuleTwoIso β hQ DM[Spec P]
    (∃ δ : 𝟙_ Mod[schemeStack (Spec P)] ⟶ 𝟙_ _,
      (εIso P₂).hom ≫ P₂.map e₂.hom = δ ≫ (εIso P₁).hom ≫ P₁.map e₁.hom ≫
        c₁.inv.app L' ≫ m.hom.app L' ≫ c₂.hom.app L' ∧
        let u := τ (a*d+b*c)
        let W : AlgebraicSpaceEtaleObject (schemeStack (Spec P)).toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj (Spec P),𝟙 (schemeStack (Spec P)).toSchPseudofunctor,
            isRepresentableWith_strongTrans_id (U := Spec P) (P := @Etale) (fun _ => inferInstance)⟩
        let z := (representedGlobalSectionsEvaluation (Spec P)).symm ((Scheme.ΓSpecIso P).inv u)
        δ.val.app (op W) (1 : Oet[schemeStack (Spec P)].obj.obj (op W)) =
          chartRingSection (schemeStack (Spec P)) W z) ∧
        let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec D)⟩
        let x : St[schemeStack (Spec P)].obj V := ⟨⟨Spec.algebraMap P D⟩⟩
        let X₁ : St[schemeStack H₁.D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom m₁) ≫ H₁.k⟩⟩
        let X₂ : St[schemeStack H₂.D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom m₂) ≫ H₂.k⟩⟩
        let x₁ : St[schemeStack (Spec (R₁))].obj V := ⟨⟨Spec.algebraMap P D ≫ v ≫ f⟩⟩
        let x₂ : St[schemeStack (Spec (R₂))].obj V := ⟨⟨Spec.algebraMap P D ≫ v ≫ g⟩⟩
        ∃ b : fib[A.chart.toCurve,V].obj (fib[schemeStackMap H₁.d,V].obj X₁) ⟶
          fib[A.chart.toCurve,V].obj (fib[schemeStackMap H₂.d,V].obj X₂),
        ∀ (r₁ : fib[schemeStackMap H₁.s,V].obj X₁ ⟶ x₁) (r₂ : fib[schemeStackMap H₂.s,V].obj X₂ ⟶ x₂),
          cellAt H₁.χ.hom V X₁ ≫
            fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap H₁.a,V].map r₁))) ≫
            fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt H₁.ζ.hom V x₁) ≫
              fib[A.inc.left,V].map (fib[z,V].map (cellAt β.hom V x))) =
          fib[A.family.left,V].map b ≫ cellAt H₂.χ.hom V X₂ ≫
            fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap H₂.a,V].map r₂))) ≫
            fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt H₂.ζ.hom V x₂)) := by
  intro L L' e₁ e₂
  obtain ⟨η,p₁,p₂,Y,β,⟨y,hy⟩,hb,hη,hβ⟩ := bigJFixed_smoothing_refine U₁ U₂ hc α x
  have h₁ := bigJFixed_origin_transition E hK hQ O₁ O₂ w₁ w₂ Y α p₁ p₂ hη β hβ
  have h₂ := bigJFixed_origin_affine Y α p₁ p₂ hη β hβ
  exact ⟨Y.T,Y.E,y,Y.he,hy,β,hb,Y.V,Y.alg,Y.τ,Y.m₁,Y.m₂,Y.a,Y.b,Y.c₀,Y.d,
    Y.em₁,Y.em₂,Y.hs₁,Y.hs₂,Y.hσ₁,Y.hσ₂,Y.hx,Y.hy,Y.hac,Y.hbd,h₁,h₂⟩
end HodgeAtoms.Stack
