module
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

/-- View a comparison of composites written with explicitly typed arrows
as the same comparison on the underlying morphisms. -/
abbrev bigJFixed_origin_square {X Y Z W : StackInGroupoids.{0}}
    (a : St[X] ⟶ St[Y]) (b : St[Y] ⟶ St[W]) (c : St[X] ⟶ St[Z]) (d : St[Z] ⟶ St[W])
    (s : id a ≫ id b ≅ id c ≫ id d) : a ≫ b ≅ c ≫ d := s

/-- Forget the explicit type annotations on the two test maps. -/
abbrev bigJFixed_origin_twist {X Y Z W : StackInGroupoids.{0}}
    {a : St[X] ⟶ St[Y]} {b : St[Y] ⟶ St[W]} {c : St[X] ⟶ St[Z]} {d : St[Z] ⟶ St[W]}
    (s : id a ≫ b ≅ id c ≫ d) : a ≫ b ≅ c ≫ d := s

set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- Transporting the normalized frames across a joint model gives the
mixed coefficient of its pointed coordinate change on the affine test. -/
theorem bigJFixed_origin_transition
    (E : RelativeDmCotangentPresentation v₀)
    (hK : (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack).IsLE (-1))
    (hQ : IsDeligneMumford Q)
    (O₁ : BigJFixedOriginModel U₁) (O₂ : BigJFixedOriginModel U₂)
    (w₁ : W₀[U₁,O₁,E,hK]) (w₂ : W₀[U₂,O₂,E,hK])
    (J : BigJFixedJointModel A U₁ U₂ g₁ g₂ η)
    (ξ : m(g₁) ≫ t₁ ≅ m(g₂) ≫ t₂)
    (p₁ : m(g₁) ≫ (m(H₁.a) ≫ m(A.inclusion)) ≅ m(g₁ ≫ H₁.a ≫ A.inclusion))
    (p₂ : m(g₂) ≫ (m(H₂.a) ≫ m(A.inclusion)) ≅ m(g₂ ≫ H₂.a ≫ A.inclusion))
    (hη : ∀ V u,
      fib[A.inc.left,V].map (fib[z,V].map (cellAt ξ.hom V u)) ≫
        fib[A.inc.left,V].map (cellAt H₂.ζ.inv V (fib[schemeStackMap g₂,V].obj u)) ≫
        cellAt e.hom V (fib[schemeStackMap H₂.a,V].obj (fib[schemeStackMap g₂,V].obj u)) ≫
        fib[A.chart.toCurve,V].map (cellAt p₂.hom V u) =
      (fib[A.inc.left,V].map (cellAt H₁.ζ.inv V (fib[schemeStackMap g₁,V].obj u)) ≫
        cellAt e.hom V (fib[schemeStackMap H₁.a,V].obj (fib[schemeStackMap g₁,V].obj u)) ≫
        fib[A.chart.toCurve,V].map (cellAt p₁.hom V u)) ≫ cellAt η.hom V u)
    (β : m(J.E ≫ g₁) ≫ t₁ ≅ m(J.E ≫ g₂) ≫ t₂)
    (hβ : ∀ V x, ∃ (i : fib[schemeStackMap (J.E ≫ g₁),V].obj x ⟶
        fib[schemeStackMap g₁,V].obj (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x)))
        (j : fib[schemeStackMap (J.E ≫ g₂),V].obj x ⟶
        fib[schemeStackMap g₂,V].obj (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x))),
        cellAt β.hom V x ≫ fib[t₂,V].map j = fib[t₁,V].map i ≫
          cellAt ξ.hom V (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x))) :
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj
      (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack)
    let L' := (P(E[z,A.nodesDM.1,hQ])).obj L
    let e₁ := bigJFixed_origin_trivialization A.nodesDM.1 hQ (Z₀ U₁) R₁ (n₀ U₁) z U₁.a t₁ O₁.ν L w₁.f
    let e₂ := bigJFixed_origin_trivialization A.nodesDM.1 hQ (Z₀ U₂) R₂ (n₀ U₂) z U₂.a t₂ O₂.ν L w₂.f
    let _ := J.alg
    let F := E[schemeStackMap (J.E ≫ g₁),DM[Spec R₁],DM[Spec J.T]]
    let G := E[schemeStackMap (J.E ≫ g₂),DM[Spec R₂],DM[Spec J.T]]
    let P₁ := modulePullback.{1} _ _ F
    let P₂ := modulePullback.{1} _ _ G
    letI := modulePullbackMonoidal _ _ F
    letI := modulePullbackMonoidal _ _ G
    let c₁ := etaleModuleCompIso t₁ (schemeStackMap (J.E ≫ g₁)) hQ DM[Spec R₁] DM[Spec J.T]
    let c₂ := etaleModuleCompIso t₂ (schemeStackMap (J.E ≫ g₂)) hQ DM[Spec R₂] DM[Spec J.T]
    let m := etaleModuleTwoIso β hQ DM[Spec J.T]
    ∃ δ : 𝟙_ Mod[schemeStack (Spec J.T)] ⟶ 𝟙_ _,
      (εIso P₂).hom ≫ P₂.map e₂.hom = δ ≫ (εIso P₁).hom ≫ P₁.map e₁.hom ≫
        c₁.inv.app L' ≫ m.hom.app L' ≫ c₂.hom.app L' ∧
        let u := J.τ (J.a*J.d+J.b*J.c₀)
        let W : AlgebraicSpaceEtaleObject (schemeStack (Spec J.T)).toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj (Spec J.T),𝟙 (schemeStack (Spec J.T)).toSchPseudofunctor,
            isRepresentableWith_strongTrans_id (U := Spec J.T) (P := @Etale) (fun _ => inferInstance)⟩
        let z := (representedGlobalSectionsEvaluation (Spec J.T)).symm ((Scheme.ΓSpecIso J.T).inv u)
        δ.val.app (op W) (1 : Oet[schemeStack (Spec J.T)].obj.obj (op W)) =
          chartRingSection (schemeStack (Spec J.T)) W z := by
  intro L L' e₁ e₂ alg F G P₁ P₂ c₁ c₂ m
  obtain ⟨r₁,r₂,α,hα⟩ := bigJFixed_origin_pair O₁ O₂ J
  obtain ⟨η₁,η₂,δ,hδ⟩ := bigJFixed_origin_base O₁ O₂ J r₁ r₂ α hα
  obtain ⟨ρ₁,ρ₂,hρ⟩ := bigJFixed_origin_test O₁ O₂ J r₁ r₂ α hα ξ p₁ p₂ hη β hβ
  obtain ⟨d,heq,hd⟩ := bigJFixed_origin_transport A.nodesDM.1 A.baseDM.1.isAlgebraicStack v₀ E hK
    U₁.r (Z₀ U₁) (n₀ U₁) (b₀ U₁) U₁.l (bigJFixed_origin_unwrap _ O₁.B) w₁
    U₂.r (Z₀ U₂) (n₀ U₂) (b₀ U₂) U₂.l (bigJFixed_origin_unwrap _ O₂.B) w₂
    J.t J.W J.l J.reg J.hl J.m J.φ₁ J.hφ₁ J.h₁ J.hh₁ J.θ₁ J.hθ₁
    (bigJFixed_origin_square _ _ _ _ η₁) J.φ₂ J.hφ₂ J.h₂ J.hh₂ J.θ₂ J.hθ₂
    (bigJFixed_origin_square _ _ _ _ η₂) J.et₂ J.eθ₂ (bigJFixed_origin_twist α).symm (bigJFixed_origin_twist δ) hδ
    Q hQ z R₁ R₂ J.T U₁.a U₂.a J.v (J.E ≫ g₁) (J.E ≫ g₂) t₁ t₂
    (bigJFixed_origin_unwrap _ O₁.ν) (bigJFixed_origin_unwrap _ O₂.ν)
    (bigJFixed_origin_twist β) (bigJFixed_origin_square _ _ _ _ ρ₁) (bigJFixed_origin_square _ _ _ _ ρ₂) hρ J.k J.hk
  refine ⟨d,heq,?_⟩
  rw [J.hm] at hd
  exact hd
end HodgeAtoms.Stack
