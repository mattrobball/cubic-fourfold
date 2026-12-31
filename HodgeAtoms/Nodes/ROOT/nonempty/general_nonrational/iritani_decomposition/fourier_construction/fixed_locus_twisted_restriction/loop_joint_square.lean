module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_pointwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_joint_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_legs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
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
open HodgeAtoms.DmSquare
local notation "m(" f ")" => (id (α := St[schemeStack _] ⟶ St[schemeStack _]) (schemeStackMap f))
open CategoryTheory.Bicategory
theorem bigJFixed_loop_joint_square {B C D Q : StackInGroupoids.{0}}
    {q : St[C] ⟶ St[B]} {γ : St[D] ⟶ St[B]}
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M} {A : GWSmoothingAmbient π₀}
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
    (U₀ : BigJFixedChartModel A c e W) (O : BigJFixedOriginModel U₀) (η : p ≅ p) :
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
    let w := m(U₀.l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {U₀.r}))))
    let b₀ := m(U₀.b) ≫ l'
    ∀ (c₁ : (m((L.E ≫ 𝟙 _) ≫ U₀.a)) ≫ w ≅ (m(Spec.map (CommRingCat.ofHom L.k))) ≫ (m(Spec.map (CommRingCat.ofHom L.φ₁))))
      (c₂ : (m((L.E ≫ 𝟙 _) ≫ U₀.a)) ≫ w ≅ (m(Spec.map (CommRingCat.ofHom L.k))) ≫ (m(Spec.map (CommRingCat.ofHom L.φ₂)))),
    Nonempty (BigJFixedLoopLegs (t := m(L.E) ≫ t) (r := r) (b := b₀)
      b O.B c₁ c₂ (whiskerRightIso η γ)) := by
  intro l j π v l' b D hd ε hε L w b₀ c₁ c₂
  let p₀ : m((𝟙 (Spec R) ≫ W.a ≫ A.inclusion)) ≅ m(W.a) ≫ m(A.inclusion) := eqToIso (by
    rw [Category.id_comp]; exact schemeStackMap_comp_eq _ _)
  let δ : (m((L.E ≫ 𝟙 _) ≫ U₀.a)) ≫ m(pullback.snd U₀.g A.inclusion) ≅ (m(L.E)) ≫ m(W.a) := eqToIso (by
    have hd : ((L.E ≫ 𝟙 _) ≫ U₀.a) ≫ pullback.snd U₀.g A.inclusion = L.E ≫ W.a := by
      rw [Category.comp_id,Category.assoc,← U₀.ha]
    exact (schemeStackMap_comp_eq _ _).symm.trans ((congrArg schemeStackMap hd).trans (schemeStackMap_comp_eq _ _)))
  obtain ⟨ν,M₀,hν⟩ := bigJFixed_loop_locus e δ W.ζ p₀
  let c' {φ : St[schemeStack (Spec L.L)] ⟶ St[schemeStack (Spec U₀.P)]}
      (c₀ : (m((L.E ≫ 𝟙 _) ≫ U₀.a)) ≫ w ≅ (m(Spec.map (CommRingCat.ofHom L.k))) ≫ φ) :=
    (α_ (m((L.E ≫ 𝟙 _) ≫ U₀.a)) (m(pullback.snd U₀.g A.inclusion) ≫ m(A.inclusion)) m(A.chart.family)) ≪≫ whiskerLeftIso (m((L.E ≫ 𝟙 _) ≫ U₀.a)) O.F ≪≫
      (α_ (m((L.E ≫ 𝟙 _) ≫ U₀.a)) w m(U₀.b)).symm ≪≫ whiskerRightIso c₀ m(U₀.b) ≪≫ α_ (m(Spec.map (CommRingCat.ofHom L.k))) φ m(U₀.b)
  obtain ⟨β,hβ⟩ := bigJFixed_loop_joint_base L M₀ (c' c₁) (c' c₂)
  refine bigJFixed_loop_legs (Y := schemeStack (Spec (.of (↥U₀.P))))
    (T := schemeStack (Spec (.of (↥L.T)))) (R := schemeStack (Spec (.of (↥L.L))))
    (π := π) (i := l) (v := v) (l := l') (r := r)
    (b := m(U₀.b)) y b O.B ν c₁ (c' c₁) c₂ (c' c₂) D O.E c O.F
    O.hB hd (fun _ _ _ => ⟨fun _ _ => Discrete.hom_eq (X := _) (Y := _)⟩)
    (whiskerRightIso η γ) M₀ ε β hβ ?_
  exact bigJFixed_loop_pointwise y b ν O.E e W.ζ p₀ M₀ η ε O.hE hν hε
end HodgeAtoms.Stack
