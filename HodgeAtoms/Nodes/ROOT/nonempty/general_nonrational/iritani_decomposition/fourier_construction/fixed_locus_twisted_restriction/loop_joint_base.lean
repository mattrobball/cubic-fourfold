module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_joint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_base_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_whisker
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

/-- Restrict the common base comparison to the marked origin. Under the
chosen identification of the origin, it induces the conjugated curve loop. -/
theorem bigJFixed_loop_joint_base {C M : StackOver Ground} {π : StackOver.Hom C M}
    {A : GWSmoothingAmbient π}
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R : CommRingCat.{0}}
    {t : St[schemeStack (Spec R)] ⟶ St[Q]} {W : BigJFixedMarkedChart A z t}
    {U : BigJFixedChartModel A c e W}
    {C' B' : StackInGroupoids.{0}} {q : St[C'] ⟶ St[B']}
    {l : St[schemeStack A.chart.base] ⟶ St[B']} {v : St[schemeStack A.chart.curve] ⟶ St[C']}
    {d : v ≫ q ≅ m(A.chart.family) ≫ l}
    {η : m(𝟙 (Spec R) ≫ W.a ≫ A.inclusion) ≫ v ≅ m(𝟙 (Spec R) ≫ W.a ≫ A.inclusion) ≫ v}
    (L : BigJFixedSmoothJoint A U U (𝟙 _) (𝟙 _) q l v d η) :
    let s := m(Spec.map (CommRingCat.ofHom L.k))
    let j := m((L.E ≫ 𝟙 _) ≫ U.a)
    let y := m(pullback.snd U.g A.inclusion) ≫ m(A.inclusion)
    let f := m(A.chart.family)
    let b := m(U.b)
    let φ₁ := m(Spec.map (CommRingCat.ofHom L.φ₁))
    let φ₂ := m(Spec.map (CommRingCat.ofHom L.φ₂))
    let a := m(𝟙 (Spec R) ≫ W.a ≫ A.inclusion)
    let E := m(L.E)
    ∀ (ε : j ≫ y ≅ E ≫ a) (c₁ : (j ≫ y) ≫ f ≅ s ≫ (φ₁ ≫ b))
      (c₂ : (j ≫ y) ≫ f ≅ s ≫ (φ₂ ≫ b)),
    ∃ β : (φ₁ ≫ b) ≫ l ≅ (φ₂ ≫ b) ≫ l, ∀ V x,
      let Z := fib[j ≫ y,V].obj x
      let m₀ := fib[v,V].map (cellAt ε.hom V x)
      let m₀' := fib[v,V].map (cellAt ε.inv V x)
      let P₁ := cellAt d.hom V Z ≫ fib[l,V].map (cellAt c₁.hom V x)
      let P₂ := cellAt d.hom V Z ≫ fib[l,V].map (cellAt c₂.hom V x)
      P₁ ≫ cellAt β.hom V (fib[s,V].obj x) =
        fib[q,V].map (m₀ ≫ cellAt η.hom V (fib[E,V].obj x) ≫ m₀') ≫ P₂ := by
  intro s j y f b φ₁ φ₂ a E ε c₁ c₂
  have aux : ∀ {X B D : Scheme.{0}} (a : X ⟶ B) (b : X ⟶ D) (f : D ⟶ B),
      a = b ≫ f → Nonempty (m(a) ≅ m(b) ≫ m(f)) := by
    intro X B D a b f h
    subst a
    exact ⟨eqToIso (schemeStackMap_comp_eq _ _)⟩
  obtain ⟨i₁⟩ := aux _ _ _ L.hf₁
  obtain ⟨i₂⟩ := aux _ _ _ L.hf₂
  obtain ⟨δ,hδ⟩ := bigJFixed_ambient_whisker i₁ i₂ L.β
  refine ⟨(α_ φ₁ b l) ≪≫ δ ≪≫ (α_ φ₂ b l).symm,?_⟩
  intro V x Z m₀ m₀' P₁ P₂
  have comp {X Y Z : Scheme.{0}} (u : X ⟶ Y) (w : Y ⟶ Z) (t : St[schemeStack X].obj V) :
      fib[schemeStackMap w,V].obj (fib[schemeStackMap u,V].obj t) =
        fib[schemeStackMap (u ≫ w),V].obj t := by
    rw [schemeStackMap_comp_eq]; rfl
  let X := fib[schemeStackMap L.j,V].obj x
  let Y := fib[schemeStackMap L.a₀,V].obj X
  have hE : fib[schemeStackMap L.e₀,V].obj X = fib[E,V].obj x := by
    unfold X E
    rw [comp,← L.hj]; rfl
  have hr : fib[schemeStackMap L.r,V].obj Y = fib[schemeStackMap L.D,V].obj (fib[s,V].obj x) := by
    dsimp only [Y,X,s,id]
    rw [comp,comp,comp,← Category.assoc L.j,← L.hv,Category.assoc,L.ho,
      ← Category.assoc L.v,← Category.assoc L.v,L.hk]
  have H := L.hη V X
  rw [hE] at H
  obtain ⟨i,j',hij⟩ := H
  have F := L.hγ V Y
  rw [hr] at F
  obtain ⟨a₁,a₂,hγ⟩ := F
  let : Quiver.IsThin (St[schemeStack A.chart.base].obj V) :=
    fun _ _ => ⟨fun _ _ => Discrete.hom_eq (X := _) (Y := _)⟩
  let gM : Groupoid (St[B'].obj V) := @Groupoid.ofIsGroupoid _ _ (B'.isGroupoid V.as.unop)
  let u := fib[s,V].obj x
  have hβ : cellAt ((α_ φ₁ b l) ≪≫ δ ≪≫ (α_ φ₂ b l).symm).hom V u = cellAt δ.hom V u := by
    simp only [cellAt_trans_hom,Iso.symm_hom]
    change 𝟙 _ ≫ cellAt δ.hom V u ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]
  rw [hβ]
  exact bigJFixed_loop_base_square fib[v,V] fib[q,V] fib[f,V] fib[l,V] (d.hom.as.app V).toNatTrans
    i j' a₁ a₂ (cellAt L.γ.hom V Y) _ hγ (cellAt η.hom V (fib[E,V].obj x)) hij
    (cellAt ε.hom V x) (cellAt ε.inv V x) (congrArg (fun w => cellAt w V x) ε.inv_hom_id)
    (cellAt c₁.hom V x) (cellAt c₂.hom V x)
    (fib[b,V].map (cellAt i₁.hom V u)) (fib[b,V].map (cellAt i₂.hom V u)) _ (hδ V u)
end HodgeAtoms.Stack
