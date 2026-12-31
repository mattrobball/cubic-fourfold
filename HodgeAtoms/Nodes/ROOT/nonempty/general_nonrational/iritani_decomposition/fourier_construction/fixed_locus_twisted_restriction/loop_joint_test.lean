module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_joint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_origin_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)
open scoped TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- The comparison of the smooth charts intertwines the two marked
projections over the given loop at the affine test. -/
theorem bigJFixed_loop_joint_test {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} (γ : St[D] ⟶ St[B])
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    {A : GWSmoothingAmbient π₀}
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    (y : h ≫ q ≅ A.family.left ≫ g)
    (b : p ≫ γ ≅ ((r ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫
      (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)) ≫ g)
    {R₁ : CommRingCat.{0}} {t₁ : St[schemeStack (Spec R₁)] ⟶ St[Q]}
    {W : BigJFixedMarkedChart A r t₁}
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    (U₀ : BigJFixedChartModel A c e W)
    (η : p ≅ p)
    (η₀ : sm(𝟙 (Spec R₁) ≫ W.a ≫ A.inclusion;Spec R₁,A.chart.curve) ≫
      ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h) ≅ sm(𝟙 (Spec R₁) ≫ W.a ≫ A.inclusion;Spec R₁,A.chart.curve) ≫
      ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h))
    {d₀ : ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h) ≫ q ≅
      sm(A.chart.family;A.chart.curve,A.chart.base) ≫ ((show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase) ≫ g)}
    (hd₀ : ∀ V (x : St[schemeStack A.chart.curve].obj V), cellAt d₀.hom V x = cellAt y.hom V (fib[A.chart.toCurve,V].obj x) ≫
      fib[g,V].map (cellAt c.hom V x))
    (L : BigJFixedSmoothJoint A U₀ U₀ (𝟙 _) (𝟙 _) q ((show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase) ≫ g) ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h) d₀ η₀)
    (compat : ∀ V (x : St[schemeStack (Spec R₁)].obj V)
      (i : fib[schemeStackMap (𝟙 (Spec R₁) ≫ W.a ≫ A.inclusion),V].obj x ⟶
        fib[schemeStackMap A.inclusion,V].obj (fib[schemeStackMap W.a,V].obj x)),
      let α := fib[h,V].map (fib[A.chart.toCurve,V].map i ≫
        cellAt e.inv V (fib[schemeStackMap W.a,V].obj x) ≫ fib[A.inc.left,V].map (cellAt W.ζ.hom V x))
      let z₀ := fib[t₁,V].obj x
      let P := fib[q,V].map α ≫ cellAt y.hom V (fib[A.inc.left,V].obj (fib[r,V].obj z₀)) ≫
        cellAt b.inv V z₀
      P ≫ fib[γ,V].map (cellAt η.inv V z₀) = fib[q,V].map (cellAt η₀.hom V x) ≫ P) :
    letI _alg : Algebra L.T L.V := L.alg
    let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec L.V)⟩
    let x₁ : St[schemeStack W.D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom L.m₁) ≫ W.k⟩⟩
    let x₂ : St[schemeStack W.D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom L.m₂) ≫ W.k⟩⟩
    let y₁ : St[schemeStack (Spec R₁)].obj V := ⟨⟨Spec.algebraMap L.T L.V ≫ L.E⟩⟩
    let f := cellAt η.inv V (fib[t₁,V].obj y₁)
    ∃ e : fib[h,V].obj (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₁)) ⟶
        fib[h,V].obj (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₂)),
      (∀ (r₁ : fib[schemeStackMap W.s,V].obj x₁ ⟶ y₁)
      (r₂ : fib[schemeStackMap W.s,V].obj x₂ ⟶ y₁),
      (cellAt y.hom V (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₁)) ≫
        fib[g,V].map (cellAt W.χ.hom V x₁ ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap W.a,V].map r₁))) ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt W.ζ.hom V y₁))) ≫
        cellAt b.inv V (fib[t₁,V].obj y₁)) ≫ fib[γ,V].map f =
      fib[q,V].map e ≫
        cellAt y.hom V (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₂)) ≫
        fib[g,V].map (cellAt W.χ.hom V x₂ ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap W.a,V].map r₂))) ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt W.ζ.hom V y₁))) ≫
        cellAt b.inv V (fib[t₁,V].obj y₁)) := by
  let := L.alg
  intro V x₁ x₂ z f
  have aux : ∀ {X Y T : Scheme.{0}} (f : X ⟶ Y) (a : T ⟶ X),
      fib[schemeStackMap f,⟨op T⟩].obj ⟨⟨a⟩⟩ =
        (show St[schemeStack Y].obj ⟨op T⟩ from ⟨⟨a ≫ f⟩⟩) := by
    intro X Y T f a
    rw [schemeStackMap_def]
    rfl
  let X : St[schemeStack (Spec L.T)].obj V := ⟨⟨Spec.algebraMap L.T L.V⟩⟩
  let Y : St[schemeStack L.Z].obj V := ⟨⟨L.u⟩⟩
  let t := fib[schemeStackMap L.j,V].obj X
  let Y' := fib[schemeStackMap L.a₀,V].obj t
  have hy : fib[schemeStackMap L.r,V].obj Y = fib[schemeStackMap L.r,V].obj Y' := by
    dsimp only [Y,Y',t,X,V]
    rw [aux,aux L.j,aux L.a₀,aux L.r,L.hu,Category.assoc,Category.assoc,
      ← Category.assoc L.v,L.hv,Category.assoc]
  have hz : fib[schemeStackMap L.e₀,V].obj t = z := by
    dsimp only [t,X,z,V]
    rw [aux,aux,L.hj,Category.assoc]
  have hi : fib[schemeStackMap (𝟙 (Spec R₁) ≫ W.a ≫ A.inclusion),V].obj z =
      fib[schemeStackMap A.inclusion,V].obj (fib[schemeStackMap W.a,V].obj z) := by
    dsimp only [z,V]
    rw [aux,aux W.a,aux A.inclusion,Category.id_comp]
    simp only [Category.assoc]
    rfl
  let k := eqToHom hi
  let : Quiver.IsThin (St[schemeStack A.chart.base].obj V) :=
    fun _ _ => ⟨fun _ _ => Discrete.hom_eq (X := _) (Y := _)⟩
  let gB : Groupoid (St[schemeStack A.chart.base].obj V) := @Groupoid.ofIsGroupoid _ _ ((schemeStack A.chart.base).isGroupoid V.as.unop)
  let gY : Groupoid (St[schemeStack A.chart.curve].obj V) := @Groupoid.ofIsGroupoid _ _ ((schemeStack A.chart.curve).isGroupoid V.as.unop)
  let gC : Groupoid (St[C].obj V) := @Groupoid.ofIsGroupoid _ _ (C.isGroupoid V.as.unop)
  let gM : Groupoid (St[B].obj V) := @Groupoid.ofIsGroupoid _ _ (B.isGroupoid V.as.unop)
  have hb := L.hη V t
  rw [hz] at hb
  obtain ⟨j₁,j₂,hj⟩ := hb
  have ha := L.hγ V Y
  rw [hy] at ha
  obtain ⟨l₁,l₂,hl⟩ := ha
  obtain ⟨l₁',l₂',hl'⟩ := L.hγ V Y'
  let v := fib[A.chart.toCurve,V]
  let w := fib[schemeStackMap W.a,V] ⋙ fib[A.toNodes,V] ⋙ fib[A.inc.left,V]
  let G := v ⋙ fib[h,V]
  have hi₁ : fib[schemeStackMap L.y₁,V].obj Y = fib[schemeStackMap W.d,V].obj x₁ := by
    dsimp only [Y,x₁,V]
    rw [aux,aux,L.hd₁]
  let i₁ := eqToHom hi₁
  obtain ⟨K₁,hK₁,h₁⟩ := bigJFixed_loop_side v fib[A.family.left,V] fib[schemeStackMap A.chart.family,V]
    fib[A.chart.toBase,V] (c.hom.as.app V).toNatTrans
    fib[schemeStackMap ((W.a ≫ A.inclusion) ≫ A.chart.family),V] w (U₀.β.hom.as.app V).toNatTrans
    fib[h,V] fib[g,V] fib[q,V] (y.hom.as.app V).toNatTrans (d₀.hom.as.app V).toNatTrans
    (hd₀ V) i₁ j₁ k (cellAt U₀.E.hom V z) l₁ l₁' (cellAt U₀.F.hom V x₁)
    (cellAt U₀.F.hom V (fib[schemeStackMap W.δ,V].obj z)) (cellAt W.q.hom V z)
    (cellAt e.inv V (fib[schemeStackMap W.a,V].obj z))
    (fib[A.inc.left,V].map (cellAt W.ζ.hom V z)) (cellAt b.inv V (fib[t₁,V].obj z))
    (cellAt W.χ.hom V x₁) _ _ (U₀.hχ V x₁) (U₀.hχ V _) (U₀.hη V z) (W.norm V z)
  have hi₂ : fib[schemeStackMap L.y₂,V].obj Y = fib[schemeStackMap W.d,V].obj x₂ := by
    dsimp only [Y,x₂,V]
    rw [aux,aux,L.hd₂]
  let i₂ := eqToHom hi₂
  obtain ⟨K₂,hK₂,h₂⟩ := bigJFixed_loop_side v fib[A.family.left,V] fib[schemeStackMap A.chart.family,V]
    fib[A.chart.toBase,V] (c.hom.as.app V).toNatTrans
    fib[schemeStackMap ((W.a ≫ A.inclusion) ≫ A.chart.family),V] w (U₀.β.hom.as.app V).toNatTrans
    fib[h,V] fib[g,V] fib[q,V] (y.hom.as.app V).toNatTrans (d₀.hom.as.app V).toNatTrans
    (hd₀ V) i₂ j₂ k (cellAt U₀.E.hom V z) l₂ l₂' (cellAt U₀.F.hom V x₂)
    (cellAt U₀.F.hom V (fib[schemeStackMap W.δ,V].obj z)) (cellAt W.q.hom V z)
    (cellAt e.inv V (fib[schemeStackMap W.a,V].obj z))
    (fib[A.inc.left,V].map (cellAt W.ζ.hom V z)) (cellAt b.inv V (fib[t₁,V].obj z))
    (cellAt W.χ.hom V x₂) _ _ (U₀.hχ V x₂) (U₀.hχ V _) (U₀.hη V z) (W.norm V z)
  refine ⟨inv (G.map i₁) ≫ cellAt L.γ.hom V Y ≫ G.map i₂,?_⟩
  intro r₁ r₂
  refine @bigJFixed_loop_origin_cancel _ _ gC gM fib[q,V] _ _ _ _ _ _ _ _ _ _
    (G.map i₁) (G.map i₂) (cellAt L.γ.hom V Y) (cellAt L.γ.hom V Y')
    (cellAt d₀.hom V _ ≫ fib[g,V].map (fib[A.chart.toBase,V].map l₁))
    (cellAt d₀.hom V _ ≫ fib[g,V].map (fib[A.chart.toBase,V].map l₂))
    (cellAt d₀.hom V _ ≫ fib[g,V].map (fib[A.chart.toBase,V].map l₁'))
    (cellAt d₀.hom V _ ≫ fib[g,V].map (fib[A.chart.toBase,V].map l₂'))
    (cellAt L.β.hom V (fib[schemeStackMap L.r,V].obj Y')) ?_ ?_ K₁ K₂
    (G.map j₁) (G.map j₂) (cellAt η₀.hom V z) _ _ hK₁ hK₂ hj (compat V z k) _ _ (h₁ r₁) (h₂ r₂)
  · erw [Category.assoc]; exact hl
  · erw [Category.assoc]; exact hl'
end HodgeAtoms.Stack
