module
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_whisker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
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

/-- Transport an inverse comparison along a change of the base point. -/
theorem bigJFixed_origin_naturality {D P₁ P₂ B M' : Type*}
    [Category D] [Category P₁] [Category P₂] [Category B] [Category M']
    (f : D ⥤ P₁) (g : D ⥤ P₂) (a : P₁ ⥤ B) (b : P₂ ⥤ B) (l : B ⥤ M')
    (β : f ⋙ (a ⋙ l) ⟶ g ⋙ (b ⋙ l)) {x y : D} (d : x ⟶ y)
    {u : P₁} {v : P₂} (i : u ⟶ f.obj x) (j : v ⟶ g.obj x)
    (δ : l.obj (a.obj u) ⟶ l.obj (b.obj v)) (δ' : l.obj (b.obj v) ⟶ l.obj (a.obj u))
    (he : δ' ≫ δ = 𝟙 _) (h : δ ≫ l.map (b.map j) = l.map (a.map i) ≫ β.app x) :
    δ' ≫ l.map (a.map (i ≫ f.map d)) ≫ β.app y = l.map (b.map (j ≫ g.map d)) := by
  have hb : l.map (a.map (f.map d)) ≫ β.app y = β.app x ≫ l.map (b.map (g.map d)) := β.naturality d
  rw [a.map_comp,b.map_comp,l.map_comp,l.map_comp,Category.assoc,hb,
    ← Category.assoc _ (β.app x),← h,Category.assoc,
    ← Category.assoc,he,Category.id_comp]

set_option cleanup.letToHave false in
/-- The two parameter charts on the common origin satisfy the base
compatibility required by the comparison of conormal frames. -/
theorem bigJFixed_origin_base
    (O₁ : BigJFixedOriginModel U₁) (O₂ : BigJFixedOriginModel U₂)
    (J : BigJFixedJointModel A U₁ U₂ g₁ g₂ η)
    (r₁ : m(J.θ₁) ≫ (y₀ U₁) ≅ m(J.o) ≫ m(J.y₁))
    (r₂ : m(J.θ₂) ≫ (y₀ U₂) ≅ m(J.o) ≫ m(J.y₂))
    (α : m(J.θ₁) ≫ (n₀ U₁) ≅ m(J.θ₂) ≫ (n₀ U₂))
    (hα : ∀ V x,
      fib[A.inc.left,V].map (cellAt α.hom V x) ≫ cellAt O₂.E.hom V (fib[schemeStackMap J.θ₂,V].obj x) ≫
        fib[A.chart.toCurve,V].map (cellAt r₂.hom V x) =
      (cellAt O₁.E.hom V (fib[schemeStackMap J.θ₁,V].obj x) ≫ fib[A.chart.toCurve,V].map (cellAt r₁.hom V x)) ≫
        cellAt J.γ.hom V (fib[schemeStackMap J.o,V].obj x)) :
    ∃ (η₁ : m(J.θ₁) ≫ m(j₀ U₁) ≅ m(J.l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {J.t})))) ≫ m(Spec.map (CommRingCat.ofHom J.φ₁)))
      (η₂ : m(J.θ₂) ≫ m(j₀ U₂) ≅ m(J.l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {J.t})))) ≫ m(Spec.map (CommRingCat.ofHom J.φ₂)))
      (β : m(Spec.map (CommRingCat.ofHom J.φ₂)) ≫ (m(U₂.b) ≫ (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)) ≅
        m(Spec.map (CommRingCat.ofHom J.φ₁)) ≫ (m(U₁.b) ≫ (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase))),
    ∀ V x,
      fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt α.inv V x)) ≫
        cellAt O₁.B.hom V (fib[schemeStackMap J.θ₁,V].obj x) ≫
        fib[A.chart.toBase,V].map (fib[schemeStackMap U₁.b,V].map (cellAt η₁.hom V x)) =
      cellAt O₂.B.hom V (fib[schemeStackMap J.θ₂,V].obj x) ≫
        fib[A.chart.toBase,V].map (fib[schemeStackMap U₂.b,V].map (cellAt η₂.hom V x)) ≫
        cellAt β.hom V (fib[schemeStackMap (J.l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {J.t})))),V].obj x) := by
  have aux : ∀ {W Z D L : Scheme.{0}} (a : W ⟶ Z) (b : Z ⟶ L) (o : W ⟶ D) (k : D ⟶ L),
      a ≫ b = o ≫ k → Nonempty (m(a) ≫ m(b) ≅ m(o) ≫ m(k)) := by
    intro W Z D L a b o k h
    refine ⟨eqToIso ?_⟩
    change (schemeStackMap a).vcomp (schemeStackMap b) = (schemeStackMap o).vcomp (schemeStackMap k)
    rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,h]
  let j := J.l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {J.t})))
  obtain ⟨η₁⟩ := aux J.θ₁ (j₀ U₁) j (Spec.map (CommRingCat.ofHom J.φ₁)) (by
    unfold j; rw [← Category.assoc,J.hθ₁,Category.assoc,J.hh₁,Category.assoc])
  obtain ⟨η₂⟩ := aux J.θ₂ (j₀ U₂) j (Spec.map (CommRingCat.ofHom J.φ₂)) (by
    unfold j; rw [← Category.assoc,J.hθ₂,Category.assoc,J.hh₂,Category.assoc])
  obtain ⟨d⟩ := aux _ _ _ _ J.ho.symm
  have aux' : ∀ {X B D : Scheme.{0}} (a : X ⟶ B) (b : X ⟶ D) (f : D ⟶ B),
      a = b ≫ f → Nonempty (m(a) ≅ m(b) ≫ m(f)) := by
    intro X B D a b f h
    subst a
    exact ⟨eqToIso (schemeStackMap_comp_eq _ _)⟩
  obtain ⟨i₁⟩ := aux' _ _ _ J.hf₁
  obtain ⟨i₂⟩ := aux' _ _ _ J.hf₂
  obtain ⟨δ,hδ⟩ := bigJFixed_ambient_whisker i₁ i₂ J.β
  refine ⟨η₁,η₂,δ.symm,?_⟩
  intro V x
  let t := fib[schemeStackMap J.o,V].obj x
  let u := fib[schemeStackMap j,V].obj x
  let w₁ := cellAt i₁.hom V u ≫ fib[schemeStackMap J.f₁,V].map (cellAt d.hom V x)
  let w₂ := cellAt i₂.hom V u ≫ fib[schemeStackMap J.f₂,V].map (cellAt d.hom V x)
  obtain ⟨a,b,h⟩ := J.hγ V t
  have hd : cellAt δ.inv V u ≫ fib[A.chart.toBase,V].map (fib[schemeStackMap U₁.b,V].map w₁) ≫
      cellAt J.β.hom V (fib[schemeStackMap J.r,V].obj t) =
      fib[A.chart.toBase,V].map (fib[schemeStackMap U₂.b,V].map w₂) := by
    have he : cellAt δ.inv V u ≫ cellAt δ.hom V u = 𝟙 _ := congrArg (fun f => cellAt f V u) δ.inv_hom_id
    exact bigJFixed_origin_naturality fib[schemeStackMap J.f₁,V] fib[schemeStackMap J.f₂,V]
      fib[schemeStackMap U₁.b,V] fib[schemeStackMap U₂.b,V] fib[A.chart.toBase,V]
      (J.β.hom.as.app V).toNatTrans (cellAt d.hom V x) (cellAt i₁.hom V u) (cellAt i₂.hom V u)
      (cellAt δ.hom V u) (cellAt δ.inv V u) he (hδ V u)
  let : Quiver.IsThin (St[schemeStack A.chart.base].obj V) := fun _ _ => ⟨fun _ _ => Discrete.hom_eq (X := _) (Y := _)⟩
  rw [O₁.hB,O₂.hB]
  refine bigJFixed_origin_projection fib[A.chart.toCurve,V] fib[A.family.left,V]
    fib[schemeStackMap A.chart.family,V] fib[A.chart.toBase,V] (c.hom.as.app V).toNatTrans
    (cellAt r₁.hom V x) (cellAt r₂.hom V x) a b _ _ h _ _
    (fib[A.inc.left,V].map (cellAt α.hom V x)) (fib[A.inc.left,V].map (cellAt α.inv V x))
    ?_ (hα V x) _ _ _ _ _ _ _ hd
  erw [← Functor.map_comp,show cellAt α.inv V x ≫ cellAt α.hom V x = 𝟙 _ from
    congrArg (fun f => cellAt f V x) α.inv_hom_id,CategoryTheory.Functor.map_id]
end HodgeAtoms.Stack
