module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_cell
public import TauCeti.RingTheory.Node.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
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
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R : CommRingCat.{0}}
    {t : St[schemeStack (Spec R)] ⟶ St[Q]} {H : BigJFixedMarkedChart A z t}

local notation "Z₀" U => pullback (BigJFixedChartModel.g U) A.inclusion
local notation "s₀" U => pullback.snd (BigJFixedChartModel.g U) A.inclusion
local notation "n₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ (id (α := St[schemeStack A.locus] ⟶ St[A.nodes.X]) A.toNodes)
local notation "y₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ sm(A.inclusion;A.locus,A.chart.curve)
local notation "j₀" U => (BigJFixedChartModel.l U ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {BigJFixedChartModel.r U}))))

/-- Comparisons on the full origin of a parameter chart and on its marked test. -/
structure BigJFixedOriginModel (U : BigJFixedChartModel A c e H) where
  E : (n₀ U) ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
    (y₀ U) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)
  hE : ∀ V x, cellAt E.hom V x = cellAt e.hom V (fib[schemeStackMap (s₀ U),V].obj x)
  F : (y₀ U) ≫ sm(A.chart.family;A.chart.curve,A.chart.base) ≅
    sm(j₀ U;Z₀ U,Spec U.P) ≫ sm(U.b;Spec U.P,A.chart.base)
  B : (n₀ U) ≫ ((show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≫
    (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)) ≅
    sm(j₀ U;Z₀ U,Spec U.P) ≫ (sm(U.b;Spec U.P,A.chart.base) ≫
      (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase))
  hB : ∀ V x, cellAt B.hom V x = fib[A.family.left,V].map (cellAt E.hom V x) ≫
    cellAt c.hom V (fib[(y₀ U),V].obj x) ≫ fib[A.chart.toBase,V].map (cellAt F.hom V x)
  D : sm(U.a;Spec R,Z₀ U) ≫ sm(s₀ U;Z₀ U,A.locus) ≅ sm(H.a;Spec R,A.locus)
  ν : sm(U.a;Spec R,Z₀ U) ≫ (n₀ U) ≅ t ≫ z
  hν : ∀ V x, cellAt ν.hom V x = fib[A.toNodes,V].map (cellAt D.hom V x) ≫ cellAt H.ζ.hom V x

/-- The two projections to the ambient parameter scheme coincide at the origin. -/
theorem bigJFixed_origin_parameter (U : BigJFixedChartModel A c e H) :
    ((s₀ U) ≫ A.inclusion) ≫ A.chart.family = (j₀ U) ≫ U.b := by
  have hi : Spec.map (CommRingCat.ofHom (NodeAlgebra.evalZero U.r).toRingHom) ≫
      Spec.algebraMap U.P (NodeAlgebra U.P U.r) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {U.r}))) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (NodeAlgebra.evalZero U.r).commutes x
  rw [← pullback.condition,Category.assoc,U.sq,← Category.assoc,U.origin.w,
      Category.assoc,← Category.assoc (Spec.map _),hi,Category.assoc]
/-- Paste the two faces adjacent to the map from the origin to the node stack. -/
theorem bigJFixed_origin_faces {Z X L N C' Y Q' : StackInGroupoids.{0}}
    (s : St[Z] ⟶ St[L]) {i : St[N] ⟶ St[C']} {y : St[L] ⟶ St[Y]}
    {n : St[L] ⟶ St[N]} {v : St[Y] ⟶ St[C']} {a : St[X] ⟶ St[Z]}
    {d : St[X] ⟶ St[L]} {t' : St[X] ⟶ St[Q']} {z' : St[Q'] ⟶ St[N]}
    (e' : n ≫ i ≅ y ≫ v) (D : a ≫ s ≅ d) (ζ : d ≫ n ≅ t' ≫ z') :
    ∃ (E : (s ≫ n) ≫ i ≅ (s ≫ y) ≫ v) (ν : a ≫ (s ≫ n) ≅ t' ≫ z'),
      (∀ V x, cellAt E.hom V x = cellAt e'.hom V (fib[s,V].obj x)) ∧
      ∀ V x, cellAt ν.hom V x = fib[n,V].map (cellAt D.hom V x) ≫ cellAt ζ.hom V x := by
  refine ⟨(α_ s n i) ≪≫ (s ◁ᵢ e') ≪≫ (α_ s y v).symm,
    (α_ a s n).symm ≪≫ (D ▷ᵢ n) ≪≫ ζ,?_,?_⟩
  · intro V x
    simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,Iso.symm_hom]
    erw [Category.id_comp,Category.comp_id]
  · intro V x
    simp only [cellAt_trans_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
    erw [Category.id_comp]
    rfl

set_option cleanup.letToHave false in
/-- Compare the projection of the origin to the quotient by the regular parameter. -/
theorem bigJFixed_origin_model (U : BigJFixedChartModel A c e H) :
    Nonempty (BigJFixedOriginModel U) := by
  have hf : ∀ {X Y L B P : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ L) (f : L ⟶ B) (j : X ⟶ P) (p : P ⟶ B),
      (a ≫ b) ≫ f = j ≫ p → Nonempty (((sm(a;X,Y) ≫ sm(b;Y,L)) ≫ sm(f;L,B)) ≅ (sm(j;X,P) ≫ sm(p;P,B))) := by
    intro X Y L B P a b f j p h
    refine ⟨eqToIso ?_⟩
    change ((schemeStackMap a).vcomp (schemeStackMap b)).vcomp (schemeStackMap f) = (schemeStackMap j).vcomp (schemeStackMap p)
    rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,h]
  have hd : ∀ {X Y L : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ L) (f : X ⟶ L),
      f = a ≫ b → Nonempty (sm(a;X,Y) ≫ sm(b;Y,L) ≅ sm(f;X,L)) := by
    intro X Y L a b f h
    exact ⟨eqToIso ((schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap h.symm))⟩
  have hy := bigJFixed_origin_parameter U
  obtain ⟨F⟩ := hf _ _ _ _ _ hy
  obtain ⟨D⟩ := hd _ _ _ U.ha
  obtain ⟨E,ν,hE,hν⟩ := bigJFixed_origin_faces (sm(s₀ U;Z₀ U,A.locus)) e D H.ζ
  obtain ⟨B,hB⟩ := bigJFixed_origin_cell E c F
  exact ⟨⟨E,hE,F,B,hB,D,ν,hν⟩⟩
end HodgeAtoms.Stack
