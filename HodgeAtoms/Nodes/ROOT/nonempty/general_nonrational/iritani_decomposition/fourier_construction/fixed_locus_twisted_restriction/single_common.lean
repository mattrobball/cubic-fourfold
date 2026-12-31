module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_apex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_common
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_represent
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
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
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

seal stableMapDMRealization in
/-- The common curve and corresponding markings may be taken on
any prescribed Cartesian presentation of the first curve. -/
theorem bigJFixed_single_common {Q : StackOver (Spec (.of ℂ))} (hQ : IsDeligneMumford Q.X)
    {Y F : SmoothProjectiveComplexVariety} {k m : ℕ} {Δ : H₂(Y)} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x₁ : StackOver.Hom Q M(Y,k,Δ)) (x₂ : StackOver.Hom Q M(F,m,β))
    {T₁ : PrestableTheory Y k Δ} {T₂ : PrestableTheory F m β}
    (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel) (ρ : Fin k → Fin m) :
    let L := CoGrothendieck.map x₁.left
    let R := CoGrothendieck.map x₂.left
    ∀ u : L ⋙ stableMapCurve Y k Δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) →
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k Δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) →
      (∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1) →
    ∀ {V : StackInGroupoids.{0}} (p : StackInGroupoids.Hom V Q.X)
      (l : StackInGroupoids.Hom V pull(T₁.p,T₁.q))
      (_sl : TwoCartesianSquareAt (Y := St V) π(T₁.p,T₁.q) x₁.left l p),
    ∃ r : StackInGroupoids.Hom V pull(T₂.p,T₂.q),
      Nonempty (TwoCartesianSquareAt (Y := St V) π(T₂.p,T₂.q) x₂.left r p) ∧
      l.vcomp T₁.theory.F =
        r.vcomp (T₂.theory.F.vcomp (schemeStackMap i.left)) ∧
      ∀ j, ∃ (s : StackInGroupoids.Hom Q.X V)
        (_ : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor,s.vcomp p)),
        (∀ (S : Scheme.{0}) (w : Q.X.toSchPseudofunctor.obj ⟨op S⟩),
          μ₁.point T₁.p S (fib[s.vcomp l,⟨op S⟩].obj w) =
          (μ₁.family (fib[T₁.p,⟨op S⟩].obj (fib[π(T₁.p,T₁.q),⟨op S⟩].obj
            (fib[s.vcomp l,⟨op S⟩].obj w)))).marking j) ∧
        ∀ (S : Scheme.{0}) (w : Q.X.toSchPseudofunctor.obj ⟨op S⟩),
          μ₂.point T₂.p S (fib[s.vcomp r,⟨op S⟩].obj w) =
          (μ₂.family (fib[T₂.p,⟨op S⟩].obj (fib[π(T₂.p,T₂.q),⟨op S⟩].obj
            (fib[s.vcomp r,⟨op S⟩].obj w)))).marking (ρ j) := by
  intro L R u hb ht hm V p l sl
  obtain ⟨W,_,p₀,l₀,r₀,⟨sl₀⟩,⟨sr₀⟩,he,hs⟩ :=
    bigJFixed_section_common hQ i x₁ x₂ μ₁ μ₂ ρ u hb ht hm
  obtain ⟨a,al,sr,sec⟩ := bigJFixed_single_apex (V := V) (W := W) (Q := Q.X)
    (U := pull(T₁.p,T₁.q)) (U' := pull(T₂.p,T₂.q)) (M := M(Y,k,Δ).X) (M' := M(F,m,β).X)
    sl sl₀ sr₀
  refine ⟨a ≫ r₀,sr,?_,?_⟩
  · apply strongTrans_eq_of_pt (P := yoneda.obj Y.scheme)
    intro S w
    have h := congrArg (fun f : St W ⟶ St (schemeStack Y.scheme) => (fib[f,⟨op S⟩].obj (fib[a,⟨op S⟩].obj w)).down.as) he
    have heq := hom_schemeStack_eq_of_iso (X := V) (S := Y.scheme)
      (whiskerRightIso (B := SchPseudofunctor.{0}) al.symm T₁.theory.F)
    have e := congrArg (fun f : St V ⟶ St (schemeStack Y.scheme) => (fib[f,⟨op S⟩].obj w).down.as) heq
    change (fib[T₁.theory.F,⟨op S⟩].obj (fib[l,⟨op S⟩].obj w)).down.as = _
    refine e.trans ?_
    exact (Category.comp_id _).symm.trans h
  · intro j
    obtain ⟨s,d,hl,hr⟩ := hs j
    obtain ⟨t,dt,⟨et⟩⟩ := sec s d
    refine ⟨t,dt,?_,?_⟩
    · intro S w
      let h := whiskerLeftIso t al.symm ≪≫ (α_ t a l₀).symm ≪≫ whiskerRightIso et l₀
      have hpt := nodePointVertical μ₁.toCurveStackModel T₁.p S
        ((h.hom.as.app ⟨op S⟩).toNatTrans.app w)
      exact (bigJFixed_mark_plain _ _ j).mp (hpt.trans (hl S w))
    · intro S w
      let h := (α_ t a r₀).symm ≪≫ whiskerRightIso et r₀
      have hpt := nodePointVertical μ₂.toCurveStackModel T₂.p S
        ((h.hom.as.app ⟨op S⟩).toNatTrans.app w)
      exact (bigJFixed_mark_plain _ _ (ρ j)).mp (hpt.trans (hr S w))
end HodgeAtoms.Stack
