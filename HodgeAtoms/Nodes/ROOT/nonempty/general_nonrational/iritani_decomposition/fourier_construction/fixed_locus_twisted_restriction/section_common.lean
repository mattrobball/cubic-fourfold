module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_relabel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_universal
import HodgeAtoms.Nodes.«def».qrr_flow.grr.curve_points
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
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
/-- A common universal curve for isomorphic families with corresponding markings. -/
theorem bigJFixed_section_common {Q : StackOver (Spec (.of ℂ))} (hQ : IsDeligneMumford Q.X)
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
    ∃ (V : StackInGroupoids.{0}) (_ : IsDeligneMumford V) (p : StackInGroupoids.Hom V Q.X)
      (l : StackInGroupoids.Hom V pull(T₁.p,T₁.q)) (r : StackInGroupoids.Hom V pull(T₂.p,T₂.q)),
      Nonempty (TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π(T₁.p,T₁.q) x₁.left l p) ∧
      Nonempty (TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π(T₂.p,T₂.q) x₂.left r p) ∧
      l.vcomp (T₁.theory.F.vcomp (schemeStackMap (𝟙 Y.scheme))) =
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
  intro L R u hb ht hm
  obtain ⟨U⟩ := stableMapUniversalCurve_nonempty Y k Δ
  let V := twoFibreProductStack x₁.left U.proj
  let p : StackInGroupoids.Hom V Q.X := TauCeti.Stack.twoFiberProduct.fst.{1,0} x₁.left U.proj
  have hV : IsDeligneMumford V := by
    apply twoFibreProductStack_isDeligneMumford x₁.left U.proj hQ T₁.theory.hM.isAlgebraicStack
      U.isDeligneMumford.isAlgebraicStack
    obtain ⟨a,b,c⟩ := (isRepresentableWith_iff _).mp U.isFlat
    exact (isRepresentableWith_iff _).mpr ⟨a,b,fun S t => ⟨(c S t).choose,trivial⟩⟩
  obtain ⟨A,_⟩ := qrrFlowGRRCurvePoints x₁ U
  obtain ⟨B,hB⟩ := bigJFixed_section_relabel (Q := Q.X) (U := V)
    (L := R ⋙ stableMapCurve F m β) (c := fun z => stableMapCurveBase (R.obj z)) (fun f => stableMapCurve_isPullback (R.map f)) A u hb
  obtain ⟨l,o,hl,al⟩ := bigJFixed_section_universal μ₁ x₁.left p A
  obtain ⟨r,c,hr,ar⟩ := bigJFixed_section_universal μ₂ x₂.left p B
  have vl (S : Scheme.{0}) (w : V.toSchPseudofunctor.obj ⟨op S⟩) :=
    bigJFixed_section_value μ₁ S (fib[l,⟨op S⟩].obj w)
      ((o.inv.as.app ⟨op S⟩).toNatTrans.app w) (A.point ⟨S,w⟩).1 (al S w)
  have vr (S : Scheme.{0}) (w : V.toSchPseudofunctor.obj ⟨op S⟩) :=
    bigJFixed_section_value μ₂ S (fib[r,⟨op S⟩].obj w)
      ((c.inv.as.app ⟨op S⟩).toNatTrans.app w) (B.point ⟨S,w⟩).1 (ar S w)
  refine ⟨V,hV,p,l,r,hl,hr,?_,?_⟩
  · apply strongTrans_eq_of_pt (P := yoneda.obj Y.scheme)
    intro S w
    change (fib[T₁.theory.F,⟨op S⟩].obj (fib[l,⟨op S⟩].obj w)).down.as ≫ 𝟙 _ =
      (fib[T₂.theory.F,⟨op S⟩].obj (fib[r,⟨op S⟩].obj w)).down.as ≫ i.left
    rw [Category.comp_id, (vl S w).1, (vr S w).1, hB]
    simp only
    exact congrArg ((A.point ⟨S,w⟩).1 ≫ ·) (ht ((CoGrothendieck.map p).obj ⟨S,w⟩)).symm
  · intro j
    obtain ⟨s,d,hs⟩ := bigJFixed_section_marked x₁.left p A j
    refine ⟨s,d,fun S w => (vl S _).2 j (hs S w),fun S w => ?_⟩
    apply (vr S (fib[s,⟨op S⟩].obj w)).2 (ρ j)
    let z := (CoGrothendieck.map p).obj ⟨S,fib[s,⟨op S⟩].obj w⟩
    exact (hB _).trans ((congrArg (· ≫ u.hom.app z) (hs S w)).trans (hm z j))

end HodgeAtoms.Stack
