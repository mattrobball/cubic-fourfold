module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_conjugate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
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

open CategoryTheory.Bicategory
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- The loop at the cut induces a pointed loop on the marked curve chart
whose projection is the inverse loop on the base. -/
theorem bigJFixed_loop_origin {B C D Q : StackInGroupoids.{0}}
    {q : St[C] ⟶ St[B]} {γ : St[D] ⟶ St[B]} {u : St[D] ⟶ St[C]}
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M} {A : GWSmoothingAmbient π₀}
    {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {R : CommRingCat.{0}} {t : St[schemeStack (Spec R)] ⟶ St[Q]}
    (W : BigJFixedMarkedChart A r t)
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    (y : h ≫ q ≅ A.family.left ≫ g)
    (e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve))
    (o : u ≫ q ≅ γ) (η : p ≅ p) :
    let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
    let j := r ≫ l
    let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
    let v : St[schemeStack A.chart.curve] ⟶ St[A.total.X] := A.chart.toCurve
    let a := 𝟙 (Spec R) ≫ W.a ≫ A.inclusion
    ∀ (i : p ≫ u ≅ j ≫ h) (b : p ≫ γ ≅ (j ≫ π) ≫ g),
    (∀ V z, cellAt b.hom V z = cellAt o.inv V (fib[p,V].obj z) ≫
      fib[q,V].map (cellAt i.hom V z) ≫ cellAt y.hom V (fib[j,V].obj z)) →
    ∃ ε : sm(a;Spec R,A.chart.curve) ≫ (v ≫ h) ≅ sm(a;Spec R,A.chart.curve) ≫ (v ≫ h),
    ∀ V x (m : fib[schemeStackMap a,V].obj x ⟶
        fib[schemeStackMap A.inclusion,V].obj (fib[schemeStackMap W.a,V].obj x)),
      let z := fib[t,V].obj x
      let α := fib[h,V].map (fib[v,V].map m ≫ cellAt e.inv V (fib[schemeStackMap W.a,V].obj x) ≫
        fib[l,V].map (cellAt W.ζ.hom V x))
      (fib[q,V].map α ≫ cellAt y.hom V (fib[j,V].obj z) ≫ cellAt b.inv V z) ≫
        fib[γ,V].map (cellAt η.inv V z) =
      fib[q,V].map (cellAt ε.hom V x) ≫ fib[q,V].map α ≫
        cellAt y.hom V (fib[j,V].obj z) ≫ cellAt b.inv V z := by
  intro l j π v a i b hb
  let m₀ : sm(a;Spec R,A.chart.curve) ≅ sm(W.a;Spec R,A.locus) ≫ sm(A.inclusion;A.locus,A.chart.curve) :=
    eqToIso (by unfold a; rw [Category.id_comp]; exact schemeStackMap_comp_eq _ _)
  let d : sm(a;Spec R,A.chart.curve) ≫ v ≅ t ≫ j := whiskerRightIso m₀ v ≪≫ (α_ _ _ v) ≪≫ whiskerLeftIso sm(W.a;Spec R,A.locus) e.symm ≪≫
    (α_ _ _ l).symm ≪≫ whiskerRightIso W.ζ l ≪≫ α_ t r l
  let α : sm(a;Spec R,A.chart.curve) ≫ (v ≫ h) ≅ t ≫ (j ≫ h) := (α_ sm(a;Spec R,A.chart.curve) v h).symm ≪≫ whiskerRightIso d h ≪≫ α_ t j h
  obtain ⟨ε,hε⟩ := bigJFixed_loop_conjugate o i η α
  refine ⟨ε,?_⟩
  intro V x m z α₀
  let b₀ : fib[γ,V].obj (fib[p,V].obj z) ≅ fib[g,V].obj (fib[π,V].obj (fib[j,V].obj z)) :=
    ⟨cellAt b.hom V z,cellAt b.inv V z,congrArg (fun m => cellAt m V z) b.hom_inv_id,
      congrArg (fun m => cellAt m V z) b.inv_hom_id⟩
  have hm : cellAt m₀.hom V x = m := HodgeAtoms.schemeStack_hom_subsingleton (S := A.chart.curve) V _ _
  have ha : cellAt α.hom V x = α₀ := by
    unfold α₀
    rw [← hm]
    change (𝟙 _ ≫ fib[h,V].map (fib[v,V].map (cellAt m₀.hom V x) ≫ 𝟙 _ ≫
      cellAt e.inv V (fib[schemeStackMap W.a,V].obj x) ≫ 𝟙 _ ≫
      fib[l,V].map (cellAt W.ζ.hom V x) ≫ 𝟙 _) ≫ 𝟙 _) = _
    erw [Category.id_comp,Category.comp_id,Category.id_comp,Category.id_comp,Category.comp_id]
    rfl
  have he := hε V x _ b₀ (cellAt y.hom V (fib[j,V].obj z)) (hb V z)
  erw [ha] at he
  exact he
end HodgeAtoms.Stack
