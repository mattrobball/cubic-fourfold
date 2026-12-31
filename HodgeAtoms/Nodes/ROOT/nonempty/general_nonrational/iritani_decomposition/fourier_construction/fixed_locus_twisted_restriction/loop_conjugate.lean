module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_vector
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

/-- Conjugate the inverse loop by the marked origin. Its image on the
base is determined by the cell of the node section. -/
theorem bigJFixed_loop_conjugate {B C D Q T : StackInGroupoids.{0}}
    {q : St[C] ⟶ St[B]} {γ : St[D] ⟶ St[B]} {u : St[D] ⟶ St[C]}
    {p : St[Q] ⟶ St[D]} {j : St[Q] ⟶ St[C]} {t : St[T] ⟶ St[Q]} {w : St[T] ⟶ St[C]}
    (o : u ≫ q ≅ γ) (i : p ≫ u ≅ j) (η : p ≅ p) (α : w ≅ t ≫ j) :
    ∃ ε : w ≅ w, ∀ V x,
      let z := fib[t,V].obj x
      let a := cellAt α.hom V x
      ∀ y (b : fib[γ,V].obj (fib[p,V].obj z) ≅ y)
          (f : fib[q,V].obj (fib[j,V].obj z) ⟶ y),
        b.hom = cellAt o.inv V (fib[p,V].obj z) ≫ fib[q,V].map (cellAt i.hom V z) ≫ f →
        (fib[q,V].map a ≫ f ≫ b.inv) ≫ fib[γ,V].map (cellAt η.inv V z) =
          fib[q,V].map (cellAt ε.hom V x) ≫ fib[q,V].map a ≫ f ≫ b.inv := by
  let d := α ≪≫ whiskerLeftIso t i.symm
  let ε := d ≪≫ whiskerLeftIso t (whiskerRightIso η.symm u) ≪≫ d.symm
  refine ⟨ε,?_⟩
  intro V x z a y b f hb
  let r := fib[p,V].obj z
  let m := cellAt η.inv V z
  have ho : fib[q,V].map (fib[u,V].map m) ≫ cellAt o.hom V r =
      cellAt o.hom V r ≫ fib[γ,V].map m := (o.hom.as.app V).toNatTrans.naturality m
  have hd : fib[q,V].map a ≫ f ≫ b.inv =
      fib[q,V].map (cellAt d.hom V x) ≫ cellAt o.hom V r := by
    apply (cancel_mono b.hom).mp
    erw [Category.assoc,Category.assoc,b.inv_hom_id,Category.comp_id,Category.assoc,hb]
    have ho' : cellAt o.hom V r ≫ cellAt o.inv V r = 𝟙 _ := by
      exact congrArg (fun m => cellAt m V r) o.hom_inv_id
    have hi : cellAt i.inv V z ≫ cellAt i.hom V z = 𝟙 _ := by
      exact congrArg (fun m => cellAt m V z) i.inv_hom_id
    change _ = fib[q,V].map (a ≫ cellAt i.inv V z) ≫ cellAt o.hom V r ≫
      cellAt o.inv V r ≫ fib[q,V].map (cellAt i.hom V z) ≫ f
    erw [reassoc_of% ho',← Category.assoc,← Functor.map_comp,
      Category.assoc,hi,Category.comp_id]
    rfl
  have hε : cellAt ε.hom V x ≫ cellAt d.hom V x = cellAt d.hom V x ≫ fib[u,V].map m := by
    change (cellAt d.hom V x ≫ fib[u,V].map m ≫ cellAt d.inv V x) ≫ _ = _
    erw [Category.assoc _ _ (cellAt d.hom V x),Category.assoc (fib[u,V].map m)]
    have he : cellAt d.inv V x ≫ cellAt d.hom V x = 𝟙 _ := by
      exact congrArg (fun m => cellAt m V x) d.inv_hom_id
    erw [he,Category.comp_id]
    rfl
  erw [hd,Category.assoc,← ho,← Category.assoc,← Functor.map_comp,← hε,
    Functor.map_comp,Category.assoc]
  rfl
end HodgeAtoms.Stack
