module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing_data
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open scoped TensorProduct Classical
local notation "Laur" => LaurentPolynomial ℂ
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open IsLocalRing
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

/-- Relabel the arms of a glued family, keeping the centre and all global markings fixed. -/
theorem bigJFixed_gluing_permute {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (e : Equiv.Perm (Fin n)) (gl : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift) :
    bigJFixed_isOrderedGluing f (e.toEmbedding.trans u) σ d (β ∘ e) total X p
      (fun j => q (e j)) α (fun j => tag (e j)) (fun U j => lift U (e j)) := by
  have h := (bigJFixed_isOrderedGluing_iff ..).mp gl
  refine (bigJFixed_isOrderedGluing_iff ..).mpr ?_
  intro point size marks k P V t N G
  refine h.elim fun A h => h.elim fun a h => ?_
  let A' := fun x : X.val.CoGrothendieck =>
    Fin.cases (motive := fun j => MarkedMapObject (V j).hom x.base.hom (N j))
      (A x 0) (fun j => A x (e j).succ)
  let a' := fun x : X.val.CoGrothendieck =>
    Fin.cases (motive := fun j => (A' x j).of.obj.curve.total ⟶ (G x).of.obj.curve.total)
      (a x 0) (fun j => a x (e j).succ)
  refine ⟨A',a',?_,fun {_ _} r j => h.2.1 r (e j),?_,h.2.2.2.1,fun x v j => h.2.2.2.2.1 x v (e j),?_,?_⟩
  · intro x
    have hx := h.1 x
    refine ⟨hx.1,fun j => hx.2.1 (e j),?_⟩
    obtain ⟨part,lab,hlast,hfree,harm,stable,closed,base,overY,glue,mark,univ,cc⟩ := hx.2.2
    let N₀ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1)
      (fun j => (marks (u j)).card + 1)
    let C := Σ j, Fin (N j)
    let shift := Equiv.piCongrLeft (fun j => Fin (N₀ j.succ) → C) e
      (fun j w => ⟨j.succ,w⟩)
    let code := Fin.cases (motive := fun j => Fin (N₀ j) → C) (fun w => ⟨0,w⟩) shift
    have hcode (j : Fin n) (w : Fin (N₀ (e j).succ)) : code (e j).succ w = ⟨j.succ,w⟩ :=
      congrFun (Equiv.piCongrLeft_apply_apply _ e _ j) w
    let recode := fun v : Σ j, Fin (N₀ j) => code v.1 v.2
    let label := fun i => code (part i) (lab i)
    refine ⟨fun i => (label i).1,fun i => (label i).2,?_,?_,?_,?_,?_,?_,?_,
      fun j => glue (e j),?_,?_,fun v j => cc v (e j)⟩
    · exact congrArg recode hlast
    · intro b hb
      exact congrArg recode (hfree b (by
        rintro ⟨j,hj⟩
        obtain ⟨j,rfl⟩ := e.surjective j
        exact hb ⟨j,hj⟩))
    · intro j w
      exact (congrArg recode (harm (e j) w)).trans (hcode j w.castSucc)
    · exact Fin.cases (stable 0) (fun j => stable (e j).succ)
    · exact Fin.cases (closed 0) (fun j => closed (e j).succ)
    · exact Fin.cases (base 0) (fun j => base (e j).succ)
    · exact Fin.cases (overY 0) (fun j => overY (e j).succ)
    · have eq (j : Fin (n+1)) (w : Fin (N₀ j)) :
          (A' x (code j w).1).of.obj.curve.marking (code j w).2 ≫ a' x (code j w).1 =
            (A x j).of.obj.curve.marking w ≫ a x j := by
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          obtain ⟨j,rfl⟩ := e.surjective j
          rw [hcode]
          rfl
      exact fun v => (eq (part v) (lab v)).trans (mark v)
    · intro Z b eq
      let r := Equiv.piCongrLeft (fun j : Fin n => (A x j.succ).of.obj.curve.total ⟶ Z) e
        (fun j => b j.succ)
      have hr (j : Fin n) : r (e j) = b j.succ := Equiv.piCongrLeft_apply_apply _ e _ j
      let c := Fin.cases (motive := fun j => (A x j).of.obj.curve.total ⟶ Z) (b 0) r
      obtain ⟨l,hl,uniq⟩ := univ Z c (by
        intro j
        obtain ⟨j,rfl⟩ := e.surjective j
        exact (eq j).trans (congrArg (fun g => (A x (e j).succ).of.obj.curve.marking _ ≫ g) (hr j).symm))
      refine ⟨l,?_,fun y hy => uniq y ?_⟩
      · exact Fin.cases (hl 0) (fun j => (hl (e j).succ).trans (hr j))
      · intro j
        cases j using Fin.cases with
        | zero => exact hy 0
        | succ j =>
          obtain ⟨j,rfl⟩ := e.surjective j
          exact (hy j.succ).trans (hr j).symm
  · intro U x y incl F' node g hg
    apply h.2.2.1 U x y g
    intro j z
    obtain ⟨j,rfl⟩ := e.surjective j
    exact hg j z
  · intro U H M hd hm hg J
    let r := Equiv.piCongrLeft (fun j => MarkedMapObject Y.over.hom U.hom ((marks (u j)).card+1)) e M
    have hr (j : Fin n) : r (e j) = M j := Equiv.piCongrLeft_apply_apply _ e _ j
    obtain ⟨x,hx,hy⟩ := h.2.2.2.2.2.1 U H r hd (by
      intro j
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [hr]
      exact hm j) (by
      intro j
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [hr]
      exact hg j)
    refine ⟨x,hx,fun j => ?_⟩
    rw [← hr j]
    exact hy (e j)
  · intro W δ Q hQQ
    obtain ⟨proj,hp,hq,b,hb,hn⟩ := h.2.2.2.2.2.2
    let proj' := Fin.cases (motive := fun j => X.val ⟶ (Q j).fullsubcategory)
      (proj 0) (fun j => proj (e j).succ)
    refine ⟨proj',hp,fun j => hq (e j),?_⟩
    intro L pieces r
    let b' := fun x => Fin.cases (motive := fun j => (pieces x j).curve.total ⟶ (G x).of.obj.curve.total)
      (b x 0) (fun j => b x (e j).succ)
    exact ⟨b',fun x => Fin.cases (hb x 0) (fun j => hb x (e j).succ),
      fun {_ _} g => Fin.cases (hn g 0) (fun j => hn g (e j).succ)⟩

end HodgeAtoms
