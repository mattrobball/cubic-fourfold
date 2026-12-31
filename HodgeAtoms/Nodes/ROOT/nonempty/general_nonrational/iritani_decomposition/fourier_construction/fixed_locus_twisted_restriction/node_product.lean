module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst

public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

variable {S : Scheme.{u}} {C F : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
set_option quotPrecheck false in
local notation "fib(" A "," V ")" => (StackOver.X A).toSchPseudofunctor.obj V

/-- Ordered matching at the occupied slots. The head branch is attached
after the remaining branches. The projection to the centre is retained. -/
def bigJFixedOrderedMatching {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C F) (b : ∀ i, Hom (B i) F) :
    Σ M : StackOver S, Hom M C × (∀ i, Hom M (B i)) :=
  match n with
  | 0 => ⟨C, @CategoryStruct.id (Over (schemeStack S)) inferInstance C.toOver, fun i => Fin.elim0 i⟩
  | n+1 =>
    let D := bigJFixedOrderedMatching (fun i : Fin n => B i.succ)
      (fun i => a i.succ) (fun i => b i.succ)
    let e : Hom D.1 F := cmp D.2.1 (a 0)
    let p := StackOver.twoFibreProductFst e (b 0)
    let q := StackOver.twoFibreProductSnd e (b 0)
    ⟨StackOver.twoFibreProduct e (b 0), cmp p D.2.1,
      fun i => Fin.cases (motive := fun i => Hom (StackOver.twoFibreProduct e (b 0)) (B i)) q (fun j => cmp p (D.2.2 j)) i⟩

/-- The native matching tower has exactly the evaluation-matched tuples
as objects, and arrows are independently the arrows of every factor. -/
theorem bigJFixed_node_product {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C F) (b : ∀ i, Hom (B i) F)
    (hd : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(F,V))) :
    let D := bigJFixedOrderedMatching B a b
    ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
    let p := pt(D.2.1,V)
    let q := fun i => pt(D.2.2 i,V)
    (∀ (x : fib(D.1,V)) i, pt(a i,V).obj (p.obj x) = pt(b i,V).obj ((q i).obj x)) ∧
    (∀ (y : fib(C,V)) (z : ∀ i, fib(B i,V)),
      (∀ i, pt(a i,V).obj y = pt(b i,V).obj (z i)) →
      ∃! x, p.obj x = y ∧ ∀ i, (q i).obj x = z i) ∧
    (∀ x y : fib(D.1,V), Function.Bijective fun f : x ⟶ y =>
      (p.map f, fun i => (q i).map f)) := by
  induction n with
  | zero =>
    intro D V p q
    refine ⟨fun x i => Fin.elim0 i, fun y z _ => ⟨y, ⟨rfl, fun i => Fin.elim0 i⟩,
      fun x h => h.1⟩, fun x y => ⟨fun f g h => congrArg Prod.fst h, ?_⟩⟩
    exact fun ⟨f,g⟩ => ⟨f, Prod.ext rfl (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro D V p q
    let T := bigJFixedOrderedMatching (fun i : Fin n => B i.succ)
      (fun i => a i.succ) (fun i => b i.succ)
    let e : Hom T.1 F := cmp T.2.1 (a 0)
    let : IsDiscrete (F.toOver.left.toSchPseudofunctor.obj V) := hd V
    have thin := fun {x y : fib(F,V)} => @Subsingleton.elim _ ((hd V).subsingleton x y)
    obtain ⟨eq, obj, hom⟩ := ih (fun i => B i.succ) (fun i => a i.succ)
      (fun i => b i.succ) V
    refine ⟨?_, ?_, ?_⟩
    · intro x i
      cases i using Fin.cases with
      | zero => exact IsDiscrete.eq_of_hom x.iso.hom
      | succ j => exact eq x.fst j
    · intro y z hz
      obtain ⟨t, ⟨ht, ht'⟩, uniq⟩ := obj y (fun j => z j.succ) (fun j => hz j.succ)
      have h : pt(e,V).obj t = pt(b 0,V).obj (z 0) :=
        (congrArg (pt(a 0,V).obj) ht).trans (hz 0)
      refine ⟨⟨t, z 0, eqToIso h⟩, ⟨ht, ?_⟩, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact ht' j
      · rintro ⟨x,w,φ⟩ ⟨hx,hw⟩
        have hx' : x = t := uniq x ⟨hx, fun j => hw j.succ⟩
        have hw' : w = z 0 := hw 0
        subst x w
        congr 1
        exact Iso.ext (thin _ _)
    · intro x y
      constructor
      · intro f g h
        have hh := congrArg Prod.fst h
        have hk := congrArg Prod.snd h
        have h₁ : f.fst = g.fst := (hom x.fst y.fst).1
          (Prod.ext hh (funext fun j => congrFun hk j.succ))
        have h₂ : f.snd = g.snd := congrFun (congrArg Prod.snd h) 0
        cases f; cases g; cases h₁; cases h₂; rfl
      · rintro ⟨f,g⟩
        obtain ⟨l,hl⟩ := (hom x.fst y.fst).2 ⟨f, fun j => g j.succ⟩
        have hl₁ := congrArg Prod.fst hl
        refine ⟨⟨l, g 0, thin _ _⟩, Prod.ext hl₁ ?_⟩
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact congrFun (congrArg Prod.snd hl) j
end HodgeAtoms
