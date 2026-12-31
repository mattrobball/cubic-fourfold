module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

variable {S : Scheme.{u}} {C : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
set_option quotPrecheck false in
local notation "fib(" A "," V ")" => (StackOver.X A).toSchPseudofunctor.obj V
open TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory


/-- Simultaneous cutting of the product of all arms and the centre. The
matching equivalence remembers the centre and every arm by global cells and on each fibre. -/
theorem bigJFixed_product_matching_cells
    {A : Over (AlgSpace.ofScheme.obj S)} {Z T D R : StackOver S}
    {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C (StackOver.ofAlgSpace A))
    (b : ∀ j, Hom (B j) (StackOver.ofAlgSpace A))
    (r : Hom R Z) (proj : ∀ j, Hom R (B j)) (v : Hom C Z) (i : Hom D T)
    (hz : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(Z,V)))
    (ht : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(T,V)))
    (hd : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(D,V)))
    (inj : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, Function.Injective (pt(i,V).obj))
    (glue : ∀ V (c : fib(C,V)) (z : ∀ j, fib(B j,V)),
      (∀ j, pt(a j,V).obj c = pt(b j,V).obj (z j)) →
      ∃ t, pt(r,V).obj t = pt(v,V).obj c ∧ ∀ j, pt(proj j,V).obj t = z j)
    (arrows : ∀ V (t t' : fib(R,V)), Function.Bijective fun f : t ⟶ t' =>
      fun j => pt(proj j,V).map f) :
    let P := StackOver.twoFibreProduct r v
    let x := StackOver.twoFibreProductFst r v
    let y := StackOver.twoFibreProductSnd r v
    let M := bigJFixedOrderedMatching B a b
    ∀ p : Hom P T,
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : fib(P,V)),
        pt(p,V).obj z ∈ Set.range (pt(i,V).obj) ↔
          ∀ j, pt(a j,V).obj (pt(y,V).obj z) =
            pt(b j,V).obj (pt(proj j,V).obj (pt(x,V).obj z))) →
      let W := StackOver.twoFibreProduct p i
      let π := StackOver.twoFibreProductFst p i
      ∃ L : Hom W M.1, TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := W.X) (Y := M.1.X) L.left ∧
        (∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
          pt(L,V) ⋙ pt(M.2.1,V) = pt(π,V) ⋙ pt(y,V) ∧
          ∀ j, pt(L,V) ⋙ pt(M.2.2 j,V) = pt(π,V) ⋙ pt(x,V) ⋙ pt(proj j,V)) ∧
        Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (L.left.vcomp M.2.1.left)
          (π.left.vcomp y.left)) ∧
        ∀ k, Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ (B k).X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (L.left.vcomp (M.2.2 k).left)
          (π.left.vcomp (x.left.vcomp (proj k).left))) := by
  intro P x y M p matching W π
  refine bigJFixed_matching_equivalence_cells B a b (cmp π y)
    (fun j => cmp π (cmp x (proj j))) ?_ ?_ ?_
  · intro V w
    let : IsDiscrete (T.toOver.left.toSchPseudofunctor.obj V) := ht V
    exact (matching V w.fst).mp ⟨w.snd, (IsDiscrete.eq_of_hom w.iso.hom).symm⟩
  · intro V c z he
    obtain ⟨r₀,hr,hrz⟩ := glue V c z he
    let t : fib(P,V) := ⟨r₀,c,eqToIso hr⟩
    have hm : ∀ j, pt(a j,V).obj c = pt(b j,V).obj (pt(proj j,V).obj r₀) :=
      fun j => (he j).trans (congrArg (pt(b j,V).obj) (hrz j).symm)
    obtain ⟨d,h⟩ := (matching V t).mpr hm
    exact ⟨⟨t,d,eqToIso h.symm⟩,⟨Iso.refl _⟩,fun j => ⟨eqToIso (hrz j)⟩⟩
  · intro V w w'
    let : IsDiscrete (T.toOver.left.toSchPseudofunctor.obj V) := ht V
    have fst : Function.Bijective (fun f : w ⟶ w' => f.fst) := by
      constructor
      · intro f g h
        have he : f.snd = g.snd := (hd V).subsingleton _ _ |>.elim _ _
        change f.fst = g.fst at h
        cases f; cases g; cases h; cases he; rfl
      · intro f
        have h : w.snd = w'.snd := inj V (IsDiscrete.eq_of_hom
          (w.iso.inv ≫ pt(p,V).map f ≫ w'.iso.hom))
        exact ⟨⟨f,eqToHom h,(ht V).subsingleton _ _ |>.elim _ _⟩,rfl⟩
    have pair : ∀ s t : fib(P,V), Function.Bijective fun f : s ⟶ t =>
        (pt(y,V).map f,fun j => pt(proj j,V).map (pt(x,V).map f)) := by
      intro s t
      have maps := arrows V s.fst t.fst
      constructor
      · intro f g h
        have he : f.snd = g.snd := congrArg Prod.fst h
        have hf : f.fst = g.fst := maps.1 (congrArg Prod.snd h)
        cases f; cases g; cases he; cases hf; rfl
      · rintro ⟨j,k⟩
        obtain ⟨f,hf⟩ := maps.2 k
        exact ⟨⟨f,j,(hz V).subsingleton _ _ |>.elim _ _⟩,Prod.ext rfl hf⟩
    exact (pair w.fst w'.fst).comp fst

/-- Simultaneous cutting of the product of all arms and the centre. The
matching equivalence remembers the centre and every arm on each fibre. -/
theorem bigJFixed_product_matching
    {A : Over (AlgSpace.ofScheme.obj S)} {Z T D R : StackOver S}
    {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C (StackOver.ofAlgSpace A))
    (b : ∀ j, Hom (B j) (StackOver.ofAlgSpace A))
    (r : Hom R Z) (proj : ∀ j, Hom R (B j)) (v : Hom C Z) (i : Hom D T)
    (hz : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(Z,V)))
    (ht : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(T,V)))
    (hd : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(D,V)))
    (inj : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, Function.Injective (pt(i,V).obj))
    (glue : ∀ V (c : fib(C,V)) (z : ∀ j, fib(B j,V)),
      (∀ j, pt(a j,V).obj c = pt(b j,V).obj (z j)) →
      ∃ t, pt(r,V).obj t = pt(v,V).obj c ∧ ∀ j, pt(proj j,V).obj t = z j)
    (arrows : ∀ V (t t' : fib(R,V)), Function.Bijective fun f : t ⟶ t' =>
      fun j => pt(proj j,V).map f) :
    let P := StackOver.twoFibreProduct r v
    let x := StackOver.twoFibreProductFst r v
    let y := StackOver.twoFibreProductSnd r v
    let M := bigJFixedOrderedMatching B a b
    ∀ p : Hom P T,
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : fib(P,V)),
        pt(p,V).obj z ∈ Set.range (pt(i,V).obj) ↔
          ∀ j, pt(a j,V).obj (pt(y,V).obj z) =
            pt(b j,V).obj (pt(proj j,V).obj (pt(x,V).obj z))) →
      let W := StackOver.twoFibreProduct p i
      let π := StackOver.twoFibreProductFst p i
      ∃ L : Hom W M.1, TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := W.X) (Y := M.1.X) L.left ∧
        ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
          pt(L,V) ⋙ pt(M.2.1,V) = pt(π,V) ⋙ pt(y,V) ∧
          ∀ j, pt(L,V) ⋙ pt(M.2.2 j,V) = pt(π,V) ⋙ pt(x,V) ⋙ pt(proj j,V) := by
  intro P x y M p matching W π
  obtain ⟨L,he,pr,_⟩ := bigJFixed_product_matching_cells B a b r proj v i hz ht hd inj
    glue arrows p matching
  exact ⟨L,he,pr⟩

end HodgeAtoms
