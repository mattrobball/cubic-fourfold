module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.rational_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_lift
public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- A family chart splits if the admissible orders are detected at
rational points, all constant orders occur, and comparison of the
pulled-back curves lifts uniquely for matching ordered sections. -/
theorem bigJFixed_family_chart {B Z : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom B Z) {U X : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (π : X ⟶ U) {m : ℕ} (s : Fin m → (U ⟶ X))
    (hs : ∀ i, s i ≫ π = 𝟙 U) (hc : ∀ i, IsClosedImmersion (s i))
    (hd : ∀ x : U, Function.Injective fun i => s i x)
    {I : Type} [Fintype I] [Nonempty I] (ρ : I ↪ Equiv.Perm (Fin m)) :
    let S := Spec (.of ℂ)
    let W := StackInGroupoids.twoFiberProduct q p
    ∀ (str : StackInGroupoids.Hom W (schemeStack S)),
    let D : StackOver S := ⟨W,str⟩
    ∀ (A : SmoothAtlas W.toSchPseudofunctor) [LocallyOfFiniteType (D.atlasStr A)],
    let C := fun b : Scheme.{0}ᵒᵖ =>
      CategoricalPullback (q.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor
    let base : ∀ b, C b → (b.unop ⟶ U) := fun (b : Scheme.{0}ᵒᵖ) (x : C b) =>
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x.snd
    ∀ (Y : ∀ b, C b → Scheme.{0}) (d : ∀ b x, Y b x ⟶ b.unop)
      (a : ∀ b x, Y b x ⟶ X) (w : ∀ b x, Fin m → (b.unop ⟶ Y b x)),
    (∀ b x, IsPullback (a b x) (d b x) π (base b x)) →
    (∀ b x i, w b x i ≫ d b x = 𝟙 _) →
    let t := fun b x i => w b x i ≫ a b x
    (∀ x : C (op S), D.str x = 𝟙 S → ∃ a, ∀ i,
      t (op S) x i (IsLocalRing.closedPoint ℂ) =
        s (ρ a i) (base (op S) x (IsLocalRing.closedPoint ℂ))) →
    (∀ a, ∃ x, base (op U) x = 𝟙 U ∧ ∀ z i, t (op U) x i z = s (ρ a i) z) →
    (∀ b (x y : C b), Nonempty (x ⟶ y) → ∀ (z : b.unop) i, t b x i z = t b y i z) →
    (∀ b (x y : C b), base b x = base b y →
      ∃ l : Y b x ⟶ Y b y, l ≫ a b y = a b x ∧ l ≫ d b y = d b x ∧
        ((∀ i (z : b.unop), (w b x i ≫ l) z = w b y i z) →
          Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y))) →
    (∀ {b b' : Scheme.{0}ᵒᵖ} (v : b ⟶ b') (x : C b) (z : b'.unop) i,
      t b' ((TauCeti.Stack.twoFiberProduct.map.{1, 0} q p v).obj x) i z =
        t b x i (v.unop z)) →
    ∃ R : SpaceRep q p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) := by
  intro S W str D A _ C base Y d a w pb sec t test const inv cmp res
  have ht (b x i) : t b x i ≫ π = base b x := by
    unfold t
    rw [Category.assoc,(pb b x).w,← Category.assoc,sec,Category.id_comp]
  have slots (b) (x : C b) (z : b.unop) (i) : ∃ j, t b x i z ∈ Set.range (s j) := by
    let P := fun (V : Scheme.{0}) (y : C (op V)) =>
      (t (op V) y i) ⁻¹' (⋃ j, Set.range (s j))
    suffices z ∈ P b.unop x from Set.mem_iUnion.mp this
    refine bigJFixed_closed_test D A P ?_ ?_ ?_ ?_ b.unop x z
    · intro V y
      exact (isClosed_iUnion_of_finite fun j =>
        (s j).isClosedEmbedding.isClosed_range).preimage (t (op V) y i).continuous
    · intro V y y' e
      ext z
      simp only [P,Set.mem_preimage,inv (op V) y y' ⟨e.hom⟩]
    · intro V T f y
      ext z
      change z ∈ P T ((TauCeti.Stack.twoFiberProduct.map q p f.op).obj y) ↔ f z ∈ P V y
      simp only [P,Set.mem_preimage,res]
      rfl
    · intro y hy
      obtain ⟨l,hl⟩ := test y hy
      exact Set.mem_iUnion.mpr ⟨ρ l i,_,(hl i).symm⟩
  have lift (b) (x y : C b) (e : base b x = base b y)
      (h : ∀ z i, t b x i z = t b y i z) :
      Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) := by
    obtain ⟨l,la,ld,ok⟩ := cmp b x y e
    apply ok
    intro i z
    obtain ⟨j,hj⟩ := slots b y z i
    symm
    apply bigJFixed_slot_lift (pb b y) (hs j) _ _ hj
    · change (w b y i ≫ d b y) z = ((w b x i ≫ l) ≫ d b y) z
      rw [Category.assoc,ld,sec,sec]
    · change t b y i z = ((w b x i ≫ l) ≫ a b y) z
      rw [Category.assoc,la]
      exact (h z i).symm
  refine bigJFixed_rational_chart q p π s hs hc hd ρ str A t ht test const inv ?_
    (fun b x => (lift b x x rfl (fun _ _ => rfl)).2) res
  intro b x y e h
  let : IsGroupoid (C b) := W.isGroupoid b.unop
  exact ⟨asIso (lift b x y e h).1.some⟩
end HodgeAtoms
