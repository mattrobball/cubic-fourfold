module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_of_point_classification
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Constant
import StacksFrontier.AlgebraicGeometry.FiniteEtaleColimits.SplitLocal

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

/-- Classifying the orderings relative to one atlas ordering by locally
constant elements of a nonempty finite set gives a chart, also when only the
permutations with one specified key are retained. -/
theorem bigJFixed_ordering_chart_of_fintype {B Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom B Z) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z) (G : Type) [Fintype G] [Nonempty G] :
    let C := fun b : Scheme.{u}ᵒᵖ =>
      CategoricalPullback (q.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor
    let base := fun (b : Scheme.{u}ᵒᵖ) (x : C b) =>
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x.snd
    ∀ (label : ∀ b, C b → LocallyConstant b.unop G),
    (∀ b (t : b.unop ⟶ U) (σ : LocallyConstant b.unop G),
      ∃ x, base b x = t ∧ label b x = σ) →
    (∀ b (x y : C b), Nonempty (x ⟶ y) → label b x = label b y) →
    (∀ b (x y : C b), base b x = base b y → label b x = label b y → Nonempty (x ≅ y)) →
    (∀ b (x : C b), Subsingleton (x ⟶ x)) →
    (∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : C b),
      label b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p v).obj x) =
        LocallyConstant.comap v.unop.base.hom (label b x)) →
    ∃ R : SpaceRep q p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : G => 𝟙 U)) ≅ Over.mk R.toBase) := by
  intro C base label onto inv complete thin res
  -- The Stacks equivalence for maps into a constant scheme is stated
  -- for groups. Only its underlying bijection is used here.
  let : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
  let e : G ≃ Multiplicative (Fin (Fintype.card G)) :=
    (Fintype.equivFin G).trans Multiplicative.ofAdd
  let : Group G := e.group
  let A := ∐ fun _ : G => U
  let d : A ⟶ U := Sigma.desc fun _ : G => 𝟙 U
  let j : A ⟶ Stacks.AlgebraicGeometry.constantSchemeOverIntegers G :=
    Sigma.desc fun i => terminal.from U ≫ Sigma.ι (fun _ : G => ⊤_ Scheme.{u}) i
  have pb : IsPullback d j (terminal.from U) (Sigma.desc fun _ : G => 𝟙 (⊤_ Scheme.{u})) :=
    Stacks.Etale.isPullback_sigmaDesc_id (terminal.from U)
  let idx := fun {V : Scheme.{u}} (x : V ⟶ A) => Stacks.AlgebraicGeometry.indexMap G (x ≫ j)
  have hx (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ A) := onto b (x ≫ d) (idx x)
  choose Φ hΦ iΦ using hx
  obtain ⟨R, e, he⟩ := spaceRep_of_pointClassification q p (yoneda.obj A)
    (Spaces.IsAlgebraicSpace.of_isRepresentable _) (yoneda.map d) Φ
    (by
      intro b y
      let x := pb.lift (base b y) (Stacks.AlgebraicGeometry.ofIndexMap.{u,0} G (label b y))
        (Subsingleton.elim _ _)
      refine ⟨x, complete b _ _ ((hΦ b x).trans (pb.lift_fst _ _ _)) ?_⟩
      rw [iΦ]
      unfold idx x
      rw [pb.lift_snd, Stacks.AlgebraicGeometry.indexMap_ofIndexMap])
    (by
      rintro b x y ⟨f⟩
      apply pb.hom_ext
      · exact (hΦ b x).symm.trans ((Pseudofunctor.ofPresheaf.eq_of_hom f.snd).trans (hΦ b y))
      · have h := (iΦ b x).symm.trans ((inv b _ _ ⟨f⟩).trans (iΦ b y))
        unfold idx at h
        exact (Stacks.AlgebraicGeometry.ofIndexMap_indexMap.{u,0} G _).symm.trans
          ((congrArg (Stacks.AlgebraicGeometry.ofIndexMap.{u,0} G) h).trans
            (Stacks.AlgebraicGeometry.ofIndexMap_indexMap.{u,0} G _)))
    (fun b x => thin b _)
    (by
      intro b b' v x
      apply complete
      · exact (hΦ b' _).trans ((Category.assoc v.unop x d).trans
          (congrArg (v.unop ≫ ·) (hΦ b x).symm))
      · rw [res, iΦ, iΦ]
        change Stacks.AlgebraicGeometry.indexMap G ((v.unop ≫ x) ≫ j) = _
        rw [Category.assoc]
        rfl)
    hΦ
  refine ⟨R, ⟨Over.isoMk e.symm ?_⟩⟩
  change e.inv ≫ R.toBase = yoneda.map d
  rw [he, Iso.inv_hom_id_assoc]

/-- Classifying the orderings relative to one atlas ordering by locally
constant permutations gives a scheme chart of the forgetful map. -/
theorem bigJFixed_ordering_chart {B Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom B Z) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z) (m : ℕ) :
    let G := Equiv.Perm (Fin m)
    let C := fun b : Scheme.{u}ᵒᵖ =>
      CategoricalPullback (q.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor
    let base := fun (b : Scheme.{u}ᵒᵖ) (x : C b) =>
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x.snd
    ∀ (label : ∀ b, C b → LocallyConstant b.unop G),
    (∀ b (t : b.unop ⟶ U) (σ : LocallyConstant b.unop G),
      ∃ x, base b x = t ∧ label b x = σ) →
    (∀ b (x y : C b), Nonempty (x ⟶ y) → label b x = label b y) →
    (∀ b (x y : C b), base b x = base b y → label b x = label b y → Nonempty (x ≅ y)) →
    (∀ b (x : C b), Subsingleton (x ⟶ x)) →
    (∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : C b),
      label b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p v).obj x) =
        LocallyConstant.comap v.unop.base.hom (label b x)) →
    ∃ R : SpaceRep q p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : G => 𝟙 U)) ≅ Over.mk R.toBase) := by
  exact bigJFixed_ordering_chart_of_fintype q p (Equiv.Perm (Fin m))
end HodgeAtoms
