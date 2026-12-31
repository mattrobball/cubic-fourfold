module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeOfCoversTop
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverFiniteFree
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension
import StacksFrontier.Topology.Sheaves.Modules.LocallyFree

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open _root_.SheafOfModules

namespace HodgeAtoms

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify J AddCommGrpCat.{u}]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

set_option backward.isDefEq.respectTransparency false

/-- **The middle term of a short exact sequence of sheaves of modules is finite locally
free as soon as the two ends are.** Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be short exact. If `M₁` and
`M₃` are finite locally free, so is `M₂`.

The proof is Stacks 01C6 (2) ⇒ (1) for the middle term. After common-refining the two
trivializations, `M₁` and `M₃` are finite free over each member of the refinement. The
quotient map `M₂ ⟶ M₃` is an epimorphism of sheaves of modules, so the finitely many basis
sections of `M₃` lift to `M₂` along a covering sieve of each member. Along each arrow of
that sieve the sequence splits as the biproduct of the two free modules, so `M₂` is finite
free there; the resulting family covers the terminal object, and finite local freeness
descends along it. -/
theorem isFiniteLocallyFree_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} (ringCatSheaf R))} (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₁)
    (h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₃) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S.X₂ := by
  have hEpi : Epi S.g := hS.epi_g
  obtain ⟨q₁, hq₁, hq₁fin⟩ := HodgeAtoms.exists_finite_local_bases R S.X₁ h₁
  obtain ⟨q₃, hq₃, hq₃fin⟩ := HodgeAtoms.exists_finite_local_bases R S.X₃ h₃
  let r := GrothendieckTopology.CoversTop.commonRefinement q₁.coversTop q₃.coversTop
  -- On each member of the common refinement, each end is finite free.
  have chart : ∀ (M : SheafOfModules.{u} (ringCatSheaf R)) (q : M.LocalGeneratorsData.{u}),
      q.IsLocallyFreeData → q.IsFiniteType → ∀ (map : r.I → q.I) (i : r.I),
        ∃ n : ℕ, ∃ legs : Fin n → (unit ((ringCatSheaf R).over (q.X (map i))) ⟶
            M.over (q.X (map i))),
          Nonempty (IsColimit (Cofan.mk _ legs)) := by
    intro M q hloc hftype map i
    haveI hσ : IsIso (q.generators (map i)).π := hloc.isIso (map i)
    have hfτ : (q.generators (map i)).IsFiniteType := hftype.isFiniteType (map i)
    have hfin : Finite (q.generators (map i)).I := hfτ.finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (q.generators (map i)).I
    let S' : Sheaf (J.over (q.X (map i))) RingCat.{u} := (ringCatSheaf R).over (q.X (map i))
    let σ := q.generators (map i)
    have hcolσ : IsColimit (Cofan.mk (M.over (q.X (map i)))
        (fun a ↦ SheafOfModules.ιFree a ≫ σ.π)) :=
      (isColimitFreeCofan (R := S') σ.I).ofIsoColimit
        (Cocone.ext (CategoryTheory.asIso σ.π) (fun a ↦ rfl))
    refine ⟨n, fun j ↦ SheafOfModules.ιFree (e.symm j) ≫ σ.π, ⟨?_⟩⟩
    exact hcolσ.whiskerEquivalence (Discrete.equivalence e.symm)
  have atoms₁ := chart S.X₁ q₁ hq₁ hq₁fin (fun i ↦ r.leftIndex i)
  have atoms₃ := chart S.X₃ q₃ hq₃ hq₃fin (fun i ↦ r.rightIndex i)
  choose n₁ ul₁ hu₁ using atoms₁
  choose n₃ ul₃ hu₃ using atoms₃
  -- Restrict the finite free charts to the common refinement.
  let legs₁ : ∀ i : r.I, Fin (n₁ i) →
      (unit ((ringCatSheaf R).over (r.X i)) ⟶ S.X₁.over (r.X i)) :=
    fun i j ↦ (SheafOfModules.overMap (ringCatSheaf R) (r.left i)).map (ul₁ i j) ≫
      ((SheafOfModules.overFunctorMap (ringCatSheaf R) (r.left i)).app S.X₁).hom
  have hcol₁ : ∀ i, IsColimit (Cofan.mk _ (legs₁ i)) :=
    fun i ↦ Stacks.SheafOfModules.isColimitCofanOver S.X₁ (r.left i) (ul₁ i) (hu₁ i).some
  let legs₃ : ∀ i : r.I, Fin (n₃ i) →
      (unit ((ringCatSheaf R).over (r.X i)) ⟶ S.X₃.over (r.X i)) :=
    fun i j ↦ (SheafOfModules.overMap (ringCatSheaf R) (r.right i)).map (ul₃ i j) ≫
      ((SheafOfModules.overFunctorMap (ringCatSheaf R) (r.right i)).app S.X₃).hom
  have hcol₃ : ∀ i, IsColimit (Cofan.mk _ (legs₃ i)) :=
    fun i ↦ Stacks.SheafOfModules.isColimitCofanOver S.X₃ (r.right i) (ul₃ i) (hu₃ i).some
  -- Along a covering sieve of each member, the finitely many basis sections of `S.X₃`
  -- lift to `S.X₂`.
  choose Θ hΘ hl using fun i ↦
    Stacks.SheafOfModules.exists_sieve_lift_units S.g (r.X i) (legs₃ i)
  have hK : ∀ i : r.I, Sieve.ofArrows
      (fun p : Σ Z : C, { h : Z ⟶ r.X i // Θ i h } ↦ p.1) (fun p ↦ p.2.1) ∈ J (r.X i) :=
    fun i ↦ by
      refine J.superset_covering ?_ (hΘ i)
      intro Z g hg
      exact (Sieve.mem_ofArrows_iff _ _ g).mpr ⟨⟨Z, g, hg⟩, 𝟙 Z, by simp⟩
  -- The covering family obtained by refining the common refinement along these sieves.
  let V : (i : r.I) × (Σ Z : C, { h : Z ⟶ r.X i // Θ i h }) → C := fun p ↦ p.2.1
  have hV : J.CoversTop V := by
    intro U
    refine J.transitive (r.coversTop U) _ ?_
    intro A a ha
    obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp ha
    rw [Sieve.pullback_ofObjects]
    refine J.superset_covering ?_ (J.pullback_stable g (hK i))
    intro Z h hh
    obtain ⟨p, l, _⟩ := (Sieve.mem_ofArrows_iff _ _ (h ≫ g)).mp hh
    exact (Sieve.mem_ofObjects_iff _ _).mpr ⟨⟨i, p⟩, ⟨l⟩⟩
  -- Over each member of this family the sequence splits, exhibiting `S.X₂` as finite free.
  have isoFree : ∀ p : (i : r.I) × (Σ Z : C, { h : Z ⟶ r.X i // Θ i h }),
      ∃ I' : Type u, Finite I' ∧
        Nonempty (free (R := (ringCatSheaf R).over (V p)) I' ≅ S.X₂.over (V p)) := by
    rintro ⟨i, ⟨Z', h, hh⟩⟩
    have hcol₁' := Stacks.SheafOfModules.isColimitCofanOver S.X₁ h (legs₁ i) (hcol₁ i)
    have hcol₃' := Stacks.SheafOfModules.isColimitCofanOver S.X₃ h (legs₃ i) (hcol₃ i)
    choose l hl using fun k ↦ hl i h hh k
    obtain ⟨ι', ⟨hcol2⟩⟩ := Stacks.SheafOfModules.exists_isColimitCofan_of_shortExact
      hS Z' _ hcol₁' _ hcol₃' l hl
    refine ⟨ULift.{u} (Fin (n₁ i + n₃ i)), Finite.of_equiv _ Equiv.ulift.{u}.symm, ⟨?_⟩⟩
    let E : Discrete (ULift.{u} (Fin (n₁ i + n₃ i))) ≌ Discrete (Fin (n₁ i + n₃ i)) :=
      Discrete.equivalence Equiv.ulift
    have hco : IsColimit
        (Cofan.mk (S.X₂.over Z') (fun j' : ULift.{u} (Fin (n₁ i + n₃ i)) ↦ ι' j'.down)) :=
      hcol2.whiskerEquivalence E
    exact IsColimit.coconePointUniqueUpToIso
      (isColimitFreeCofan (R := (ringCatSheaf R).over Z') (ULift.{u} (Fin (n₁ i + n₃ i)))) hco
  have hstack := Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_coversTop
    hV S.X₂ (fun p ↦ isoFree p)
  obtain ⟨q, hfl, hft⟩ := hstack.exists_isFiniteLocallyFreeData
  haveI := hfl; haveI := hft
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

/-- **Finite local freeness is closed under binary biproducts.** If `M` and `N` are finite
locally free sheaves of modules over the sheaf of commutative rings `R`, so is `M ⊞ N`.

The biproduct sits in the split short exact sequence `0 ⟶ M ⟶ M ⊞ N ⟶ N ⟶ 0`, to which
`isFiniteLocallyFree_of_shortExact` applies. -/
theorem isFiniteLocallyFree_biprod {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (M ⊞ N) := by
  have hS : (ShortComplex.mk (biprod.inl : M ⟶ M ⊞ N) (biprod.snd : M ⊞ N ⟶ N)
      biprod.inl_snd).ShortExact :=
    ShortComplex.Splitting.shortExact
      ({ r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst,
         s_g := biprod.inr_snd, id := biprod.total } :
        (ShortComplex.mk (biprod.inl : M ⟶ M ⊞ N) (biprod.snd : M ⊞ N ⟶ N)
          biprod.inl_snd).Splitting)
  exact isFiniteLocallyFree_of_shortExact R hS hM hN

end HodgeAtoms
