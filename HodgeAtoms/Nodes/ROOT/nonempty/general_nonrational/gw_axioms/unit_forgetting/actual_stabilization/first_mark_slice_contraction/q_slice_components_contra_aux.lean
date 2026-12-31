module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Topology.Sober
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import StacksFrontier.AlgebraicGeometry.NodalContraction.DvrStalk
public import StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.InvariantRing
public import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
public import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.ComponentComplementaryDegree
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- A birational morphism between integral schemes that becomes an isomorphism after base change
to the local ring at a discrete valuation point has at most one point over that point. -/
theorem fiber_subsingleton_of_birational_isIso_pullback_fromSpecStalk
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y)
    (hgen : f.base (genericPoint X) = genericPoint Y)
    (y : Y) (hy : y ≠ genericPoint Y)
    [IsDomain (Y.presheaf.stalk y)] [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    (hiso : IsIso (pullback.snd f (Y.fromSpecStalk y))) :
    (f ⁻¹' {y} : Set X).Subsingleton := by
  classical
  let g : Spec (Y.presheaf.stalk y) ⟶ Y := Y.fromSpecStalk y
  let P := pullback f g
  let fst := pullback.fst f g
  let snd := pullback.snd f g
  haveI : IsIso snd := hiso
  let e : P ≅ Spec (Y.presheaf.stalk y) := asIso snd
  haveI : Finite (PrimeSpectrum (Y.presheaf.stalk y)) :=
    Stacks.IsDiscreteValuationRing.finite_primeSpectrum_of_isDiscreteValuationRing _
  let hhomeo := Scheme.homeoOfIso e
  haveI : Fintype (PrimeSpectrum (Y.presheaf.stalk y)) := Fintype.ofFinite _
  haveI : Fintype P := Fintype.ofEquiv (PrimeSpectrum (Y.presheaf.stalk y)) hhomeo.toEquiv.symm
  have hcardSpec : Fintype.card (PrimeSpectrum (Y.presheaf.stalk y)) ≤ 2 := by
    refine (Fintype.card_le_of_injective (fun p : PrimeSpectrum (Y.presheaf.stalk y) =>
      decide (p = ⊥)) ?_).trans (le_of_eq ?_)
    · intro p q hpq
      change decide (p = ⊥) = decide (q = ⊥) at hpq
      by_cases hp : p = ⊥
      · have hq : q = ⊥ := by
          by_contra hq
          rw [decide_eq_true hp, decide_eq_false hq] at hpq
          exact Bool.noConfusion hpq
        exact hp.trans hq.symm
      · have hq : q ≠ ⊥ := by
          intro hq
          rw [decide_eq_false hp, decide_eq_true hq] at hpq
          exact Bool.noConfusion hpq
        rcases Stacks.AlgebraicGeometry.dvr_prime_cases (Y.presheaf.stalk y) p with hp' | hp'
        · exact absurd hp' hp
        · rcases Stacks.AlgebraicGeometry.dvr_prime_cases (Y.presheaf.stalk y) q with hq' | hq'
          · exact absurd hq' hq
          · exact hp'.trans hq'.symm
    · simp
  have hcardP : Fintype.card P ≤ 2 := by
    calc Fintype.card P = Fintype.card (PrimeSpectrum (Y.presheaf.stalk y)) :=
          Fintype.card_congr hhomeo.toEquiv
      _ ≤ 2 := hcardSpec
  have hrange_ncard : (Set.range fst.base).ncard ≤ 2 := by
    have h1 : (Set.range fst.base).ncard = (fst.base '' (Set.univ : Set P)).ncard := by
      rw [Set.image_univ]
    rw [h1]
    have h2 : (fst.base '' (Set.univ : Set P)).ncard ≤ (Set.univ : Set P).ncard :=
      Set.ncard_image_le (Set.finite_univ)
    have h3 : (Set.univ : Set P).ncard = Fintype.card P := by
      rw [Set.ncard_univ]
      simp
    omega
  have hfin_range : (Set.range fst.base).Finite := by
    rw [show Set.range fst.base = fst.base '' (Set.univ : Set P) by rw [Set.image_univ]]
    exact (Set.finite_univ).image _
  have hy_range : y ∈ Set.range g.base :=
    ⟨IsLocalRing.closedPoint (Y.presheaf.stalk y), Scheme.fromSpecStalk_closedPoint⟩
  have hgenY_range : genericPoint Y ∈ Set.range g.base := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec Y).specializes trivial
  have hmem_range' : ∀ x : X, f.base x = y → x ∈ Set.range fst.base := by
    intro x hx
    have hxr : f.base x ∈ Set.range g.base := by rw [hx]; exact hy_range
    have h := Scheme.Pullback.range_fst f g
    rw [h]
    exact hxr
  have hgen_range : genericPoint X ∈ Set.range fst.base := by
    have hxr : f.base (genericPoint X) ∈ Set.range g.base := by
      rw [hgen]; exact hgenY_range
    have h := Scheme.Pullback.range_fst f g
    rw [h]
    exact hxr
  intro x₁ hx₁ x₂ hx₂
  by_contra hne
  have hfx₁ : f.base x₁ = y := Set.mem_singleton_iff.mp hx₁
  have hfx₂ : f.base x₂ = y := Set.mem_singleton_iff.mp hx₂
  have hx₁_range : x₁ ∈ Set.range fst.base := hmem_range' x₁ hfx₁
  have hx₂_range : x₂ ∈ Set.range fst.base := hmem_range' x₂ hfx₂
  have hx₁_ne_gen : x₁ ≠ genericPoint X := by
    intro h
    apply hy
    rw [← hfx₁, h, hgen]
  have hx₂_ne_gen : x₂ ≠ genericPoint X := by
    intro h
    apply hy
    rw [← hfx₂, h, hgen]
  have hsub : ({genericPoint X, x₁, x₂} : Set X) ⊆ Set.range fst.base := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hgen_range
    · exact hx₁_range
    · exact hx₂_range
  have hnot : genericPoint X ∉ ({x₁, x₂} : Set X) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨Ne.symm hx₁_ne_gen, Ne.symm hx₂_ne_gen⟩
  have hpair : ({x₁, x₂} : Set X).ncard = 2 := Set.ncard_pair hne
  have h3 : ({genericPoint X, x₁, x₂} : Set X).ncard = 3 := by
    have hset : ({genericPoint X, x₁, x₂} : Set X) = insert (genericPoint X) ({x₁, x₂} : Set X) := by
      ext z
      simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_left_comm, or_comm]
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hpair]
  have h3le : 3 ≤ (Set.range fst.base).ncard := by
    rw [← h3]
    exact Set.ncard_le_ncard hsub hfin_range
  omega

/-- The inclusion of an irreducible component of a reduced Noetherian scheme induces an
isomorphism on stalks at the generic point of that component. -/
theorem isIso_stalkMap_irreducibleComponent_genericPoint
    {X : Scheme.{0}} [IsNoetherian X] [IsReduced X]
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    IsIso ((X.irreducibleComponentι Z hZ).stalkMap
      (genericPoint (X.irreducibleComponent Z hZ))) := by
  classical
  let i := X.irreducibleComponentι Z hZ
  have hηZ : IsGenericPoint hZ.1.genericPoint Z :=
    hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hηopen : hZ.1.genericPoint ∈ X.irreducibleComponentOpen Z := by
    simp only [AlgebraicGeometry.Scheme.irreducibleComponentOpen, TopologicalSpace.Opens.coe_mk,
      Set.mem_compl_iff, Set.mem_sUnion]
    rintro ⟨W, hW, hηW⟩
    have hWmem : W ∈ irreducibleComponents X := hW.1
    have hWne : W ≠ Z := by simpa using hW.2
    have hclosed : IsClosed W := isClosed_of_mem_irreducibleComponents W hWmem
    have hsub : Z ⊆ W := by
      rw [← hηZ.def]
      exact closure_minimal (by simpa using hηW) hclosed
    exact hWne (Stacks.Curves.eq_of_mem_irreducibleComponents_subset hZ hWmem hsub).symm
  obtain ⟨z, hzmap, hzbij⟩ :=
    Stacks.AlgebraicGeometry.exists_bijective_stalkMap_irreducibleComponentι
      X Z hZ hZ.1.genericPoint hηopen
  have hrange : Set.range i.base = Z := Stacks.AlgebraicGeometry.range_irreducibleComponentι X Z hZ
  have hzgen : z = genericPoint (X.irreducibleComponent Z hZ) := by
    haveI : T0Space (X.irreducibleComponent Z hZ) :=
      (Stacks.Chow.scheme_t0Space_and_quasiSober (X.irreducibleComponent Z hZ)).1
    have hcl : IsGenericPoint z (Set.univ : Set (X.irreducibleComponent Z hZ)) := by
      show closure ({z} : Set (X.irreducibleComponent Z hZ)) = Set.univ
      have hind : Topology.IsInducing i.base := i.isClosedEmbedding.isInducing
      rw [hind.closure_eq_preimage_closure_image ({z} : Set (X.irreducibleComponent Z hZ))]
      simp only [Set.image_singleton]
      have hpre : i.base ⁻¹' closure ({i.base z} : Set X) = Set.univ := by
        rw [hzmap, hηZ.def]
        ext x
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        have hxmem : i.base x ∈ Set.range i.base := Set.mem_range_self x
        rwa [hrange] at hxmem
      rw [hpre]
    exact IsGenericPoint.eq hcl (genericPoint_spec (X.irreducibleComponent Z hZ))
  have hbij' : Function.Bijective
      (i.stalkMap (genericPoint (X.irreducibleComponent Z hZ))).hom := by
    rw [← hzgen]
    exact hzbij
  exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective
    (i.stalkMap (genericPoint (X.irreducibleComponent Z hZ)))).mpr hbij'

end HodgeAtoms.Stack
