module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.CoverSmall
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import Mathlib.Algebra.Category.ModuleCat.AB
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular

/-- For a finite family of pairwise disjoint open sets covering a space `X`, and a subset `A`,
the sum of the maps induced on integral relative singular homology by the inclusions of pairs
`(U i, U i ∩ A) → (X, A)` is an isomorphism from the direct sum of the relative homology groups
of the members to the relative homology of `(X, A)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.excision_local_sum.disjoint_open_additivity"]
theorem disjoint_open_additivity (q : ℕ) {X : TopCat} (A : Set X) {I : Type} [Finite I]
    (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) (hcover : ⋃ i, U i = Set.univ) :
    IsIso (Sigma.desc fun i ↦ (relativeHomologyFunctor ℤ q).map
        (TopPair.ofHom (X := TopPair.ofSubset (X := TopCat.of (U i)) (Subtype.val ⁻¹' A))
          (Y := TopPair.ofSubset A) (topologicalSubsetInclusion X (U i))
          (TopCat.ofHom ⟨A.restrictPreimage Subtype.val,
            continuous_subtype_val.restrictPreimage⟩) rfl) :
      (∐ fun i ↦ (relativeHomologyFunctor ℤ q).obj
          (TopPair.ofSubset (X := TopCat.of (U i)) (Subtype.val ⁻¹' A))) ⟶
        (relativeHomologyFunctor ℤ q).obj (TopPair.ofSubset A)) := by
  -- Tau Ceti's additivity of relative homology over a disjoint union of pairs, through the
  -- homeomorphism `Σ i, U i ≃ₜ X` and the HC <-> TC comparison `relativeHomologyTauCetiIso`.
  let pair (i : I) := TopPair.ofSubset (X := TopCat.of (U i)) (Subtype.val ⁻¹' A)
  let k (i : I) : pair i ⟶ TopPair.ofSubset A :=
    TopPair.ofHom (topologicalSubsetInclusion X (U i))
      (TopCat.ofHom ⟨A.restrictPreimage Subtype.val,
        continuous_subtype_val.restrictPreimage⟩) rfl
  -- the disjoint union of the pairs maps isomorphically onto `(X, A)`
  have huniq : ∀ x : X, ∃! i, x ∈ U i := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x)
    exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ Set.disjoint_left.1 (hdisj hji) hj hi⟩
  let f : TopPair.sigma pair ⟶ TopPair.ofSubset A :=
    TopPair.ofHom (TopCat.ofHom (⟨fun x ↦ (x.2 : X),
        continuous_sigma fun i ↦ continuous_subtype_val⟩ : C(Σ i, (U i), X)))
      (TopCat.ofHom (⟨fun x ↦ ⟨x.2.1.1, x.2.2⟩,
        continuous_sigma fun i ↦ (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _⟩ : C(Σ i, ((Subtype.val ⁻¹' A : Set (U i))), A))) (by ext x; rfl)
  have hfst : IsIso (TopPair.Hom.fst f) := by
    let e : (Σ i, U i) ≃ₜ X :=
      (Set.sigmaEquiv U huniq).toHomeomorphOfContinuousOpen
        (continuous_sigma fun i ↦ continuous_subtype_val)
        (isOpenMap_sigma.2 fun i ↦ (hopen i).isOpenMap_subtype_val)
    have he : TopPair.Hom.fst f = (TopCat.isoOfHomeo e).hom := by
      ext ⟨i, u⟩
      rfl
    rw [he]; infer_instance
  have hsnd : Function.Surjective (TopPair.Hom.snd f) := by
    rintro ⟨a, ha⟩
    obtain ⟨i, hi, -⟩ := huniq a
    exact ⟨⟨i, ⟨⟨a, hi⟩, ha⟩⟩, rfl⟩
  have hf : IsIso f := TopPair.isIso_of_isIso_fst_of_surjective_snd f hsnd
  let R := ModuleCat.of ℤ ℤ
  let b := fun Q : TopPair.{0} ↦ HodgeAtoms.relativeHomologyTauCetiIso ℤ Q q
  have hk : ∀ i, TopPair.sigmaι pair i ≫ f = k i := fun i ↦ by
    apply MorphismProperty.Arrow.Hom.ext <;> ext x <;> rfl
  have hc := TopPair.isColimitCofanSingularHomology pair (ModuleCat.{0} ℤ) R q
  have hD : IsIso (Sigma.desc fun i ↦ TopPair.singularHomologyMap (TopPair.sigmaι pair i) R q) := by
    let e := (coproductIsCoproduct fun i ↦ (pair i).singularHomology R q).coconePointUniqueUpToIso hc
    have he : e.hom = Sigma.desc fun i ↦ TopPair.singularHomologyMap (TopPair.sigmaι pair i) R q := by
      apply Sigma.hom_ext; intro i
      simpa using (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
    rw [← he]; infer_instance
  have hL : (Sigma.desc fun i ↦ (relativeHomologyFunctor ℤ q).map (k i)) =
      Limits.Sigma.map (fun i ↦ (b (pair i)).hom) ≫
        (Sigma.desc fun i ↦ TopPair.singularHomologyMap (TopPair.sigmaι pair i) R q) ≫
          TopPair.singularHomologyMap f R q ≫ (b (TopPair.ofSubset A)).inv := by
    apply Sigma.hom_ext; intro i
    simp only [colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, Sigma.ι_map_assoc,
      colimit.ι_desc_assoc]
    have hn := HodgeAtoms.relativeHomologyTauCetiIso_naturality ℤ (k i) q
    rw [← TopPair.singularHomologyMap_comp_assoc, hk, ← reassoc_of% hn]
    simp
  rw [hL]
  infer_instance
