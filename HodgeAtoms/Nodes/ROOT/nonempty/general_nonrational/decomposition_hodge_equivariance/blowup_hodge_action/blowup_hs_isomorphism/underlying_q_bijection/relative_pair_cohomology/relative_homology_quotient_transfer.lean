module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.Topology.Category.TopPair.Quotient
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_homology.singular_comparison.simplex_relative_homology.facet_excision.quotient_homology.simplex_case.strong_deformation_retract_quotient_iso
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.isIso_map_iff
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

open CategoryTheory

namespace HodgeAtoms

/-- For pairs with strong deformation retractions of neighborhoods, fixing the
subspaces throughout, an isomorphism of pointed quotients gives a surjection
on relative singular homology. -/
@[blueprint "relative_homology_quotient_transfer"]
theorem relative_pair_homology_quotient_transfer
    {X Y : TopCat} {A : Set X} {B : Set Y}
    (F : TopPair.ofSubset A ⟶ TopPair.ofSubset B)
    (hAclosed : IsClosed A) (hBclosed : IsClosed B)
    (hgA : NeighborhoodDeformationRetractionData X A)
    (hgB : NeighborhoodDeformationRetractionData Y B)
    (hquot : IsIso (TopPair.ordinaryPairQuotientMap F))
    (n : ℕ) :
    Function.Surjective (AlgebraicTopology.Singular.relativeHomologyMap ℚ n F) := by
  classical
  let R := ModuleCat.of ℚ (ULift.{0} ℚ)
  let quotientPair (P : TopPair) : TopPair :=
    TopPair.ofSubset ({P.ordinaryPairQuotientBasepoint} : Set P.ordinaryPairQuotient)
  let collapse {T : TopCat} (S : Set T) : TopPair.ofSubset S ⟶ quotientPair (TopPair.ofSubset S) :=
    TopPair.ofSubsetMap (TopPair.ofSubset S).ordinaryPairQuotientπ fun x hx => by
      apply Set.mem_singleton_iff.mpr
      exact (TopPair.ofSubset S).ordinaryPairQuotientπ_eq_basepoint_iff x |>.mpr
        (by rwa [TopPair.range_ofSubset_map])
  have collapse_fst {T : TopCat} (S : Set T) :
      TopPair.Hom.fst (collapse S) = (TopPair.ofSubset S).ordinaryPairQuotientπ :=
    TopPair.ofSubsetMap_fst _ _
  have quotientPair_range (P : TopPair) :
      Set.range (quotientPair P).map = {P.ordinaryPairQuotientBasepoint} :=
    TopPair.range_ofSubset_map
  have comparison {T : TopCat} {S : Set T} (hc : IsClosed S)
      (d : NeighborhoodDeformationRetractionData T S) :
      IsIso (TopPair.singularHomologyMap (collapse S) R n) := by
    let P := TopPair.ofSubset S
    by_cases hs : S.Nonempty
    · obtain ⟨s, hs⟩ := hs
      -- Compare the collapsed quotient of the good-pair theorem with the pointed pushout.
      let Q := TopCat.of (Quot (fun x y : T => x = y ∨ (x ∈ S ∧ y ∈ S)))
      let q : T ⟶ Q := TopCat.ofHom ⟨Quot.mk _, continuous_quot_mk⟩
      let qPair := TopPair.ofSubsetMap (B := S) (B' := q '' S) q
        (fun x hx => ⟨x, hx, rfl⟩)
      let H := d.H_rel.symm
      let D : C(d.U × unitInterval, d.U) :=
        ⟨fun p => H (p.2, p.1), H.toHomotopy.continuous.comp
          (continuous_snd.prodMk continuous_fst)⟩
      have hqPair : IsIso (TopPair.singularHomologyMap qPair R n) :=
        relativeSingularQuotientIsoOfStrongDeformationRetract S d.U hc d.hU_open d.hNU D
          (fun x => H.toHomotopy.map_zero_left x)
          (fun x => by
            change (H (1, x)).val ∈ S
            rw [show H (1, x) = d.i (d.r x) from H.toHomotopy.map_one_left x]
            rw [d.hi_inclusion]
            exact (d.r x).property)
          (fun a ha t => H.eq_fst t ha) n
      have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
      let lift : Q → P.ordinaryPairQuotient := Quot.lift P.ordinaryPairQuotientπ (fun x y h =>
        (P.ordinaryPairQuotientπ_eq_iff x y).mpr
          (by simpa only [P, TopPair.range_ofSubset_map] using! h))
      let e : Q ⟶ P.ordinaryPairQuotient :=
        TopCat.ofHom ⟨lift, continuous_quot_lift _ P.ordinaryPairQuotientπ.hom.continuous⟩
      have he (x : T) : e (q x) = P.ordinaryPairQuotientπ x := rfl
      have hsπ : P.ordinaryPairQuotientπ s = P.ordinaryPairQuotientBasepoint :=
        (P.ordinaryPairQuotientπ_eq_basepoint_iff s).mpr
          (by simpa only [P, TopPair.range_ofSubset_map] using! hs)
      let invE : P.ordinaryPairQuotient ⟶ Q :=
        P.ordinaryPairQuotientDesc q (q s) fun b => by
          change q b.val = q s
          exact Quot.sound (Or.inr ⟨b.property, hs⟩)
      have hinv (x : T) : invE (P.ordinaryPairQuotientπ x) = q x :=
        P.ordinaryPairQuotientπ_desc_apply _ _ _ x
      have hE : IsIso e := by
        refine ⟨invE, ?_, ?_⟩
        · apply TopCat.ext
          intro z
          obtain ⟨x, rfl⟩ := hq.surjective z
          exact (congrArg invE (he x)).trans (hinv x)
        · apply TopPair.ordinaryPairQuotient_hom_ext
          · apply TopCat.ext
            intro x
            change e (invE (P.ordinaryPairQuotientπ x)) = P.ordinaryPairQuotientπ x
            exact (congrArg (fun y : Q => e y) (hinv x)).trans (he x)
          · rw [TopCat.comp_app, TopCat.id_app, ← hsπ, hinv, he]
      let ePair : TopPair.ofSubset (q '' S) ⟶ quotientPair P :=
        TopPair.ofSubsetMap e (by
          rintro _ ⟨x, hx, rfl⟩
          rw [Set.mem_singleton_iff, he]
          exact (P.ordinaryPairQuotientπ_eq_basepoint_iff x).mpr
            (by simpa only [P, TopPair.range_ofSubset_map] using! hx))
      have ePair_fst : TopPair.Hom.fst ePair = e := TopPair.ofSubsetMap_fst _ _
      have hEfst : IsIso (TopPair.Hom.fst ePair) := ePair_fst.symm ▸ hE
      have hEpair : IsIso ePair := TopPair.isIso_of_isIso_fst_of_surjective_snd ePair (by
        intro z
        refine ⟨⟨q s, ⟨s, hs, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        calc
          _ = e (q s) := TopPair.ofSubsetMap_snd_apply _ _ _
          _ = z.val := (he s).trans (hsπ.trans (Set.mem_singleton_iff.mp z.property).symm))
      have hEhom : IsIso (TopPair.singularHomologyMap ePair R n) := by
        simpa only [TopPair.singularHomologyMapIso_hom] using!
          (show IsIso (TopPair.singularHomologyMapIso R (asIso ePair) n).hom from inferInstance)
      have hcomp : qPair ≫ ePair = collapse S := by
        apply TopPair.hom_ext_of_fst
        have hq_fst : TopPair.Hom.fst qPair = q := TopPair.ofSubsetMap_fst _ _
        rw [TopPair.Hom.fst_comp, ePair_fst, hq_fst, collapse_fst]
        exact TopCat.ext he
      rw [← hcomp, TopPair.singularHomologyMap_comp]
      infer_instance
    · -- The pointed pushout adds a disjoint point, which is excised by the open cover.
      have : IsEmpty P.snd := ⟨fun x => hs ⟨x.val, x.property⟩⟩
      let e := P.ordinaryPairQuotientEmptyHomeomorph
      have hπ : e ∘ P.ordinaryPairQuotientπ = Sum.inl :=
        funext P.ordinaryPairQuotientEmptyHomeomorph_π
      have hEmb : Topology.IsEmbedding P.ordinaryPairQuotientπ :=
        e.isEmbedding.of_comp_iff.mp (by rw [hπ]; exact Topology.IsEmbedding.inl)
      let cover : Bool → Set P.ordinaryPairQuotient :=
        fun b => if b then {P.ordinaryPairQuotientBasepoint} else Set.range P.ordinaryPairQuotientπ
      have hOpen (b : Bool) : IsOpen (cover b) := by
        cases b
        · change IsOpen (Set.range P.ordinaryPairQuotientπ)
          rw [← e.preimage_image (Set.range P.ordinaryPairQuotientπ), ← Set.range_comp, hπ]
          exact isOpen_range_inl.preimage e.continuous
        · change IsOpen ({P.ordinaryPairQuotientBasepoint} : Set P.ordinaryPairQuotient)
          rw [← e.preimage_image ({P.ordinaryPairQuotientBasepoint} : Set P.ordinaryPairQuotient),
            Set.image_singleton,
            P.ordinaryPairQuotientEmptyHomeomorph_basepoint]
          have h : ({Sum.inr PUnit.unit} : Set (P.fst ⊕ PUnit.{1})) = Set.range Sum.inr := by
            ext z
            constructor
            · intro hz
              exact ⟨PUnit.unit, (Set.mem_singleton_iff.mp hz).symm⟩
            · rintro ⟨⟨⟩, rfl⟩
              exact Set.mem_singleton _
          rw [h]
          exact isOpen_range_inr.preimage e.continuous
      refine TopPair.isIso_singularHomologyMap_of_open_cover R (collapse S) ?_ ?_
        cover hOpen ?_ ?_ n
      · exact (collapse_fst S).symm ▸ hEmb
      · intro x hx
        exfalso
        apply hs
        rw [collapse_fst, quotientPair_range] at hx
        have hx' : P.ordinaryPairQuotientπ x = P.ordinaryPairQuotientBasepoint :=
          Set.mem_singleton_iff.mp hx
        have hm := (P.ordinaryPairQuotientπ_eq_basepoint_iff x).mp hx'
        exact ⟨x, by simpa only [P, TopPair.range_ofSubset_map] using! hm⟩
      · apply Set.eq_univ_of_forall
        intro z
        obtain ⟨x, rfl⟩ | rfl := P.exists_ordinaryPairQuotientπ_or_eq_basepoint z
        · exact Set.mem_iUnion.mpr ⟨false, ⟨x, rfl⟩⟩
        · exact Set.mem_iUnion.mpr ⟨true, Set.mem_singleton _⟩
      · intro b
        cases b
        · right
          rw [collapse_fst]
          exact Set.Subset.rfl
        · left
          rw [quotientPair_range]
          exact Set.Subset.rfl
  let G : quotientPair (TopPair.ofSubset A) ⟶ quotientPair (TopPair.ofSubset B) :=
    TopPair.ofSubsetMap (TopPair.ordinaryPairQuotientMap F) fun z hz => by
      rw [Set.mem_singleton_iff] at hz ⊢
      rw [hz, TopPair.ordinaryPairQuotientMap_basepoint]
  have G_fst : TopPair.Hom.fst G = TopPair.ordinaryPairQuotientMap F :=
    TopPair.ofSubsetMap_fst _ _
  have hGfst : IsIso (TopPair.Hom.fst G) := G_fst.symm ▸ hquot
  have hG : IsIso G := TopPair.isIso_of_isIso_fst_of_surjective_snd G (by
    intro z
    refine ⟨⟨_, Set.mem_singleton _⟩, ?_⟩
    apply Subtype.ext
    calc
      _ = TopPair.ordinaryPairQuotientMap F (TopPair.ofSubset A).ordinaryPairQuotientBasepoint :=
        TopPair.ofSubsetMap_snd_apply _ _ _
      _ = z.val := (TopPair.ordinaryPairQuotientMap_basepoint F).trans
        (Set.mem_singleton_iff.mp z.property).symm)
  have hGh : IsIso (TopPair.singularHomologyMap G R n) := by
    simpa only [TopPair.singularHomologyMapIso_hom] using!
      (show IsIso (TopPair.singularHomologyMapIso R (asIso G) n).hom from inferInstance)
  have square : F ≫ collapse B = collapse A ≫ G := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, collapse_fst, collapse_fst, G_fst]
    exact (TopPair.ordinaryPairQuotientπ_naturality F).symm
  have hleft := comparison hAclosed hgA
  have hright := comparison hBclosed hgB
  have compIso : IsIso (TopPair.singularHomologyMap F R n ≫
      TopPair.singularHomologyMap (collapse B) R n) := by
    rw [← TopPair.singularHomologyMap_comp, square, TopPair.singularHomologyMap_comp]
    infer_instance
  have hLift := IsIso.of_isIso_comp_right (TopPair.singularHomologyMap F R n)
    (TopPair.singularHomologyMap (collapse B) R n)
  let coeff : R ≅ ModuleCat.of ℚ ℚ :=
    (ULift.moduleEquiv : ULift.{0} ℚ ≃ₗ[ℚ] ℚ).toModuleIso
  let changeCoeff (P : TopPair) := HomologicalComplex.homologyMap
    (((SSetPair.chainComplexFunctor (ModuleCat ℚ)).map coeff.hom).app
      (TopPair.toSSetPair.obj P)) n
  have hCoeff (P : TopPair) : IsIso (changeCoeff P) := by
    dsimp only [changeCoeff]
    infer_instance
  have hComp : IsIso (changeCoeff (TopPair.ofSubset A) ≫
      TopPair.singularHomologyMap F (ModuleCat.of ℚ ℚ) n) := by
    rw [show changeCoeff (TopPair.ofSubset A) ≫
        TopPair.singularHomologyMap F (ModuleCat.of ℚ ℚ) n =
        TopPair.singularHomologyMap F R n ≫ changeCoeff (TopPair.ofSubset B) from by
      dsimp only [changeCoeff, TopPair.singularHomologyMap, SSetPair.homologyMap]
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      exact congrArg (fun φ => HomologicalComplex.homologyMap φ n)
        ((((SSetPair.chainComplexFunctor (ModuleCat ℚ)).map coeff.hom).naturality
          (TopPair.toSSetPair.map F)).symm)]
    infer_instance
  have htc := IsIso.of_isIso_comp_left (changeCoeff (TopPair.ofSubset A))
    (TopPair.singularHomologyMap F (ModuleCat.of ℚ ℚ) n)
  have hhc : IsIso ((AlgebraicTopology.Singular.relativeHomologyFunctor ℚ n).map F) :=
    (relativeHomologyTauCetiIso_isIso_map_iff ℚ F n).2 htc
  exact (ModuleCat.epi_iff_surjective ((AlgebraicTopology.Singular.relativeHomologyFunctor ℚ n).map F)).mp
    inferInstance

end HodgeAtoms
