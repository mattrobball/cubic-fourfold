module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.AlgebraicGeometry.ResidueField

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open"]
theorem component_inclusion_open
    (k : Type u) [Field k] (D : Scheme)
    (rho : D ⟶ Spec (CommRingCat.of k)) [IsReduced D]
    [LocallyOfFiniteType rho] [QuasiCompact rho] :
    let g :=
      CategoryTheory.Limits.Sigma.desc
        (fun Z : {Z : Set D // Z ∈ irreducibleComponents D} =>
          D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1))
    letI : QuasiCompact g := by
      exact generic_residue_field_coproduct_quasi_compact k D rho
    letI : QuasiSeparated g := by
      exact generic_residue_field_coproduct_quasi_separated k D rho
    let N := Scheme.Hom.normalization g
    let nu := Scheme.Hom.fromNormalization g
    letI : IsNoetherian N := by
      have : IsNoetherian D := by
        have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
        have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
        exact ⟨⟩
      have : IsFinite nu := by
        convert normalization_finite_at_generic_residue_field_coproduct k D rho
      exact TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType nu
    ∀ (Z : Set N) (hZ : Z ∈ irreducibleComponents N),
      IsOpenImmersion (N.irreducibleComponentι Z hZ) := by
  intro g N nu Z hZ
  classical
  let ι := {W : Set D // W ∈ irreducibleComponents D}
  have : IsNoetherian D := by
    have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
    have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
    exact ⟨⟩
  have : Finite ι := finite_irreducibleComponents_of_isNoetherian.to_subtype
  let S := ∐ fun i : ι => Spec (D.residueField (IsIrreducible.genericPoint i.property.1))
  have : ∀ i : ι,
      IsAffineHom (D.fromSpecResidueField (IsIrreducible.genericPoint i.property.1)) := by
    intro i
    refine ⟨fun U hU => ?_⟩
    let η : D := IsIrreducible.genericPoint i.property.1
    by_cases hη : η ∈ U
    · rw [Scheme.fromSpecResidueField_preimage_eq_top η hη]
      exact isAffineOpen_top _
    · have hbot : D.fromSpecResidueField η ⁻¹ᵁ U = ⊥ := by
        ext y
        constructor
        · intro hy
          have hy' : D.fromSpecResidueField η y ∈ U := by
            simpa [Scheme.Hom.mem_preimage] using hy
          rw [Scheme.fromSpecResidueField_apply] at hy'
          exact (hη hy').elim
        · intro hy
          simp at hy
      rw [hbot]
      exact isAffineOpen_bot _
  let famSch : ι → Scheme.{u} := fun i =>
    Spec (D.residueField (IsIrreducible.genericPoint i.property.1))
  have hcover : (⨆ i, (Sigma.ι famSch i).opensRange) = (⊤ : S.Opens) := by
    apply le_antisymm le_top
    intro x _
    let p := (sigmaMk famSch).symm x
    have hxι : (Sigma.ι famSch p.fst) p.snd = x := by
      have h : sigmaMk famSch ⟨p.fst, p.snd⟩ = x := (sigmaMk famSch).apply_symm_apply x
      simpa only [sigmaMk_mk] using h
    exact (TopologicalSpace.Opens.mem_iSup).mpr
      ⟨p.fst, (Scheme.Hom.mem_opensRange).mpr ⟨p.snd, hxι⟩⟩
  have : IsAffineHom g := by
    refine ⟨fun W hW => ?_⟩
    let fam : ι → S.Opens := fun i => (Sigma.ι famSch i).opensRange ⊓ (g ⁻¹ᵁ W)
    have hsup : (⨆ i, fam i) = g ⁻¹ᵁ W := by
      apply le_antisymm
      · exact iSup_le fun _ => inf_le_right
      · intro x hx
        have hxTop : x ∈ (⨆ i, (Sigma.ι famSch i).opensRange : S.Opens) := by
          rw [hcover]
          trivial
        obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp hxTop
        exact (TopologicalSpace.Opens.mem_iSup).mpr ⟨i, ⟨hi, hx⟩⟩
    have haff : ∀ i, IsAffineOpen (fam i) := by
      intro i
      let fi := D.fromSpecResidueField (IsIrreducible.genericPoint i.property.1)
      have : IsAffineHom fi := inferInstance
      have hpre : IsAffineOpen (fi ⁻¹ᵁ W) := hW.preimage fi
      have himage : (Sigma.ι famSch i) ''ᵁ (fi ⁻¹ᵁ W) = fam i := by
        have hcomp : Sigma.ι famSch i ≫ g = fi :=
          Sigma.ι_comp_desc
            (fun j : ι => D.fromSpecResidueField (IsIrreducible.genericPoint j.property.1)) i
        rw [← hcomp, Scheme.Hom.comp_preimage]
        exact Scheme.Hom.image_preimage_eq_opensRange_inf (Sigma.ι famSch i) (g ⁻¹ᵁ W)
      rw [← himage]
      exact hpre.image_of_isOpenImmersion (Sigma.ι famSch i)
    have hdisj : Pairwise (Function.onFun Disjoint fam) := by
      intro i j hij
      exact Disjoint.mono inf_le_left inf_le_left
        (disjoint_opensRange_sigmaι famSch i j hij)
    rw [← hsup]
    exact IsAffineOpen.iSup_of_disjoint haff hdisj
  let cov : S.OpenCover :=
    Scheme.Cover.mkOfCovers ι famSch (fun i => Sigma.ι famSch i) (fun x => by
      have hx : x ∈ (⨆ i, (Sigma.ι famSch i).opensRange : S.Opens) := by
        rw [hcover]
        trivial
      obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp hx
      obtain ⟨y, rfl⟩ := (Scheme.Hom.mem_opensRange).mp hi
      exact ⟨i, y, rfl⟩)
  have : IsLocallyNoetherian S :=
    (isLocallyNoetherian_iff_openCover cov).mpr fun i => by
      have : IsLocallyNoetherian (famSch i) := inferInstance
      simpa only [cov, Scheme.Cover.mkOfCovers] using this
  have : TauCeti.AlgebraicGeometry.IsNormalScheme S :=
    (TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover cov).mpr fun i => by
      have : TauCeti.AlgebraicGeometry.IsNormalScheme (famSch i) := inferInstance
      simpa only [cov, Scheme.Cover.mkOfCovers] using this
  have : TauCeti.AlgebraicGeometry.IsNormalScheme N :=
    Scheme.Hom.isNormalScheme_normalization g
  have : IsNoetherian N := by
    have : IsFinite nu := by
      convert normalization_finite_at_generic_residue_field_coproduct k D rho
    exact TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType nu
  have hstalk : ∀ x : N,
      IsDomain (N.presheaf.stalk x) ∧ IsIntegrallyClosed (N.presheaf.stalk x) :=
    (TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk (X := N)).mp inferInstance
  have hcomp := irreducible_component_open_integral N hstalk Z hZ
  have hZopen : IsOpen Z := hcomp.1
  have hrange : Set.range (N.irreducibleComponentι Z hZ) = Z := by
    rw [Scheme.irreducibleComponentι]
    refine (Scheme.IdealSheafData.range_subschemeι
      (I := N.irreducibleComponentIdeal Z hZ)).trans ?_
    rfl
  let U : N.Opens := ⟨Z, hZopen⟩
  have hsub : Set.range (N.irreducibleComponentι Z hZ) ⊆ Set.range U.ι := by
    rw [hrange, Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  let lift : N.irreducibleComponent Z hZ ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (N.irreducibleComponentι Z hZ) hsub
  have hfac : lift ≫ U.ι = N.irreducibleComponentι Z hZ :=
    IsOpenImmersion.lift_fac U.ι (N.irreducibleComponentι Z hZ) hsub
  have : IsPreimmersion (lift ≫ U.ι) := by
    rw [hfac]
    infer_instance
  have : IsPreimmersion lift := IsPreimmersion.of_comp lift U.ι
  have hsurj : Function.Surjective lift := by
    intro y
    have hy : U.ι y ∈ Set.range (N.irreducibleComponentι Z hZ) := by
      rw [hrange]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    calc
      U.ι (lift x) = (lift ≫ U.ι) x := (Scheme.Hom.comp_apply lift U.ι x).symm
      _ = N.irreducibleComponentι Z hZ x := congrArg (fun k => k x) hfac
      _ = U.ι y := hx
  have : Surjective lift := ⟨hsurj⟩
  have : IsClosedImmersion lift := IsClosedImmersion.of_isPreimmersion lift (by
    rw [Set.range_eq_univ.mpr hsurj]
    exact isClosed_univ)
  have : IsReduced N := TauCeti.AlgebraicGeometry.IsNormalScheme.isReduced N
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsIso lift := isIso_of_isClosedImmersion_of_surjective lift
  rw [← hfac]
  infer_instance
