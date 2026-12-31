module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open
public import Mathlib.AlgebraicGeometry.QuasiAffine

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- Over an algebraically closed field, let `D` be a reduced scheme, locally of finite type and
quasi-compact, all of whose irreducible components have dimension one. Every irreducible
component of the normalization of `D` in the coproduct of the spectra of the residue fields at
the generic points of its irreducible components is smooth of relative dimension one over the
field. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_smooth_relative_dimension_one"]
theorem normalization_component_smoothOfRelativeDimension_one
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (rho : D ⟶ Spec (CommRingCat.of k)) [IsReduced D]
    [LocallyOfFiniteType rho] [QuasiCompact rho]
    (hdim : ∀ W ∈ irreducibleComponents D, topologicalKrullDim W = 1) :
    let g := Sigma.desc
      (fun Z : irreducibleComponents D => D.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := generic_residue_field_coproduct_quasi_compact k D rho
    letI : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated k D rho
    let N := Scheme.Hom.normalization g
    let nu := Scheme.Hom.fromNormalization g
    letI : IsFinite nu := normalization_finite_at_generic_residue_field_coproduct k D rho
    letI : IsNoetherian N := {
      __ := LocallyOfFiniteType.isLocallyNoetherian (nu ≫ rho)
      __ := QuasiCompact.compactSpace_of_compactSpace (nu ≫ rho) }
    ∀ (Z : Set N) (hZ : Z ∈ irreducibleComponents N),
      SmoothOfRelativeDimension 1 (N.irreducibleComponentι Z hZ ≫ nu ≫ rho) := by
  intro g N nu Z hZ
  have : QuasiCompact g := generic_residue_field_coproduct_quasi_compact k D rho
  have : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated k D rho
  have : IsFinite nu := normalization_finite_at_generic_residue_field_coproduct k D rho
  have : IsNoetherian N := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (nu ≫ rho)
    __ := QuasiCompact.compactSpace_of_compactSpace (nu ≫ rho) }
  have : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian rho
    __ := QuasiCompact.compactSpace_of_compactSpace rho }
  have hdimD : topologicalKrullDim D ≤ 1 := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    refine iSup_le fun C => ?_
    exact (hdim C.1 C.2).le
  have hdimN : topologicalKrullDim N ≤ 1 := by
    have hle :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE (d := 0) nu
    exact hle.trans (by simpa using hdimD)
  have hAffPt (W : irreducibleComponents D) :
      IsAffineHom (D.fromSpecResidueField W.property.1.genericPoint) := by
    refine ⟨fun U _ => ?_⟩
    by_cases hx : W.property.1.genericPoint ∈ U
    · convert isAffineOpen_top (Spec (D.residueField W.property.1.genericPoint))
      ext s
      simp [Scheme.fromSpecResidueField_apply, hx]
    · convert isAffineOpen_bot (Spec (D.residueField W.property.1.genericPoint))
      ext s
      simp [Scheme.fromSpecResidueField_apply, hx]
  let comp := fun W : irreducibleComponents D =>
    Spec (D.residueField W.property.1.genericPoint)
  let S := ∐ comp
  have hLocS : IsLocallyNoetherian S := by
    refine (isLocallyNoetherian_iff_openCover (sigmaOpenCover comp)).2 fun i => ?_
    change IsLocallyNoetherian (comp i)
    infer_instance
  have hNormS : TauCeti.AlgebraicGeometry.IsNormalScheme S := by
    refine (TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover (sigmaOpenCover comp)).2
      fun i => ?_
    change TauCeti.AlgebraicGeometry.IsNormalScheme (comp i)
    infer_instance
  have : Finite (irreducibleComponents D) :=
    finite_irreducibleComponents_of_isNoetherian.to_subtype
  have hcomp (W : irreducibleComponents D) : Sigma.ι comp W ≫ g =
      D.fromSpecResidueField W.property.1.genericPoint :=
    Sigma.ι_comp_desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint) W
  have hpt (W : irreducibleComponents D) (x : comp W) :
      D.fromSpecResidueField W.property.1.genericPoint x = W.property.1.genericPoint :=
    Scheme.fromSpecResidueField_apply _ x
  have hAff : IsAffineHom g := by
    refine ⟨fun V _ => ?_⟩
    let s : Set (irreducibleComponents D) :=
      {W | W.property.1.genericPoint ∈ (V : Set D)}
    have hs : s.Finite := s.toFinite
    have hpiece : ∀ W ∈ s, IsAffineOpen (Sigma.ι comp W).opensRange := fun W _ =>
      isAffineOpen_opensRange (Sigma.ι comp W)
    have hdisj :
        s.Pairwise (fun W W' =>
          Disjoint ((Sigma.ι comp W).opensRange) ((Sigma.ι comp W').opensRange)) :=
      fun W _ W' _ hne => disjoint_opensRange_sigmaι comp W W' hne
    convert IsAffineOpen.biSup_of_disjoint hs hpiece hdisj using 1
    ext p
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, SetLike.mem_coe,
      TopologicalSpace.Opens.mem_iSup]
    constructor
    · intro hp
      obtain ⟨⟨W, x⟩, rfl⟩ := (sigmaMk comp).surjective p
      rw [sigmaMk_mk] at hp ⊢
      refine ⟨W, ?_⟩
      rw [TopologicalSpace.Opens.mem_iSup]
      refine ⟨?_, ⟨x, rfl⟩⟩
      rw [← Scheme.Hom.comp_apply, hcomp W, hpt W x] at hp
      exact hp
    · rintro ⟨W, hW⟩
      rw [TopologicalSpace.Opens.mem_iSup] at hW
      obtain ⟨hWs, ⟨x, rfl⟩⟩ := hW
      rw [← Scheme.Hom.comp_apply, hcomp W, hpt W x]
      exact hWs
  have hNormN : TauCeti.AlgebraicGeometry.IsNormalScheme N :=
    Scheme.Hom.isNormalScheme_normalization g
  have hRegN : TauCeti.AlgebraicGeometry.IsRegular N :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one hdimN
  let f := N.irreducibleComponentι Z hZ ≫ nu ≫ rho
  have : LocallyOfFiniteType f := inferInstance
  have : IrreducibleSpace (N.irreducibleComponent Z hZ) := inferInstance
  have hOpen : IsOpenImmersion (N.irreducibleComponentι Z hZ) :=
    component_inclusion_open k D rho Z hZ
  have hRegC : TauCeti.AlgebraicGeometry.IsRegular (N.irreducibleComponent Z hZ) :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion (N.irreducibleComponentι Z hZ)
  have : ∀ x : N.irreducibleComponent Z hZ,
      IsRegularLocalRing ((N.irreducibleComponent Z hZ).presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk x
  have : Smooth f := f.smooth_of_isRegularLocalRing_stalk
  have hDim : topologicalKrullDim (N.irreducibleComponent Z hZ) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (N.irreducibleComponentι Z hZ).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
        hdimN
    · have hW : closure (nu '' Z) ∈ irreducibleComponents D :=
        (normalization_component_bijection k D rho).mapsTo hZ
      have hZclosed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
      have hclosed : IsClosed (nu '' Z) := nu.isClosedMap _ hZclosed
      rw [hclosed.closure_eq] at hW
      rw [← hdim _ hW]
      have : QuasiSober (nu '' Z : Set D) := hclosed.isClosedEmbedding_subtypeVal.quasiSober
      let φ : N.irreducibleComponent Z hZ → (nu '' Z : Set D) :=
        fun x => ⟨nu (N.irreducibleComponentι Z hZ x), ⟨_, x.property, rfl⟩⟩
      have hφc : IsClosedMap φ := by
        intro A hA
        have h1 : IsClosed (nu '' (N.irreducibleComponentι Z hZ '' A)) :=
          nu.isClosedMap _ ((N.irreducibleComponentι Z hZ).isClosedEmbedding.isClosedMap _ hA)
        refine isClosed_induced_iff.2 ⟨_, h1, ?_⟩
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, hay⟩
          exact ⟨a, ha, Subtype.ext hay⟩
        · rintro ⟨a, ha, hay⟩
          exact ⟨_, ⟨a, ha, rfl⟩, congrArg Subtype.val hay⟩
      have hφs : Function.Surjective φ := by
        rintro ⟨_, z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
      exact SpecializingMap.topologicalKrullDim_le_of_surjective hφc.specializingMap hφs
  exact TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq f hDim
