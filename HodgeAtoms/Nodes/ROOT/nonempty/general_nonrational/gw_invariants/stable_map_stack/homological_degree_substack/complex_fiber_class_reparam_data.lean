module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberFamilyOf
import TauCeti.Topology.Irreducible
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_source_curve_iso
import HodgeAtoms.Nodes.«def».concept.gw.generic_point_coproduct_iso_of_scheme_iso
import HodgeAtoms.Nodes.«def».concept.gw.normalization_iso_of_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.generic_points.component_open_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_separated

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)



/-- The composed maps from corresponding normalized fiber components to `Y` agree up to
reparametrization of `P`. -/
@[blueprint "complex_fiber_class_reparam_data"]
theorem complexFiberFamily_reparam
    (Y : Over B) (S T : Over B) (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (ζ : Stack.MarkedMapObject Y.hom T.hom n)
    (s : ComplexPoint S) (t : ComplexPoint T)
    (p : ComplexFiberParametrization Y n ξ s) (q : ComplexFiberParametrization Y n ζ t)
    (e : (Stack.markedMapPull Y.hom n s).obj ξ ≅ (Stack.markedMapPull Y.hom n t).obj ζ) :
    ∃ (e' : complexFiberComponents Y n ξ s ≃ complexFiberComponents Y n ζ t)
      (a : ∀ v, P ≅ P),
      ∀ v,
        let g₁ : P ⟶ Y := complexFiberFamilyOf Y n ξ s p v
        let g₂ : P ⟶ Y := complexFiberFamilyOf Y n ζ t q (e' v)
        g₁ = (a v).hom ≫ g₂ := by
  -- Fiber curves and their normalization geometry, both sides.
  let D₁ : Scheme := pullback ξ.of.obj.curve.toBase s.left
  let D₂ : Scheme := pullback ζ.of.obj.curve.toBase t.left
  have : PrestableFamily ξ.of.obj.curve.toBase := ξ.of.obj.curve.prestableFamily
  have : PrestableFamily ζ.of.obj.curve.toBase := ζ.of.obj.curve.prestableFamily
  have : PrestableFamily (pullback.snd ξ.of.obj.curve.toBase s.left) :=
    inferInstanceAs (PrestableFamily (pullback.snd ξ.of.obj.curve.toBase s.left))
  have : PrestableFamily (pullback.snd ζ.of.obj.curve.toBase t.left) :=
    inferInstanceAs (PrestableFamily (pullback.snd ζ.of.obj.curve.toBase t.left))
  have hn₁ := prestableFamily_geometricFiber_nodal ξ.of.obj.curve.toBase ℂ s.left
  have hn₂ := prestableFamily_geometricFiber_nodal ζ.of.obj.curve.toBase ℂ t.left
  have : IsReduced D₁ := hn₁.1
  have : IsReduced D₂ := hn₂.1
  have : IsProper (pullback.snd ξ.of.obj.curve.toBase s.left) := inferInstance
  have : IsProper (pullback.snd ζ.of.obj.curve.toBase t.left) := inferInstance
  obtain ⟨_, _, _, _, hbij₁, _⟩ := generic_point_normalization_geometry ℂ D₁
    (pullback.snd ξ.of.obj.curve.toBase s.left) hn₁.2.1
  obtain ⟨_, _, _, _, hbij₂, _⟩ := generic_point_normalization_geometry ℂ D₂
    (pullback.snd ζ.of.obj.curve.toBase t.left) hn₂.2.1
  have hbp := p.bijective_component hbij₁
  have hbq := q.bijective_component hbij₂
  -- The source-curve isomorphism induced by `e`, over `B` and compatible with the maps to `Y`.
  obtain ⟨eC, heCmap, heCleft⟩ := markedMapFibreDegree_source_curve_iso B Y.left Y.hom n e
  let u : D₁ ≅ D₂ := (Over.forget B).mapIso eC
  have hu_hom : u.hom = eC.hom.left := rfl
  have hmap : u.hom ≫ ((Stack.markedMapPull Y.hom n t).obj ζ).of.obj.map ≫
        pullback.fst Y.hom (𝟙 B) =
      ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.map ≫ pullback.fst Y.hom (𝟙 B) := by
    have h := congrArg Over.Hom.left heCmap
    simp only [Over.comp_left, PrestableMap.postcomp_map] at h
    rw [hu_hom]
    exact h
  have hρ : u.hom ≫ pullback.snd ζ.of.obj.curve.toBase t.left =
      pullback.snd ξ.of.obj.curve.toBase s.left := by
    rw [hu_hom, heCleft]
    exact TauCeti.AlgebraicGeometry.PointedPrestableFamily.Hom.hom_comp_toBase _
  -- Induce an isomorphism of generic-point coproducts, then of normalizations.
  have : QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D₁ =>
      D₁.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_compact ℂ D₁
      (pullback.snd ξ.of.obj.curve.toBase s.left)
  have : QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D₁ =>
      D₁.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_separated ℂ D₁
      (pullback.snd ξ.of.obj.curve.toBase s.left)
  have : QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D₂ =>
      D₂.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_compact ℂ D₂
      (pullback.snd ζ.of.obj.curve.toBase t.left)
  have : QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D₂ =>
      D₂.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_separated ℂ D₂
      (pullback.snd ζ.of.obj.curve.toBase t.left)
  obtain ⟨A, hA⟩ := genericPointCoproductIso_of_iso u
  obtain ⟨φ₁, hφ₁⟩ := exists_fromGenericPointScheme_normalization_iso D₁
  obtain ⟨φ₂, hφ₂⟩ := exists_fromGenericPointScheme_normalization_iso D₂
  obtain ⟨E', hE'⟩ := normalizationIso_of_square_iso _ _ A u hA
  set E : D₁.fromGenericPointScheme.normalization ≅
      D₂.fromGenericPointScheme.normalization := φ₁ ≪≫ E' ≪≫ φ₂.symm with hEdef
  have hE : E.hom ≫ D₂.fromGenericPointScheme.fromNormalization =
      D₁.fromGenericPointScheme.fromNormalization ≫ u.hom := by
    have h2 : φ₂.inv ≫ D₂.fromGenericPointScheme.fromNormalization =
        (Sigma.desc (fun Z : irreducibleComponents D₂ =>
          D₂.fromSpecResidueField Z.property.1.genericPoint)).fromNormalization := by
      calc φ₂.inv ≫ D₂.fromGenericPointScheme.fromNormalization
          = φ₂.inv ≫ (φ₂.hom ≫ (Sigma.desc (fun Z : irreducibleComponents D₂ =>
              D₂.fromSpecResidueField Z.property.1.genericPoint)).fromNormalization) := by
            rw [hφ₂]
        _ = (Sigma.desc (fun Z : irreducibleComponents D₂ =>
              D₂.fromSpecResidueField Z.property.1.genericPoint)).fromNormalization := by
            simp
    calc E.hom ≫ D₂.fromGenericPointScheme.fromNormalization
        = φ₁.hom ≫ (E'.hom ≫ (φ₂.inv ≫ D₂.fromGenericPointScheme.fromNormalization)) := by
          rw [hEdef]; simp [Category.assoc]
      _ = φ₁.hom ≫ (E'.hom ≫ (Sigma.desc (fun Z : irreducibleComponents D₂ =>
            D₂.fromSpecResidueField Z.property.1.genericPoint)).fromNormalization) := by
          rw [h2]
      _ = φ₁.hom ≫ ((Sigma.desc (fun Z : irreducibleComponents D₁ =>
            D₁.fromSpecResidueField Z.property.1.genericPoint)).fromNormalization ≫ u.hom) := by
          rw [hE']
      _ = (φ₁.hom ≫ (Sigma.desc (fun Z : irreducibleComponents D₁ =>
            D₁.fromSpecResidueField Z.property.1.genericPoint)).fromNormalization) ≫ u.hom :=
          (Category.assoc ..).symm
      _ = D₁.fromGenericPointScheme.fromNormalization ≫ u.hom := by rw [hφ₁]
  -- Reindex components: fiber components via `p`, `q`, and the normalization iso `E`.
  set e' : complexFiberComponents Y n ξ s ≃ complexFiberComponents Y n ζ t :=
    (Equiv.ofBijective _ hbp).trans
      ((Scheme.homeoOfIso E).irreducibleComponentsEquiv.trans (Equiv.ofBijective _ hbq).symm)
    with he'def
  have key : ∀ v : complexFiberComponents Y n ξ s,
      ∃ a₀ : ℙ(Fin 2; B) ≅ ℙ(Fin 2; B),
        a₀.hom ≫ ProjectiveSpace.toBase (Fin 2) B = ProjectiveSpace.toBase (Fin 2) B ∧
        (p.iso v).hom ≫
            ((D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p.component v)).ι ≫
            D₁.fromGenericPointScheme.fromNormalization ≫
            ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.map ≫ pullback.fst Y.hom (𝟙 B)) =
          a₀.hom ≫
            ((q.iso (e' v)).hom ≫
              ((D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
                (q.component (e' v))).ι ≫
              D₂.fromGenericPointScheme.fromNormalization ≫
              ((Stack.markedMapPull Y.hom n t).obj ζ).of.obj.map ≫
                pullback.fst Y.hom (𝟙 B))) := by
    intro v
    -- The component of `q` corresponding to `v` is the image of `p`'s component under `E`.
    have hsub : (⟨q.component (e' v), q.component_mem (e' v)⟩ :
        irreducibleComponents D₂.fromGenericPointScheme.normalization) =
        (Scheme.homeoOfIso E).irreducibleComponentsEquiv
          ⟨p.component v, p.component_mem v⟩ := by
      have h : (Equiv.ofBijective _ hbq) (e' v) =
          (Scheme.homeoOfIso E).irreducibleComponentsEquiv
            (Equiv.ofBijective _ hbp v) := by
        rw [he'def]
        simp
      exact h
    have hcomp_eq : q.component (e' v) = E.hom '' p.component v := by
      have hcoe := congrArg
        (fun W : irreducibleComponents D₂.fromGenericPointScheme.normalization =>
          (W : Set D₂.fromGenericPointScheme.normalization)) hsub
      rw [Homeomorph.coe_irreducibleComponentsEquiv_apply, Scheme.coe_homeoOfIso] at hcoe
      exact hcoe
    have hpre : (⇑E.hom) ⁻¹' q.component (e' v) = p.component v := by
      rw [hcomp_eq]
      have hinj : Function.Injective (⇑E.hom) := by
        apply Function.LeftInverse.injective (g := ⇑E.inv)
        intro x
        rw [← Scheme.Hom.comp_apply, E.hom_inv_id]
        rfl
      exact hinj.preimage_image _
    -- The induced isomorphism of open pieces, transported to `p`'s open piece.
    obtain ⟨-, d, hd⟩ := exists_irreducibleComponentOpen_iso E (q.component_mem (e' v))
    let j : (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).toScheme ≅
        (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
          ((⇑E.hom) ⁻¹' q.component (e' v))).toScheme :=
      D₁.fromGenericPointScheme.normalization.isoOfEq
        (congrArg (fun Z => D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen Z)
          hpre.symm)
    have hj : j.hom ≫ (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
          ((⇑E.hom) ⁻¹' q.component (e' v))).ι =
        (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component v)).ι :=
      Scheme.isoOfEq_hom_ι _ _
    let d₂ : (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).toScheme ≅
        (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
          (q.component (e' v))).toScheme :=
      j ≪≫ d
    have hd₂hom : d₂.hom = j.hom ≫ d.hom := rfl
    have hd₂ : d₂.hom ≫ (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
          (q.component (e' v))).ι =
        (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component v)).ι ≫ E.hom := by
      calc d₂.hom ≫ (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
              (q.component (e' v))).ι
          = j.hom ≫ (d.hom ≫ (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
              (q.component (e' v))).ι) := by rw [hd₂hom, Category.assoc]
        _ = j.hom ≫ ((D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
              ((⇑E.hom) ⁻¹' q.component (e' v))).ι ≫ E.hom) := by rw [hd]
        _ = (j.hom ≫ (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
              ((⇑E.hom) ⁻¹' q.component (e' v))).ι) ≫ E.hom := (Category.assoc ..).symm
        _ = (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p.component v)).ι ≫ E.hom := by rw [hj]
    -- The automorphism of `P` and its compatibility over `B`.
    let a₀ : ℙ(Fin 2; B) ≅ ℙ(Fin 2; B) := p.iso v ≪≫ d₂ ≪≫ (q.iso (e' v)).symm
    have ha₀ : a₀.hom ≫ (q.iso (e' v)).hom = (p.iso v).hom ≫ d₂.hom := by
      simp [a₀]
    have hqinv : (q.iso (e' v)).inv ≫ ProjectiveSpace.toBase (Fin 2) B =
        (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
          (q.component (e' v))).ι ≫
          D₂.fromGenericPointScheme.fromNormalization ≫
          pullback.snd ζ.of.obj.curve.toBase t.left := by
      have h := q.iso_over (e' v)
      calc (q.iso (e' v)).inv ≫ ProjectiveSpace.toBase (Fin 2) B
          = (q.iso (e' v)).inv ≫ ((q.iso (e' v)).hom ≫
              (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
                (q.component (e' v))).ι ≫
              D₂.fromGenericPointScheme.fromNormalization ≫
              pullback.snd ζ.of.obj.curve.toBase t.left) := by rw [← h]
        _ = (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
              (q.component (e' v))).ι ≫
              D₂.fromGenericPointScheme.fromNormalization ≫
              pullback.snd ζ.of.obj.curve.toBase t.left := by
            simp
    have hw : a₀.hom ≫ ProjectiveSpace.toBase (Fin 2) B =
        ProjectiveSpace.toBase (Fin 2) B := by
      calc a₀.hom ≫ ProjectiveSpace.toBase (Fin 2) B
          = (p.iso v).hom ≫ d₂.hom ≫
              (D₂.fromGenericPointScheme.normalization.irreducibleComponentOpen
                (q.component (e' v))).ι ≫
              D₂.fromGenericPointScheme.fromNormalization ≫
              pullback.snd ζ.of.obj.curve.toBase t.left := by
            have ha₀hom : a₀.hom = (p.iso v).hom ≫ d₂.hom ≫ (q.iso (e' v)).inv := by
              simp [a₀]
            rw [ha₀hom]
            simp only [Category.assoc]
            rw [hqinv]
        _ = (p.iso v).hom ≫
              (D₁.fromGenericPointScheme.normalization.irreducibleComponentOpen
                (p.component v)).ι ≫
              D₁.fromGenericPointScheme.fromNormalization ≫
              pullback.snd ξ.of.obj.curve.toBase s.left := by
            rw [reassoc_of% hd₂, reassoc_of% hE, hρ]
        _ = ProjectiveSpace.toBase (Fin 2) B := p.iso_over v
    refine ⟨a₀, hw, ?_⟩
    rw [reassoc_of% ha₀, reassoc_of% hd₂, reassoc_of% hE, hmap]
    rfl
  choose a₀ ha₀over ha₀eq using key
  refine ⟨e', fun v => Over.isoMk (a₀ v) (ha₀over v), fun v => ?_⟩
  show complexFiberFamilyOf Y n ξ s p v =
    (Over.isoMk (a₀ v) (ha₀over v)).hom ≫ complexFiberFamilyOf Y n ζ t q (e' v)
  apply Over.OverMorphism.ext
  rw [Over.comp_left, complexFiberFamilyOf_left, complexFiberFamilyOf_left]
  exact ha₀eq v

end HodgeAtoms
