module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_twist_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms

/-- A line bundle which is the restriction of `𝒪(1)` along an immersion over the base into the
projective bundle of a quasi-coherent sheaf of finite type is relatively ample. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.immersion_projective_bundle_ample"]
theorem isSheafRelativelyAmple_of_immersion_projectiveBundle {S W : Scheme.{0}}
    (F : QuasicoherentSheaf S) [F.obj.IsFiniteType] (w : W ⟶ S) [QuasiCompact w]
    (i : W ⟶ projectiveBundle S F.obj) [IsImmersion i]
    (hw : i ≫ projectiveBundle.projection S F.obj = w) (L : InvertibleSheaf W)
    (e : L.obj ≅ (Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S F.obj 1).obj) :
    IsSheafRelativelyAmple w L := by
  rw [isSheafRelativelyAmple_iff]
  refine ⟨inferInstance, fun s => ?_⟩
  obtain ⟨V, hV, hsV, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (x := s) (U := ⊤) trivial
  have : IsAffine (V : Scheme.{0}) := hV
  let G : QuasicoherentSheaf (V : Scheme.{0}) := (QuasicoherentSheaf.pullback V.ι).obj F
  have : G.obj.IsFiniteType := by
    rw [QuasicoherentSheaf.pullback_obj_obj]
    exact Scheme.Modules.isFiniteType_pullback V.ι F.obj
  let N : (V : Scheme.{0}).Modules := G.obj
  have : N.IsQuasicoherent := G.property
  have : N.IsFiniteType := ‹G.obj.IsFiniteType›
  have : Module.Finite Γ((V : Scheme.{0}), ⊤) Γ(N, ⊤) :=
    (affine_finite_generation ⊤ (isAffineOpen_top (V : Scheme.{0})) N
      (Or.inr ⟨inferInstance, inferInstance⟩)).1
  obtain ⟨I, hI, q, hq⟩ := Scheme.Modules.exists_epi_free_of_finite N
  let E : QuasicoherentSheaf (V : Scheme.{0}) := QuasicoherentSheaf.free (V : Scheme.{0}) I
  let q' : E.obj ⟶ G.obj := q
  have : Epi q' := hq
  have hpb := projectiveBundle.isPullback V.ι F
  have hcomm : (w ∣_ V) ≫ V.ι = ((w ⁻¹ᵁ V).ι ≫ i) ≫ projectiveBundle.projection S F.obj := by
    rw [morphismRestrict_ι, Category.assoc, hw]
  let k : (w ⁻¹ᵁ V).toScheme ⟶ projectiveBundle (V : Scheme.{0}) G.obj :=
    hpb.lift (w ∣_ V) ((w ⁻¹ᵁ V).ι ≫ i) hcomm
  have hk₁ : k ≫ projectiveBundle.projection (V : Scheme.{0}) G.obj = w ∣_ V :=
    hpb.lift_fst _ _ _
  have hk₂ : k ≫ projectiveBundle.pullbackHom V.ι F = (w ⁻¹ᵁ V).ι ≫ i := hpb.lift_snd _ _ _
  have : IsOpenImmersion (projectiveBundle.pullbackHom V.ι F) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb inferInstance
  have : IsImmersion (k ≫ projectiveBundle.pullbackHom V.ι F) := by
    rw [hk₂]
    infer_instance
  have : IsImmersion k := IsImmersion.of_comp k (projectiveBundle.pullbackHom V.ι F)
  have : IsClosedImmersion (projectiveBundle.mapOfEpi q') :=
    projectiveBundle.isClosedImmersion_mapOfEpi q'
  have hj : IsImmersion (k ≫ projectiveBundle.mapOfEpi q') := inferInstance
  refine ⟨V, hsV, 1, Nat.one_pos, E, ⟨inferInstance, inferInstance⟩,
    k ≫ projectiveBundle.mapOfEpi q', hj, ?_, ?_⟩
  · change (k ≫ projectiveBundle.mapOfEpi q') ≫ projectiveBundle.projection _ E.obj = w ∣_ V
    rw [Category.assoc, projectiveBundle.mapOfEpi_projection, hk₁]
  · obtain ⟨t⟩ := sectionsMapPullsO1_twist_pullback V.ι F
    let M := (InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L
    have h1 : (TauCeti.tensorPow M 1).obj ≅ M.obj := by
      refine (ObjectProperty.ι _).mapIso (?_ : TauCeti.tensorPow M 1 ≅ M)
      rw [TauCeti.tensorPow_succ, TauCeti.tensorPow_zero]
      exact ρ_ M
    have h2 : M.obj ≅ (Scheme.Modules.pullback (w ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S F.obj 1).obj) :=
      (Scheme.Modules.pullback (w ⁻¹ᵁ V).ι).mapIso e
    have h3 : (Scheme.Modules.pullback (w ⁻¹ᵁ V).ι).obj
          ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S F.obj 1).obj) ≅
        (Scheme.Modules.pullback k).obj
          ((Scheme.Modules.pullback (projectiveBundle.pullbackHom V.ι F)).obj
            (projectiveBundle.twistingSheaf S F.obj 1).obj) :=
      (Scheme.Modules.pullbackComp _ _).app _ ≪≫
        (Scheme.Modules.pullbackCongr hk₂.symm).app _ ≪≫
        ((Scheme.Modules.pullbackComp _ _).app _).symm
    have h4 : (Scheme.Modules.pullback k).obj
          (projectiveBundle.twistingSheaf (V : Scheme.{0}) G.obj 1).obj ≅
        (Scheme.Modules.pullback (k ≫ projectiveBundle.mapOfEpi q')).obj
          (projectiveBundle.twistingSheaf (V : Scheme.{0}) E.obj 1).obj :=
      (Scheme.Modules.pullback k).mapIso
          (projectiveBundle.mapOfEpiTwistingSheafIso q' 1).symm ≪≫
        (Scheme.Modules.pullbackComp _ _).app _
    exact ⟨h1 ≪≫ h2 ≪≫ h3 ≪≫ (Scheme.Modules.pullback k).mapIso t ≪≫ h4⟩

end HodgeAtoms
