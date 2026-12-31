module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.projective_bundle_quotient_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_comparison_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.quotient_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_linearization_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles HodgeAtoms.Stack
  _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- The linearization of `exists_linearization_of_equivariant_projectiveBundle`, whose quotient
map is the one obtained from the universal quotient. -/
theorem exists_canonical_linearization_of_equivariant_projectiveBundle
    {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : Scheme.{0}} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    (E : X.Modules) [E.IsQuasicoherent]
    (lin : CoherentLinearizationGeneral (G := G) p E)
    {Y : Scheme.{0}} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (π : Y ⟶ X) (hπ : π ≫ p = pY)
    (Gπ : (Over.forget S).obj (G ⊗ Over.mk pY) ⟶ (Over.forget S).obj (G ⊗ Over.mk p))
    (hjA : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)) ≫ π =
      Gπ ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
    (hjQ : Gπ ≫ (Over.forget S).map (snd G (Over.mk p)) = (Over.forget S).map (snd G (Over.mk pY)) ≫ π)
    (hjF : Gπ ≫ (fst G (Over.mk p)).left = (fst G (Over.mk pY)).left)
    (i : Y ⟶ Scheme.Modules.projectiveBundle E) (hi : i ≫ Scheme.Modules.projectiveBundleπ E = π)
    (hf : ∀ f : (Over.forget S).obj (G ⊗ Over.mk pY) ⟶
        Limits.pullback (Scheme.Modules.projectiveBundleπ E) ((Over.forget S).map (snd G (Over.mk p))),
      f ≫ pullback.fst _ _ = (Over.forget S).map (snd G (Over.mk pY)) ≫ i →
      f ≫ pullback.snd _ _ = Gπ →
      (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)) ≫ i =
        f ≫ inducedProjectiveBundleActionGeneral p E lin)
    (N : Y.Modules) (hN : SheafOfModules.IsCoherent N)
    (e : N ≅ (Scheme.Modules.pullback
      (i ≫ (projectiveBundleIsoRelativeProj
        (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).hom)).obj
      (((gradedSymmetricAlgebra X).obj
        (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).obj.relativeProjTwistingSheaf 1)) :
    ∃ (s : (Scheme.Modules.pullback π).obj E ⟶ N)
      (linM : CoherentLinearizationGeneral (G := G) pY ((Scheme.Modules.pullback π).obj E))
      (lin' : CoherentLinearizationGeneral (G := G) pY N),
      Epi s ∧
      (let φ := lin.pullbackIso.hom
      let Φ : (Scheme.Modules.pullback ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).obj ((Scheme.Modules.pullback π).obj E) ⟶
          (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pY)))).obj ((Scheme.Modules.pullback π).obj E) :=
        (Scheme.Modules.pullbackComp ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY))) π).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app E ≫
          (Scheme.Modules.pullbackComp Gπ ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).inv.app E ≫
          (Scheme.Modules.pullback Gπ).map φ ≫
          (Scheme.Modules.pullbackComp Gπ ((Over.forget S).map (snd G (Over.mk p)))).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
          (Scheme.Modules.pullbackComp ((Over.forget S).map (snd G (Over.mk pY))) π).inv.app E
      linM.pullbackIso.hom = Φ) ∧
      (Scheme.Modules.pullback ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).map s ≫ lin'.pullbackIso.hom =
        linM.pullbackIso.hom ≫ (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pY)))).map s ∧
      ∀ hp : (i ≫ (projectiveBundleIsoRelativeProj
          (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).hom) ≫
            ((gradedSymmetricAlgebra X).obj
              (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).obj.relativeProjToBase = π,
        s ≫ e.hom = (Scheme.Modules.pullbackCongr hp).inv.app E ≫
          (Scheme.Modules.pullbackComp (i ≫ (projectiveBundleIsoRelativeProj
            (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).hom) _).inv.app E ≫
          (Scheme.Modules.pullback (i ≫ (projectiveBundleIsoRelativeProj
            (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).hom)).map
              (HodgeAtoms.Stack.relProjDegreeOneQuotient
                (⟨E, inferInstance⟩ : QuasicoherentSheaf X)) := by
  set aY := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)) with haYdef
  set qY := (Over.forget S).map (snd G (Over.mk pY)) with hqYdef
  set a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) with hadef
  set q := (Over.forget S).map (snd G (Over.mk p)) with hqdef
  have : SheafOfModules.IsCoherent E := lin.isCoherent
  have : E.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType E
  have hcoh : SheafOfModules.IsCoherent ((Scheme.Modules.pullback π).obj E) :=
    qc_finite_type_is_coherent_module _
  obtain ⟨linM, hlinM⟩ := CoherentLinearizationGeneral.exists_ofEquivariant p pY E lin π hπ
    hcoh Gπ hjA hjQ hjF
  obtain ⟨hqE, cmp, hcmpπ, hchart, hact⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq p E lin
  have hfst := chartComparison_fst q E ((Scheme.Modules.pullback q).obj E) (Iso.refl _) cmp
    hcmpπ hchart
  have hlift : (qY ≫ i) ≫ Scheme.Modules.projectiveBundleπ E = Gπ ≫ q := by
    rw [Category.assoc, hi, hjQ]
  let f := pullback.lift (qY ≫ i) Gπ hlift
  have hj : (f ≫ cmp.inv) ≫ Scheme.Modules.projectiveBundleπ
      ((Scheme.Modules.pullback q).obj E) = Gπ := by
    rw [Category.assoc, ← hcmpπ, Iso.inv_hom_id_assoc]
    exact pullback.lift_snd _ _ _
  have haj : aY ≫ i = (f ≫ cmp.inv) ≫ Scheme.Modules.projectiveBundleMap a E
      ((Scheme.Modules.pullback q).obj E) lin.pullbackIso.hom := by
    refine (hf f (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans ?_
    rw [hact, Category.assoc]
  have hqj : qY ≫ i = (f ≫ cmp.inv) ≫ Scheme.Modules.projectiveBundleMap q E
      ((Scheme.Modules.pullback q).obj E) (𝟙 _) := by
    have h : cmp.inv ≫ Scheme.Modules.projectiveBundleMap q E
        ((Scheme.Modules.pullback q).obj E) (𝟙 _) =
        pullback.fst (Scheme.Modules.projectiveBundleπ E) q :=
      (Iso.inv_comp_eq cmp).2 hfst.symm
    rw [Category.assoc, h]
    exact (pullback.lift_fst _ _ _).symm
  have hp0 : (i ≫ (projectiveBundleIsoRelativeProj
      (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).hom) ≫
        ((gradedSymmetricAlgebra X).obj
          (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).obj.relativeProjToBase = π := by
    rw [Category.assoc, HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase, hi]
  have hquot := exists_canonical_quotient_transport_of_projectiveBundle a q
    (⟨E, inferInstance⟩ : QuasicoherentSheaf X)
    (⟨(Scheme.Modules.pullback q).obj E, hqE⟩ :
      QuasicoherentSheaf ((Over.forget S).obj (G ⊗ Over.mk p)))
    lin.pullbackIso.hom (𝟙 _) Gπ aY qY π hjA hjQ i hi (f ≫ cmp.inv) hj haj hqj hp0
  dsimp only at hquot
  obtain ⟨s, hsdef, hs, θ, hθ⟩ := hquot
  let s' : (Scheme.Modules.pullback π).obj E ⟶ N := s ≫ e.inv
  have hs' : Epi s' := epi_comp s e.inv
  let θ' := (Scheme.Modules.pullback aY).mapIso e ≪≫ θ ≪≫
    (Scheme.Modules.pullback qY).mapIso e.symm
  have h : (Scheme.Modules.pullback aY).map s' ≫ θ'.hom =
      linM.pullbackIso.hom ≫ (Scheme.Modules.pullback qY).map s' := by
    simp only [s', θ', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
      Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [reassoc_of% hθ, hlinM]
    simp only [IsIso.inv_id, Category.comp_id, Category.assoc]
    rfl
  obtain ⟨lin', hlin'⟩ := CoherentLinearizationGeneral.exists_of_quotient pY linM s' hN θ' h
  refine ⟨s', linM, lin', hs', hlinM, ?_, fun _ => ?_⟩
  · rw [hlin']
    exact h
  · simp only [s', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hsdef

/-- If `i : Y ⟶ P(E)` intertwines the action on `Y` with the action on the projective bundle of a
linearized sheaf `E`, then the restriction of `O(1)` to `Y` is linearized, compatibly with the
pullback of the linearization of `E` along the universal quotient. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.projective_bundle_restriction_linearization"]
theorem exists_linearization_of_equivariant_projectiveBundle
    {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : Scheme.{0}} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    (E : X.Modules) [E.IsQuasicoherent]
    (lin : CoherentLinearizationGeneral (G := G) p E)
    {Y : Scheme.{0}} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (π : Y ⟶ X) (hπ : π ≫ p = pY)
    (Gπ : (Over.forget S).obj (G ⊗ Over.mk pY) ⟶ (Over.forget S).obj (G ⊗ Over.mk p))
    (hjA : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)) ≫ π =
      Gπ ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
    (hjQ : Gπ ≫ (Over.forget S).map (snd G (Over.mk p)) = (Over.forget S).map (snd G (Over.mk pY)) ≫ π)
    (hjF : Gπ ≫ (fst G (Over.mk p)).left = (fst G (Over.mk pY)).left)
    (i : Y ⟶ Scheme.Modules.projectiveBundle E) (hi : i ≫ Scheme.Modules.projectiveBundleπ E = π)
    (hf : ∀ f : (Over.forget S).obj (G ⊗ Over.mk pY) ⟶
        Limits.pullback (Scheme.Modules.projectiveBundleπ E) ((Over.forget S).map (snd G (Over.mk p))),
      f ≫ pullback.fst _ _ = (Over.forget S).map (snd G (Over.mk pY)) ≫ i →
      f ≫ pullback.snd _ _ = Gπ →
      (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)) ≫ i =
        f ≫ inducedProjectiveBundleActionGeneral p E lin)
    (N : Y.Modules) (hN : SheafOfModules.IsCoherent N)
    (e : N ≅ (Scheme.Modules.pullback
      (i ≫ (projectiveBundleIsoRelativeProj
        (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).hom)).obj
      (((gradedSymmetricAlgebra X).obj
        (⟨E, inferInstance⟩ : QuasicoherentSheaf X)).obj.relativeProjTwistingSheaf 1)) :
    ∃ (s : (Scheme.Modules.pullback π).obj E ⟶ N)
      (linM : CoherentLinearizationGeneral (G := G) pY ((Scheme.Modules.pullback π).obj E))
      (lin' : CoherentLinearizationGeneral (G := G) pY N),
      Epi s ∧
      (let φ := lin.pullbackIso.hom
      let Φ : (Scheme.Modules.pullback ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).obj ((Scheme.Modules.pullback π).obj E) ⟶
          (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pY)))).obj ((Scheme.Modules.pullback π).obj E) :=
        (Scheme.Modules.pullbackComp ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY))) π).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app E ≫
          (Scheme.Modules.pullbackComp Gπ ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).inv.app E ≫
          (Scheme.Modules.pullback Gπ).map φ ≫
          (Scheme.Modules.pullbackComp Gπ ((Over.forget S).map (snd G (Over.mk p)))).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
          (Scheme.Modules.pullbackComp ((Over.forget S).map (snd G (Over.mk pY))) π).inv.app E
      linM.pullbackIso.hom = Φ) ∧
      (Scheme.Modules.pullback ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).map s ≫ lin'.pullbackIso.hom =
        linM.pullbackIso.hom ≫ (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pY)))).map s := by
  obtain ⟨s, linM, lin', hs, hΦ, hc, -⟩ :=
    exists_canonical_linearization_of_equivariant_projectiveBundle p E lin pY π hπ Gπ hjA hjQ hjF
      i hi hf N hN e
  exact ⟨s, linM, lin', hs, hΦ, hc⟩

end HodgeAtoms
