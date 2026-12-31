module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_nat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.quotient_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.pullback_comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.quotient_along_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.base_change_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.trivial_twist

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The twist isomorphisms commute with base change along `j`. -/
theorem twist_square {T U : Scheme.{u}} (j : U ⟶ T)
    (D : T.Modules) [D.IsQuasicoherent] (M : InvertibleSheaf T)
    (D' : U.Modules) [D'.IsQuasicoherent] (M' : InvertibleSheaf U)
    [(D ⊗ M.obj).IsQuasicoherent] [(D' ⊗ M'.obj).IsQuasicoherent]
    (r : (Scheme.Modules.pullback j).obj D ≅ D') [Epi r.hom]
    (rM : (Scheme.Modules.pullback j).obj M.obj ≅ M'.obj)
    (φ : (Scheme.Modules.pullback j).obj (D ⊗ M.obj) ⟶ D' ⊗ M'.obj) [Epi φ]
    (hφ : φ = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) D M.obj ≫
      (r.hom ⊗ₘ rM.hom)) :
    Scheme.Modules.projectiveBundleMap j (D ⊗ M.obj) (D' ⊗ M'.obj) φ ≫
        (schemeProjectiveBundleTwistIso T D M).hom =
      (schemeProjectiveBundleTwistIso U D' M').hom ≫
        Scheme.Modules.projectiveBundleMap j D D' r.hom := by
  subst hφ
  exact schemeProjectiveBundleTwistIso_naturality j D D' M M' r rM

/-- Over an open `U` of the base on which `M` is trivial, the pullback to `P(D ⊗ M)|_U` of
`δ ≫ (t ⊗ 𝟙)` factors through the pullback of the degree-one quotient. -/
theorem twist_quotient_factor_over_open {T U : Scheme.{u}} (j : U ⟶ T)
    [IsOpenImmersion j] (D : QuasicoherentSheaf T) (M : InvertibleSheaf T)
    [D.obj.IsQuasicoherent] [(D.obj ⊗ M.obj).IsQuasicoherent]
    (trivM' : 𝟙_ U.Modules ≅ (Scheme.Modules.pullback j).obj M.obj)
    (hq : (D.obj ⊗ M.obj).IsQuasicoherent)
    (hπ : (schemeProjectiveBundleTwistIso T D.obj M).hom ≫
        Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) =
      Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj)) :
    ∃ (V : Scheme.{u}) (ι : V ⟶ Scheme.Modules.projectiveBundle (D.obj ⊗ M.obj))
      (_ : IsOpenImmersion ι),
      (∀ y, Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj) y ∈ Set.range j →
        y ∈ Set.range ι) ∧
      ∃ h, (Scheme.Modules.pullback ι).map
            (schemeQuasicoherentDegreeOneQuotient ⟨D.obj ⊗ M.obj, hq⟩) ≫ h =
        (Scheme.Modules.pullback ι).map
          (Functor.OplaxMonoidal.δ
              (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj)))
              D.obj M.obj ≫
            (quotientAlong (schemeQuasicoherentDegreeOneQuotient D) (schemeProjectiveBundleTwistIso T D.obj M).hom _ hπ ⊗ₘ 𝟙 _)) := by
  let D' : QuasicoherentSheaf U :=
    ⟨(Scheme.Modules.pullback j).obj D.obj, Scheme.Modules.isQuasicoherent_pullback j D.obj⟩
  haveI : D'.obj.IsQuasicoherent := D'.property
  let M' : InvertibleSheaf U :=
    ⟨(Scheme.Modules.pullback j).obj M.obj, ((InvertibleSheaf.pullback j).obj M).property⟩
  haveI : SheafOfModules.isInvertible U M'.obj := M'.property
  have hq' : (D'.obj ⊗ M'.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj U D'.obj M'.obj
  haveI := hq'
  let DM : QuasicoherentSheaf T := ⟨D.obj ⊗ M.obj, hq⟩
  let DM' : QuasicoherentSheaf U := ⟨D'.obj ⊗ M'.obj, hq'⟩
  haveI : DM.obj.IsQuasicoherent := hq
  haveI : DM'.obj.IsQuasicoherent := hq'
  haveI : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) D.obj M.obj) :=
    AlgebraicGeometry.Scheme.Modules.isIso_pullback_δ j D.obj M.obj
  let τ0 : (Scheme.Modules.pullback j).obj DM.obj ≅ DM'.obj :=
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) D.obj M.obj)
  haveI : Epi τ0.hom := @IsIso.epi_of_iso _ _ _ _ τ0.hom τ0.isIso_hom
  have hpull := projectiveBundleMap_ofIso_isPullback j DM.obj DM'.obj τ0
  have hιOI : IsOpenImmersion (Scheme.Modules.projectiveBundleMap j DM.obj DM'.obj τ0.hom) :=
    MorphismProperty.of_isPullback hpull.flip inferInstance
  refine ⟨_, Scheme.Modules.projectiveBundleMap j DM.obj DM'.obj τ0.hom, hιOI, ?_, ?_⟩
  · intro y hy
    obtain ⟨s, hs⟩ := hy
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hpull y s hs.symm
    exact ⟨z, hz⟩
  have hπ' : (schemeProjectiveBundleTwistIso U D'.obj M').hom ≫
        Scheme.Modules.projectiveBundleπ (D'.obj : U.Modules) =
      Scheme.Modules.projectiveBundleπ (D'.obj ⊗ M'.obj) :=
    schemeProjectiveBundleTwistIso_hom_π U D'.obj M'
  let r : (Scheme.Modules.pullback j).obj D.obj ≅ D'.obj := Iso.refl _
  haveI : Epi r.hom := @IsIso.epi_of_iso _ _ _ _ r.hom r.isIso_hom
  let rM : (Scheme.Modules.pullback j).obj M.obj ≅ M'.obj := Iso.refl _
  have wg := (projectiveBundleMap_ofIso_isPullback j D.obj D'.obj r).w
  have hφ : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) D.obj M.obj ≫
      (𝟙 ((Scheme.Modules.pullback j).obj D.obj) ⊗ₘ
        𝟙 ((Scheme.Modules.pullback j).obj M.obj))) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) D.obj M.obj := by
    rw [MonoidalCategory.id_tensorHom_id]
    exact Category.comp_id _
  have hτ0 : τ0.hom = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) D.obj M.obj ≫
      (r.hom ⊗ₘ rM.hom) := hφ.symm
  have htw := twist_square j D.obj M D'.obj M' r rM τ0.hom hτ0
  have wM : Scheme.Modules.projectiveBundleMap j DM.obj DM'.obj τ0.hom ≫
        Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj) =
      Scheme.Modules.projectiveBundleπ (D'.obj ⊗ M'.obj) ≫ j := hpull.w
  -- the trivial case over `U`
  obtain ⟨h', hh'⟩ := twist_quotient_factor_of_trivial D' M' trivM' hq' hπ'
  obtain ⟨ψ, hψ⟩ := schemeO1_baseChange_along j D D' r _ rfl wg
  obtain ⟨θ, hθ⟩ := schemeO1_baseChange_along j DM DM' τ0 _ rfl wM
  haveI : IsIso (Functor.OplaxMonoidal.δ
      (Scheme.Modules.pullback (Scheme.Modules.projectiveBundleMap j DM.obj DM'.obj τ0.hom))
      ((Scheme.Modules.pullback (schemeProjectiveBundleTwistIso T D.obj M).hom).obj
        (schemeTautologicalO1 D).obj)
      ((Scheme.Modules.pullback (Scheme.Modules.projectiveBundleπ (D.obj ⊗ M.obj))).obj M.obj)) :=
    AlgebraicGeometry.Scheme.Modules.isIso_pullback_δ _ _ _
  exact quotientAlong_factor_over j (schemeQuasicoherentDegreeOneQuotient D)
    (schemeQuasicoherentDegreeOneQuotient D') (schemeQuasicoherentDegreeOneQuotient DM)
    (schemeQuasicoherentDegreeOneQuotient DM') r.hom rfl _ wg ψ hψ τ0.hom rfl _ wM θ hθ
    (schemeProjectiveBundleTwistIso T D.obj M).hom hπ
    (schemeProjectiveBundleTwistIso U D'.obj M').hom hπ' htw h' hh'


end HodgeAtoms.Stack
