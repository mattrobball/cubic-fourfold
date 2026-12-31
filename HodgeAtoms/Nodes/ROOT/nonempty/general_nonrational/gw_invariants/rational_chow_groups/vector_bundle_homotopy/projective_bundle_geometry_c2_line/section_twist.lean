module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.section_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_scheme_twist
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.base_change_along
import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Let `θ : D ≅ D₀ ⊗ N` with `N` invertible, and let `r` be a section of `P(D₀ ⊗ N)`. The
degree-one quotient of `D` at the image of `r` in `P(D)` is the degree-one quotient of `D₀` at
the image of `r` in `P(D₀)`, twisted by `N`. -/
theorem schemeO1_section_twist {T : Scheme.{u}} (D D₀ : QuasicoherentSheaf T)
    (N : InvertibleSheaf T) [D.obj.IsQuasicoherent] [D₀.obj.IsQuasicoherent]
    [(D₀.obj ⊗ N.obj).IsQuasicoherent] (θ : D.obj ≅ D₀.obj ⊗ N.obj)
    (k : Scheme.Modules.projectiveBundle (D₀.obj ⊗ N.obj) ⟶
      Scheme.Modules.projectiveBundle D.obj)
    [Epi ((Scheme.Modules.pullbackId T).app D.obj ≪≫ θ).hom]
    (hk : k = Scheme.Modules.projectiveBundleMap (𝟙 T) D.obj (D₀.obj ⊗ N.obj)
      ((Scheme.Modules.pullbackId T).app D.obj ≪≫ θ).hom)
    (hkπ : k ≫ Scheme.Modules.projectiveBundleπ D.obj =
      Scheme.Modules.projectiveBundleπ (D₀.obj ⊗ N.obj))
    (hπ : (schemeProjectiveBundleTwistIso T D₀.obj N).hom ≫
        Scheme.Modules.projectiveBundleπ D₀.obj =
      Scheme.Modules.projectiveBundleπ (D₀.obj ⊗ N.obj))
    (r : T ⟶ Scheme.Modules.projectiveBundle (D₀.obj ⊗ N.obj))
    (hr : r ≫ Scheme.Modules.projectiveBundleπ (D₀.obj ⊗ N.obj) = 𝟙 T)
    (s : T ⟶ Scheme.Modules.projectiveBundle D.obj) (hrs : r ≫ k = s)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ D.obj = 𝟙 T)
    (s' : T ⟶ Scheme.Modules.projectiveBundle D₀.obj)
    (hrs' : r ≫ (schemeProjectiveBundleTwistIso T D₀.obj N).hom = s')
    (hs' : s' ≫ Scheme.Modules.projectiveBundleπ D₀.obj = 𝟙 T) :
    ∃ Φ : (Scheme.Modules.pullback s).obj (schemeTautologicalO1 D).obj ≅
        (Scheme.Modules.pullback s').obj (schemeTautologicalO1 D₀).obj ⊗ N.obj,
      quotientAtSection (schemeQuasicoherentDegreeOneQuotient D) s hs ≫ Φ.hom =
        θ.hom ≫ (quotientAtSection (schemeQuasicoherentDegreeOneQuotient D₀) s' hs' ⊗ₘ
          𝟙 N.obj) := by
  subst hrs hrs'
  have hq : (D₀.obj ⊗ N.obj).IsQuasicoherent := inferInstance
  let D₁ : QuasicoherentSheaf T := ⟨D₀.obj ⊗ N.obj, hq⟩
  have w : k ≫ Scheme.Modules.projectiveBundleπ D.obj =
      Scheme.Modules.projectiveBundleπ (D₀.obj ⊗ N.obj) ≫ 𝟙 T :=
    hkπ.trans (Category.comp_id _).symm
  have : D₁.obj.IsQuasicoherent := hq
  obtain ⟨ψ₁, h₁⟩ := schemeO1_baseChange_along (𝟙 T) D D₁
    ((Scheme.Modules.pullbackId T).app D.obj ≪≫ θ) k hk w
  have h₁' := quotientAlong_of_id (schemeQuasicoherentDegreeOneQuotient D)
    (schemeQuasicoherentDegreeOneQuotient D₁) θ.hom
    ((Scheme.Modules.pullbackId T).app D.obj ≪≫ θ).hom rfl k w hkπ ψ₁.hom h₁
  obtain ⟨β, hβ⟩ := quotientAtSection_baseChange (schemeQuasicoherentDegreeOneQuotient D)
    (schemeQuasicoherentDegreeOneQuotient D₁) θ.hom k hkπ ψ₁ h₁' r hr hs
  obtain ⟨ψ₂, h₂⟩ := schemeO1_twist_iso_exists D₀ N hq hπ
  have : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
      ((Scheme.Modules.pullback (schemeProjectiveBundleTwistIso T D₀.obj N).hom).obj
        (schemeTautologicalO1 D₀).obj)
      ((Scheme.Modules.pullback
        (Scheme.Modules.projectiveBundleπ (D₀.obj ⊗ N.obj))).obj N.obj)) :=
    AlgebraicGeometry.Scheme.Modules.isIso_pullback_δ _ _ _
  obtain ⟨Φ, hΦ⟩ := quotientAtSection_twist (schemeQuasicoherentDegreeOneQuotient D₀)
    (schemeQuasicoherentDegreeOneQuotient D₁) (schemeProjectiveBundleTwistIso T D₀.obj N).hom
    hπ ψ₂ h₂ r hr hs'
  refine ⟨β ≪≫ Φ, ?_⟩
  exact (Category.assoc _ β.hom Φ.hom).symm.trans ((congrArg (fun m => m ≫ Φ.hom) hβ).trans
    ((Category.assoc θ.hom _ Φ.hom).trans (congrArg (fun m => θ.hom ≫ m) hΦ)))

end HodgeAtoms.Stack
