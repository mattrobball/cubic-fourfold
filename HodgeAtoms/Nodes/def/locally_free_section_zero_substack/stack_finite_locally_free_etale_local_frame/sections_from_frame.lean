module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame_at_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame_transport

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- From a frame of the pullback over the atlas point on one chart of an étale atlas, one gets
`ρ` compatible global sections of `F` over that chart whose pullbacks to any test object give
a basis of the module there. -/
@[blueprint "def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame"]
theorem sections_from_frame {Y : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Y)
    (ρ : ℕ)
    (U₀ : Scheme.{u}) (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    (I : Type u) (hFI : Finite I) (eEquiv : I ≃ Fin ρ)
    (e : Nonempty ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback ι).obj
      (F.pullback (schemePointObject p₀)) ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I)) :
    ∃ s : Fin ρ → ModuleCat.sectionsSubmodule
        (etaleSectionsFunctor F.carrier (atlasOpenChart U₀ p₀ hEt₀ D ι hι)),
      ∀ (j : (atlasOpenChart U₀ p₀ hEt₀ D ι hι).V.obj.Elements)
        (x : Y.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth (atlasOpenChart U₀ p₀ hEt₀ D ι hι) j),
        ∃ b : Module.Basis (Fin ρ)
            ((TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
              (op x))
            (F.carrier.val.obj (op x)),
          ∀ k, b k = (F.carrier.val.map φ.op).hom ((s k).1 j) := by
  obtain ⟨s, hs⟩ := sections_from_frame_at_point F ρ U₀ p₀ hEt₀ D ι hι I hFI eEquiv e
  refine ⟨s, fun j x φ => ?_⟩
  obtain ⟨b_j, hb_j, hTriv_j⟩ := hs j
  obtain ⟨b, hb⟩ := sections_from_frame_transport F ρ U₀ p₀ hEt₀ D ι hι j hTriv_j x φ b_j
  exact ⟨b, fun k => (hb k).trans (congrArg _ (hb_j k))⟩

end HodgeAtoms.Stack
