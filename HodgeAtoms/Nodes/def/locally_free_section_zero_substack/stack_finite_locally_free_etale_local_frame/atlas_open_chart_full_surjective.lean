module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The full atlas chart of a representable étale surjective morphism has structural
morphism representable surjective. -/
@[blueprint "atlas_open_chart_full_surjective"]
theorem atlasOpenChart_full_surjective {Y : StackInGroupoids.{u}}
    (U₀ : Scheme.{u}) (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (hSurj₀ : IsRepresentableWith (HoldsViaSome @Surjective) p₀) :
    IsRepresentableWith (HoldsViaSome @Surjective)
      (atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance)).v := by
  rw [atlasOpenChart_v_isRepresentableWith_iff]
  have e1 : ofPresheafHom (yoneda.map (𝟙 U₀)) ≅
      Pseudofunctor.StrongTrans.id (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)) := by
    rw [CategoryTheory.Functor.map_id]
    exact Pseudofunctor.ofPresheafMapId _
  apply isRepresentableWith_of_iso _ hSurj₀
  exact (Pseudofunctor.StrongTrans.leftUnitor _).symm.trans
    (Bicategory.whiskerRightIso e1.symm _)

end HodgeAtoms.Stack
