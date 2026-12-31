module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The unfolded defining fields of an atlas open chart: its underlying algebraic space is the
scheme itself and its structure morphism is the composite of the open immersion with the atlas. -/
theorem atlasOpenChart_eq_mk {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι) :
    atlasOpenChart U₀ p₀ hEt₀ D ι hι =
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj D,
        v := (ofPresheafHom (yoneda.map ι)).vcomp
          (show (ofAlgSpace
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
              Y.toSchPseudofunctor from p₀),
        isEtale := by
          have hpre : MorphismProperty.presheaf @Etale (yoneda.map ι) :=
            MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
          exact compositionRepresentableEtale (ofPresheafHom (yoneda.map ι))
            (show (ofAlgSpace
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
                Y.toSchPseudofunctor from p₀)
            (isRepresentableEtale_of_presheaf
              (W := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U₀)
              (yoneda.map ι) hpre) hEt₀ } := by
  rw [atlasOpenChart]

end HodgeAtoms.Stack
