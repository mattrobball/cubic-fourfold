module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# Surjectivity of the second projection of a scheme pullback of étale atlases

Scheme-level transfer step for
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover_square_a_properties`:
surjectivity of the second projection of the scheme pullback of two étale atlas schemes
from a factored surjective presentation of the presheaf pullback.
-/

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `Rspace` and `Cspace` be presheaves on schemes with maps `toSourceR` and
`toSourceC` to the functor of points of a scheme `U'`, with étale presentations `πR`
and `πC`. Let `aP` be an étale atlas of the presheaf pullback
`Rspace ×_{h_U'} Cspace` from the scheme pullback of the two atlas schemes over `U'`,
compatible with both projections. If the presheaf pullback has a further étale
presentation `πWf` factoring over `πC` through a surjective morphism of schemes `ef`
(so `ef` followed by `πC.a` equals `πWf.a` followed by the second projection), then
the second projection of the scheme pullback of the atlas schemes is surjective. -/
@[blueprint "descent_cover_square_a_snd_surjective"]
theorem descentCoverSquare_a_snd_surjective
    {U' : Scheme.{u}} {Rspace Cspace : SchemePresheaf.{u}}
    (toSourceR : Rspace ⟶ yoneda.obj U') (toSourceC : Cspace ⟶ yoneda.obj U')
    (πR : EtalePresentation Rspace) (πC : EtalePresentation Cspace)
    (aP : yoneda.obj (pullback (yonedaEquiv (πR.a ≫ toSourceR))
        (yonedaEquiv (πC.a ≫ toSourceC))) ⟶ pullback toSourceR toSourceC)
    (haP : Spaces.EtaleAtlas aP)
    (haP_fst : aP ≫ pullback.fst toSourceR toSourceC =
      yoneda.map (pullback.fst (yonedaEquiv (πR.a ≫ toSourceR))
        (yonedaEquiv (πC.a ≫ toSourceC))) ≫ πR.a)
    (haP_snd : aP ≫ pullback.snd toSourceR toSourceC =
      yoneda.map (pullback.snd (yonedaEquiv (πR.a ≫ toSourceR))
        (yonedaEquiv (πC.a ≫ toSourceC))) ≫ πC.a)
    (πWf : EtalePresentation (pullback toSourceR toSourceC))
    (ef : πWf.U ⟶ πC.U) (hef : Surjective ef)
    (heq : yoneda.map ef ≫ πC.a = πWf.a ≫ pullback.snd toSourceR toSourceC) :
    Surjective (pullback.snd (yonedaEquiv (πR.a ≫ toSourceR))
      (yonedaEquiv (πC.a ≫ toSourceC))) := by
  have hcMap : yoneda.map (yonedaEquiv (πC.a ≫ toSourceC)) = πC.a ≫ toSourceC := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  obtain ⟨Qsch, qf, fstQ, hpbQ⟩ := haP.etale.rep πWf.a
  have hqfSurj : Surjective qf := haP.surjective.property _ fstQ qf hpbQ
  rw [← yoneda.map_preimage fstQ] at hpbQ
  let qP : Qsch ⟶ pullback (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC)) := yoneda.preimage fstQ
  have hcompat : yoneda.map (qf ≫ ef) ≫ πC.a =
      yoneda.map (qP ≫ pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC))) ≫ πC.a := by
    calc yoneda.map (qf ≫ ef) ≫ πC.a
        = yoneda.map qf ≫ πWf.a ≫ pullback.snd toSourceR toSourceC := by
          rw [yoneda.map_comp, Category.assoc, heq]
      _ = yoneda.map qP ≫ aP ≫ pullback.snd toSourceR toSourceC := by
          change yoneda.map qf ≫ πWf.a ≫ pullback.snd toSourceR toSourceC =
            yoneda.map (yoneda.preimage fstQ) ≫ aP ≫ pullback.snd toSourceR toSourceC
          rw [← Category.assoc, ← hpbQ.w, Category.assoc]
      _ = yoneda.map (qP ≫ pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC))) ≫ πC.a := by
          rw [yoneda.map_comp, haP_snd,
            ← Category.assoc (yoneda.map qP) (yoneda.map (pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC)))) πC.a]
  have hcompatC : (qf ≫ ef) ≫ (yonedaEquiv (πC.a ≫ toSourceC)) = (qP ≫ pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC))) ≫ (yonedaEquiv (πC.a ≫ toSourceC)) := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, hcMap]
    rw [← Category.assoc, ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp, hcompat]
  let Ψ : Qsch ⟶ pullback (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC)) := pullback.lift (qP ≫ pullback.fst (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC))) (qf ≫ ef) (by
    calc (qP ≫ pullback.fst (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC))) ≫ (yonedaEquiv (πR.a ≫ toSourceR))
        = qP ≫ (pullback.fst (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC)) ≫ (yonedaEquiv (πR.a ≫ toSourceR))) := Category.assoc _ _ _
      _ = qP ≫ (pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC)) ≫ (yonedaEquiv (πC.a ≫ toSourceC))) := by rw [pullback.condition]
      _ = (qP ≫ pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC))) ≫ (yonedaEquiv (πC.a ≫ toSourceC)) := (Category.assoc _ _ _).symm
      _ = (qf ≫ ef) ≫ (yonedaEquiv (πC.a ≫ toSourceC)) := hcompatC.symm)
  have hΨsnd : Ψ ≫ pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC)) = qf ≫ ef := pullback.lift_snd _ _ _
  haveI : Surjective qf := hqfSurj
  haveI : Surjective ef := hef
  haveI : Surjective (Ψ ≫ pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC))) := by
    rw [hΨsnd]
    infer_instance
  exact Surjective.of_comp Ψ (pullback.snd (yonedaEquiv (πR.a ≫ toSourceR)) (yonedaEquiv (πC.a ≫ toSourceC)))

end HodgeAtoms.Stack
