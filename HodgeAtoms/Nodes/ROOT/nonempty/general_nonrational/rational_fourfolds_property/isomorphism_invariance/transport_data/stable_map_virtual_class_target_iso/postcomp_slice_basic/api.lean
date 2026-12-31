module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- The base-changed target map induced by an isomorphism of targets is an isomorphism. -/
theorem markedMapPostcompTarget_isIso
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (U : Over (Spec (.of ℂ))) :
    IsIso (markedMapPostcompTarget sY sY' e he U) := by
  unfold markedMapPostcompTarget
  haveI : IsIso e.hom := e.isIso_hom
  infer_instance

/-- At a complex point, the fibre degree of the postcomposition functor object equals the
homology pushforward of the fibre degree. -/
theorem markedMapFibreDegree_postcompApp
    {A B : Scheme.{0}} (fA : A ⟶ Spec (.of ℂ)) [IsProper fA]
    (fB : B ⟶ Spec (.of ℂ)) [IsProper fB]
    (φ : A ≅ B) (hφ : φ.hom ≫ fB = fA) (n : ℕ)
    (η : Stack.MarkedMapObject fA (𝟙 (Spec (.of ℂ))) n) :
    markedMapFibreDegree B fB n
        ((markedMapPostcompApp fA fB φ hφ n (Over.mk (𝟙 (Spec (.of ℂ))))).obj η) =
      IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk φ.hom hφ : Over.mk fA ⟶ Over.mk fB))
        (markedMapFibreDegree A fA n η) := by
  let P : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  let θ : pullback fA (𝟙 (Spec (.of ℂ))) ⟶
      pullback fB (𝟙 (Spec (.of ℂ))) :=
    markedMapPostcompTarget fA fB φ hφ P
  let ηexp : Stack.MarkedMapObject fB (𝟙 (Spec (.of ℂ))) n :=
    ⟨⟨(PrestableMap.postcompFunctor (n := n) θ
        (markedMapPostcompTarget_snd fA fB φ hφ P)).obj η.of.obj,
      by
        rw [PrestableMap.postcompFunctor_obj_curve]
        exact η.of.property⟩⟩
  have hEq :
      (markedMapPostcompApp fA fB φ hφ n P).obj η ≅ ηexp :=
    Core.isoMk (ObjectProperty.isoMk _
      (eqToIso (markedMapPostcompApp_obj_of_obj fA fB φ hφ n P η)))
  refine (markedMapFibreDegree_eq_of_iso B fB n hEq).trans ?_
  exact markedMapFibreDegree_postcomp_iso
    (fA := fA) (fB := fB) φ hφ θ
    (markedMapPostcompTarget_snd fA fB φ hφ P)
    (markedMapPostcompTarget_fst fA fB φ hφ P)
    n η

end HodgeAtoms
