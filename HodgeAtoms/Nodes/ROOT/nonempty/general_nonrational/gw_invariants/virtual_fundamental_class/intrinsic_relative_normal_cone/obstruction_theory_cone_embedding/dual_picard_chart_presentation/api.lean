module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeChartIso.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeChartIso

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

variable {U : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The chart comparison of the cone projection: the relative Spec cover map is the
graded sections equivalence followed by the inverse chart isomorphism and the pullback
projection. -/
theorem relativeSpecCover_f_eq_chart (B : HodgeAtoms.Cones.GradedConeAlgebra U)
    (W : U.affineOpens) :
    let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B
    let A : CommMon U.Modules := Q.obj
    letI : A.X.IsQuasicoherent := Q.property
    A.relativeSpecCover.f W =
      eqToHom (A.relativeSpecCover_X W) ≫
        Spec.map (CommRingCat.ofHom
          (GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B W.1 W.2).toRingHom) ≫
        (gradedConeChartIso B W).inv ≫ Limits.pullback.fst (gradedConeProj B) W.1.ι := by
  intro Q A
  haveI : A.X.IsQuasicoherent := Q.property
  let e :=
    (GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B W.1 W.2).toRingEquiv.toCommRingCatIso
  have hchart : (gradedConeChartIso B W).inv ≫
      Limits.pullback.fst (gradedConeProj B) W.1.ι =
      Spec.map e.inv ≫ A.relativeSpecCover.f W := by
    have hpb := A.isPullback_relativeSpecCover W
    have hinv : (gradedConeChartIso B W).inv =
        Spec.map e.inv ≫ hpb.isoPullback.hom ≫
          (pullbackSymmetry W.1.ι (gradedConeProj B)).hom := by
      simp [gradedConeChartIso, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, e, RingEquiv.toCommRingCatIso_hom]
    calc
      (gradedConeChartIso B W).inv ≫ Limits.pullback.fst (gradedConeProj B) W.1.ι =
          Spec.map e.inv ≫ hpb.isoPullback.hom ≫
            (pullbackSymmetry W.1.ι (gradedConeProj B)).hom ≫
              Limits.pullback.fst (gradedConeProj B) W.1.ι := by
        simpa only [Category.assoc] using
          congrArg (· ≫ Limits.pullback.fst (gradedConeProj B) W.1.ι) hinv
      _ = Spec.map e.inv ≫ A.relativeSpecCover.f W := by
        rw [pullbackSymmetry_hom_comp_fst]
        exact congrArg (Spec.map e.inv ≫ ·) hpb.isoPullback_hom_snd
  have he : CommRingCat.ofHom
      (GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B W.1 W.2).toRingHom = e.hom := rfl
  simp only [Category.assoc]
  rw [he, hchart, ← Spec.map_comp_assoc, e.inv_hom_id, Spec.map_id, Category.id_comp]
  exact (eq_of_heq (eqToHom_comp_heq (A.relativeSpecCover.f W)
    (A.relativeSpecCover_X W))).symm

end HodgeAtoms.Stack
