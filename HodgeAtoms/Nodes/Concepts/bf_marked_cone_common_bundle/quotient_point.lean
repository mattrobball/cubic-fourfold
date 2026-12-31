module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel.atlas_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel.class_of_section
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u v


set_option backward.isDefEq.respectTransparency false in
/-- A conormal atlas point represents its own quotient class after the
base identification supplied by the comparison of torsors. -/
theorem markedQuotientPoint {U : Scheme.{schemeLevel}} {I V : QuasicoherentSheaf U}
    {d : I ⟶ V} {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{max schemeLevel sheafLevel}]
    {f : Arrow (Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel})} {tests : D ⥤ Over U}
    {Q : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J f.left f.right f.hom).CoGrothendieck}
    (m : conormalQuotientPointModel d f tests Q)
    {atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor}
    (h : isConormalQuotientAtlasAlong d (conormalTranslationQuotient d) atlas
      (𝟙 (StackOver.toOver (conormalTranslationQuotient d)))) (T : Over U)
    (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X) :
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    let z : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T.left, (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩
    ∃ i : tests.obj (Q.obj z).base ≅ T,
      quotientObjectClass (Q.obj z).base
          (show sliceQuotientObjects J f.left f.right f.hom (Q.obj z).base from (Q.obj z).fiber) =
        (cokernel.π f.hom).hom.app (op (Q.obj z).base)
          (m.conePoints.hom.app (op (Q.obj z).base) (ULift.up (i.hom ≫ x))) := by
  let := conormalTranslationGrpObjAdapter V
  let := conormalTranslationAction d
  intro z
  let g := (conormalQuotientTotal d).obj z
  obtain ⟨j, σ, -, hπ, hε⟩ := h.exists_section T x
  change σ ≫ g.fiber.π = 𝟙 g.base at hπ
  change σ ≫ g.fiber.eps = j.hom ≫ x at hε
  let e : (Over.post tests ⋙ Over.map (m.base.inv.app z)).obj (Over.mk (𝟙 (Q.obj z).base)) ⟶
      Over.mk g.fiber.π := Over.homMk (m.base.inv.app z ≫ σ) (by
        change (m.base.inv.app z ≫ σ) ≫ g.fiber.π = tests.map (𝟙 (Q.obj z).base) ≫ m.base.inv.app z
        exact (Category.assoc _ σ _).trans ((congrArg (m.base.inv.app z ≫ ·) hπ).trans
          ((Category.comp_id (m.base.inv.app z)).trans ((Category.id_comp _).symm.trans
            (congrArg (· ≫ m.base.inv.app z) (tests.map_id _).symm)))))
  refine ⟨(m.base.symm.app z) ≪≫ j, (NormalQuotientPointModel.class_of_section m z e).trans ?_⟩
  exact congrArg (fun a => (cokernel.π f.hom).hom.app (op (Q.obj z).base)
    (m.conePoints.hom.app (op (Q.obj z).base) (ULift.up a)))
    ((Category.assoc _ σ _).trans ((congrArg (m.base.inv.app z ≫ ·) hε).trans
      (Category.assoc _ _ _).symm))

end HodgeAtoms.Stack
