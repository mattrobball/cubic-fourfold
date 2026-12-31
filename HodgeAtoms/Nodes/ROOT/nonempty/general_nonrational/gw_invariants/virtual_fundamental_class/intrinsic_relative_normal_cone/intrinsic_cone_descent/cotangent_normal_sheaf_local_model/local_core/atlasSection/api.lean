module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)

set_option backward.isDefEq.respectTransparency false

theorem atlasScalarSectionLaw_of_mark
    (A : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (A.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
    (φ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (E : EquivariantMorphism A D) (e : E.φ = φ) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    ∀ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (⟨x.base,(φ.app ⟨op x.base⟩).toFunctor.obj x.fiber⟩)).fiber.E.left,
    (∀ x, σ x ≫ (Q.obj (⟨x.base,(φ.app ⟨op x.base⟩).toFunctor.obj x.fiber⟩)).fiber.eps.left = x.fiber.down.as) →
    (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x y : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩)
        (hy : (A.m T s).obj x = y),
        let z : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck :=
          ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩
        ∀ (es : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) =
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x))
          (et : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) =
            (φ.app ⟨op T⟩).toFunctor.obj y),
        let cell := (E.actMod T s).inv.app x
        let incl := Pseudofunctor.CoGrothendieck.ι
          (conormalTranslationQuotient d).X.toSchPseudofunctor T
        let moveSrc : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) ⟶
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x) := eqToHom es
        let moveTgt : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
            (φ.app ⟨op T⟩).toFunctor.obj y := eqToHom et
        σ ⟨T,x⟩ ≫ (v.unit z s).left ≫
          (normalQuotientCarrierMap ((conormalQuotientTotal d).map (incl.map (moveSrc ≫ cell ≫ moveTgt)))).left =
          σ ⟨T,y⟩) →
    ∃ r : ∀ (T : Over U) (c : T ⟶ C),
      T ⟶ (Q.obj (⟨T.left,(φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩⟩)).fiber.E,
      atlasScalarSectionLaw ground d D v φ r A E e := by
  subst φ
  refine fun σ hε hi => ?_
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  let _ : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
  let Q := conormalQuotientTotal d
  have hw (T : Over U) (c : T ⟶ C) :
      σ ⟨T.left,⟨⟨c.left⟩⟩⟩ ≫ (Q.obj (⟨T.left,(E.φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩⟩)).fiber.E.hom = T.hom := by
    rw [← Over.w (Q.obj ⟨T.left,(E.φ.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩⟩).fiber.eps, ← Category.assoc, hε ⟨T.left,⟨⟨c.left⟩⟩⟩]
    exact Over.w c
  refine ⟨fun T c => Over.homMk (σ ⟨T.left,⟨⟨c.left⟩⟩⟩) (hw T c), ?_⟩
  refine fun T s c => ?_
  let x : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨c.left⟩⟩
  let y := (A.m T.left s).obj x
  have hy : y.down.as = (conormalScalePoint M T s c).left :=
    congrArg (fun z : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T.left⟩ =>
      z.down.as) (hc T s c)
  let scaled : T ⟶ C := Over.homMk y.down.as (by rw [hy]; exact Over.w _)
  have hs : scaled = conormalScalePoint M T s c := Over.OverMorphism.ext hy
  refine ⟨scaled, rfl, ?_, ?_⟩
  · rw [hs]
    exact conormalScalePoint_pullbackHomEquiv M T s c
  · have H := hi T.left s x ⟨⟨scaled.left⟩⟩ rfl rfl rfl
    dsimp only [Over.homMk_left, scaled, x, y] at H ⊢
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact H

end HodgeAtoms.Stack.CotangentLocal
