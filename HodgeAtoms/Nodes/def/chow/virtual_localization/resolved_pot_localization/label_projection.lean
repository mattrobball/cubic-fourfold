module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_vertical
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.label_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app

/-! # The projection of a trivial quotient forgets the labels -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If two composites of functors are isomorphic, the first right-hand functor is faithful,
and the second composite sends an endomorphism to the identity, then the first left-hand
functor sends it to the identity. -/
theorem map_eq_id_of_natIso_comp {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] {F₁ : A ⥤ B} {F₂ : B ⥤ C} {G₁ : A ⥤ D} {G₂ : D ⥤ C} [F₂.Faithful]
    (eta : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) {z : A} {mm : z ⟶ z} (h : G₂.map (G₁.map mm) = 𝟙 _) :
    F₁.map mm = 𝟙 _ := by
  apply F₂.map_injective
  rw [CategoryTheory.Functor.map_id, ← cancel_mono (eta.hom.app z)]
  refine (eta.hom.naturality mm).trans ?_
  exact (congrArg (eta.hom.app z ≫ ·) h).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The projection from the quotient of a trivial action sends an automorphism that is conjugate
to the tautological automorphism of a label of a canonical cocone to the identity. -/
theorem trivialActionQuotientProjection_map_eq_id_of_label {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    (desc : (stackActionQuotientSlicePresentation G F
      ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶
        F.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let Z : FppfSliceStack S :=
      ⟨P.1, stackActionQuotient_isStack G F A P.1 P.2.val P.2.property⟩
    ∀ (q : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action),
      IsTorsorQuotientCoconeEvaluationId G F Z A q (𝟙 P.1) →
      ∀ (z : (stackActionQuotient G F A).X.toSchPseudofunctor.CoGrothendieck) (mm : z ⟶ z)
        (U : Over S) (g : (yonedaGrp.obj G).obj (op U)) (x : F.val.obj ⟨op U⟩),
        let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
        let y := (q.app ⟨b⟩).toFunctor.obj x
        let L : P.1.CoGrothendieck := ⟨U, y⟩
        let l : L ⟶ L := ⟨𝟙 U, (trivialActionLabelIso (yonedaGrp.obj G) F.val P.1 q U g x).hom ≫
          (P.1.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
        ∀ c : (sliceExtensionTotalComparison P.1).obj z ≅ L,
          c.inv ≫ (sliceExtensionTotalComparison P.1).map mm ≫ c.hom = l →
          (Pseudofunctor.CoGrothendieck.map
            (trivialActionQuotientProjection G F desc hd).left).map mm = 𝟙 _ := by
  intro A P Z q hq z mm U g x b y L l c hc
  obtain ⟨d, hd', hp⟩ := bigJFixed_label_projection G F hd
  obtain ⟨t⟩ := quotientEvaluation_coconeIso G q hq F (𝟙 _) d hd'
  let D := Pseudofunctor.CoGrothendieck.map d
  have h₁ : (d.app ⟨op U⟩).toFunctor.map
      (trivialActionLabelIso (yonedaGrp.obj G) F.val P.1 q U g x).hom = 𝟙 _ :=
    trivialActionLabelIso_map_eq_id_of_iso (yonedaGrp.obj G) q d t U g x
  have h₂ : D.map l = 𝟙 _ := by
    refine (coGrothendieckMap_map_ι d U
      (trivialActionLabelIso (yonedaGrp.obj G) F.val P.1 q U g x).hom).trans ?_
    exact (congrArg (Pseudofunctor.CoGrothendieck.ι F.val U).map h₁).trans
      ((Pseudofunctor.CoGrothendieck.ι F.val U).map_id _)
  have h₃ : D.map ((sliceExtensionTotalComparison P.1).map mm) = 𝟙 _ := by
    have h : (sliceExtensionTotalComparison P.1).map mm = c.hom ≫ l ≫ c.inv := by
      rw [← hc]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h, D.map_comp, D.map_comp, h₂, Category.id_comp, ← D.map_comp, c.hom_inv_id, D.map_id]
  rw [hp]
  have hP := Z.property
  have eta : Pseudofunctor.CoGrothendieck.map (sliceExtensionMap d) ⋙
        sliceExtensionTotalComparison F.val ≅ sliceExtensionTotalComparison P.1 ⋙ D := by
    have h := StackOver.ofSliceMapComparison hP.1 F.property.1 hP.2 F.property.2 d
    rwa [StackOver.ofSliceMap_left] at h
  have := sliceExtensionTotalComparison_isEquivalence F.val
  exact map_eq_id_of_natIso_comp eta h₃

end HodgeAtoms.Stack
