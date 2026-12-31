module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_of_points_model.geometric_points_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Taking torsor sections compares the conormal translation quotient and the abelian quotient
stack for prescribed additive identifications of the two point sheaves. -/
@[blueprint "HodgeAtoms.Stack.conormalTranslationQuotient_of_points_comparison"]
theorem conormalTranslationQuotient_of_points_comparison {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (dQC : E ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      let tests := normalSheafChartTests F q sameScheme
      let spec := relativeSpecSymmetricAlgebraAddGrp U
      let Q := conormalTranslationQuotient dQC
      ∀ (ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1}))
        (pH : tests.op ⋙ yoneda.obj (spec.obj (op H)).X ⋙ uliftFunctor.{1,0} ≅
          ad.left.obj ⋙ forget AddCommGrpCat)
        (pE : tests.op ⋙ yoneda.obj (spec.obj (op E)).X ⋙ uliftFunctor.{1,0} ≅
          ad.right.obj ⋙ forget AddCommGrpCat),
        (∀ V (x y : tests.obj V ⟶ (spec.obj (op H)).X),
          letI := conormalTranslationGrpObjAdapter H
          pH.hom.app (op V) (ULift.up (x * y)) =
            pH.hom.app (op V) (ULift.up x) + pH.hom.app (op V) (ULift.up y)) →
        (∀ V (x y : tests.obj V ⟶ (spec.obj (op E)).X),
          letI := conormalTranslationGrpObjAdapter E
          pE.hom.app (op V) (ULift.up (x * y)) =
            pE.hom.app (op V) (ULift.up x) + pE.hom.app (op V) (ULift.up y)) →
        (∀ V (v : tests.obj V ⟶ (spec.obj (op H)).X),
          ad.hom.hom.app (op V) (pH.hom.app (op V) (ULift.up v)) =
            pE.hom.app (op V) (ULift.up (v ≫ (spec.map dQC.op).hom.hom))) →
        ∃ (e : Q.X.toSchPseudofunctor.CoGrothendieck ≌
            (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck)
          (m : conormalQuotientPointModel dQC ad tests e.functor),
          letI := conormalTranslationGrpObjAdapter H
          letI := conormalTranslationAction dQC
          m.groupPoints = pH ∧ m.conePoints = pE := by
  intro J tests spec Q ad pH pE haddH haddE hdiff
  have hsite : tests.IsEquivalence ∧
      tests.inducedTopology (Scheme.fppfTopology.over U) = J.over q := by
    have aux : ∀ (U' : Scheme.{0}) (hq : (AsSmall.down.obj q).base.left = U'),
        (normalSheafChartTests F q hq).IsEquivalence ∧
        (normalSheafChartTests F q hq).inducedTopology (Scheme.fppfTopology.over U') =
          J.over q := by
      rintro U' rfl
      obtain ⟨he, ht⟩ := skelP_facts F site q
      let i : skelP F q ≅ normalSheafChartTests F q rfl :=
        NatIso.ofComponents (fun V => Over.isoMk (Iso.refl _) (by
          change 𝟙 _ ≫ (((skelP F q).obj V).hom ≫ 𝟙 _) = ((skelP F q).obj V).hom
          rw [Category.id_comp, Category.comp_id])) (by
            intro V W f
            apply Over.OverMorphism.ext
            change ((skelP F q).map f).left ≫ 𝟙 _ = 𝟙 _ ≫ ((skelP F q).map f).left
            rw [Category.id_comp, Category.comp_id])
      exact ⟨Functor.isEquivalence_of_iso i, (Functor.inducedTopology_eq_of_iso i.symm).trans ht⟩
    exact aux U sameScheme
  have : tests.IsEquivalence := hsite.1
  let G := (spec.obj (op H)).X
  let C := (spec.obj (op E)).X
  let δ : G ⟶ C := (spec.map dQC.op).hom.hom
  let : GrpObj G := conormalTranslationGrpObjAdapter H
  let : ModObj G C := conormalTranslationAction dQC
  have : Smooth G.hom := (conormalGroup_smooth H hH).1
  have : IsAffineHom G.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  have hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pE.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (ad.right.obj.obj (op V)) (ad.right.obj.obj (op V))
          (ad.right.obj.obj (op V)) _
          (ad.hom.hom.app (op V) (pH.hom.app (op V) (ULift.up v)))
          (pE.hom.app (op V) (ULift.up c)) := by
    intro V v c
    have hsmul : v • c =
        @HMul.hMul (tests.obj V ⟶ C) (tests.obj V ⟶ C) (tests.obj V ⟶ C)
          (letI := conormalTranslationGrpObjAdapter E; inferInstance)
          (v ≫ δ) c := by
      show CartesianMonoidalCategory.lift v c ≫ γ[G, C] =
        CartesianMonoidalCategory.lift (v ≫ δ) c ≫ AddMonObj.add (X := C)
      rw [show γ[G, C] =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst G C ≫ δ)
          (CartesianMonoidalCategory.snd G C) ≫
          AddMonObj.add (X := C) from rfl]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
      · simp
    exact (congrArg (fun x => pE.hom.app (op V) (ULift.up x)) hsmul).trans
      ((haddE V (v ≫ δ) c).trans (by rw [← hdiff V v]))
  obtain ⟨e₀, m₀, hg, hc⟩ :=
    geometricQuotient_points_comparison tests hsite.2 δ ad.hom pH pE haddH hC_act hdiff
  have : (conormalQuotientTotal dQC).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence _
  let e : Q.X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck :=
    (conormalQuotientTotal dQC).asEquivalence.trans e₀
  let m : conormalQuotientPointModel dQC ad tests e.functor :=
    { base := Functor.isoWhiskerLeft (conormalQuotientTotal dQC) m₀.base
      groupPoints := m₀.groupPoints
      conePoints := m₀.conePoints
      differential := m₀.differential
      sections := fun z => m₀.sections ((conormalQuotientTotal dQC).obj z)
      overCone := fun z => m₀.overCone ((conormalQuotientTotal dQC).obj z)
      equivariant := fun z => m₀.equivariant ((conormalQuotientTotal dQC).obj z)
      naturality := fun f => m₀.naturality ((conormalQuotientTotal dQC).map f) }
  exact ⟨e, m, hg, hc⟩

end HodgeAtoms.Stack
