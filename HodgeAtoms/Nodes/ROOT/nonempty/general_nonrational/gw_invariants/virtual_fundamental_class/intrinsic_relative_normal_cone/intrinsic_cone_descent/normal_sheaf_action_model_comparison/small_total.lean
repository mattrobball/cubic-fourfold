module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.on_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.reindexTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (ι)

/-- A Grothendieck construction over an essentially small category with essentially
small fibres is essentially small. -/
theorem essentiallySmall_coGrothendieck {C : Type 2} [Category.{1} C]
    [EssentiallySmall.{0} C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2})
    (h : ∀ U : C, EssentiallySmall.{0} (P.obj ⟨op U⟩)) :
    EssentiallySmall.{0} P.CoGrothendieck := by
  let e := (equivSmallModel.{0} C).symm
  obtain ⟨r, -⟩ := coGrothendieckPrecompEquivalenceOfEquivalence e P
  let D := SmallModel.{0} C
  let R := e.functor.op.toPseudofunctor.comp P
  have hR : ∀ d : D, EssentiallySmall.{0} (R.obj ⟨op d⟩) := fun d => h (e.functor.obj d)
  refine (essentiallySmall_congr r).mp ((essentiallySmall_iff R.CoGrothendieck).mpr ⟨?_, ?_⟩)
  · have : ∀ d : D, Small.{0} (Skeleton (R.obj ⟨op d⟩)) :=
      fun d => ((essentiallySmall_iff _).mp (hR d)).1
    let code := Σ d : D, Skeleton (R.obj ⟨op d⟩)
    let decode (a : code) := (ι R a.1).obj ((fromSkeleton _).obj a.2)
    refine small_of_surjective (f := fun a => toSkeleton (decode a)) fun q => ?_
    rw [← toSkeleton_fromSkeleton_obj q]
    generalize (fromSkeleton _).obj q = z
    exact ⟨⟨z.base, toSkeleton z.fiber⟩, toSkeleton_eq_toSkeleton_iff.mpr
      ⟨(ι R z.base).mapIso (fromSkeletonToSkeletonIso z.fiber)⟩⟩
  · constructor
    intro x y
    have : LocallySmall.{0} (R.obj ⟨op x.base⟩) := ((essentiallySmall_iff _).mp (hR x.base)).2
    have : ∀ u : x.base ⟶ y.base,
        Small.{0} (x.fiber ⟶ (R.map u.op.toLoc).toFunctor.obj y.fiber) :=
      fun _ => LocallySmall.hom_small _ _
    let assemble : (Σ u : x.base ⟶ y.base,
        x.fiber ⟶ (R.map u.op.toLoc).toFunctor.obj y.fiber) → (x ⟶ y) :=
      fun z => ⟨z.1, z.2⟩
    exact small_of_surjective (f := assemble) (fun φ => ⟨⟨φ.base, φ.fiber⟩, rfl⟩)

/-- Chartwise essential smallness gives small fibres of the total stack over the slice. -/
theorem normalSmallTotalFibre {S : Scheme.{0}} {I : Type*}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (Y : StackOver S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X Y.X)
    (charts : I → RelativeConeEmbeddingChart p)
    (joint : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T)
        (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (Q : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hQ : Q.IsPrestack ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology))
    (hlocal : ∀ (c : RelativeConeEmbeddingChart p)
      (Z : Over ((schemeChartToBigFlat F ⋙ AsSmall.up.{0, 1, 1}).obj
        (normalSheafChartEtaleObject c))), EssentiallySmall.{0} (Q.obj ⟨op Z.left⟩))
    (U : Over S) :
    let Fbig := (F.comp catULift.{1}).comp catObjectULift.{2}
    let e := cotangentBigFlatSiteEquivalence F
    let P := e.functor.op.toPseudofunctor.comp Q
    EssentiallySmall.{0} ((totalStack (X := Fbig) P).obj ⟨op U⟩) := by
  intro Fbig e P
  have : EssentiallySmall.{0} (Fbig.obj ⟨op U⟩) := normalSmallLiftedFibre F hF hStk hDM U
  exact essentiallySmall_coGrothendieck ((ι Fbig U).op.toPseudofunctor.comp P)
    (fun d => normalSmallOnTests F hF hStk site Y p charts joint Q hQ hlocal
      (e.functor.obj ((ι Fbig U).obj d)))

end HodgeAtoms.Stack
