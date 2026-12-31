module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.same_base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_atlas
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Refine the chart presentation with a smooth surjective lift of the
target atlas, retaining the comparison cell of that lift. -/
theorem coneSpecialization_chartFirst
    {X S Y T : StackInGroupoids.{0}}
    (hS : IsAlgebraicStack S) (hY : IsDeligneMumford Y) (hT : IsAlgebraicStack T)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {y : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    (P : RelativeDmCotangentPresentation p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hk : IsRepresentableWith (fun _ _ _ => True) k)
    (eg : g ≫ p ≅ y ≫ k) :
    ∃ (A : RelativeDmCotangentPresentation y)
      (G : RelativeDmCotangentPresentationMap P A g k eg),
      IsSmoothAtlasLift k P.base A.base G.baseMap G.baseComm := by
  obtain ⟨a,l,e,hl⟩ := verticalSmoothAtlasLift hT hS k hk P.base
  obtain ⟨C, rfl⟩ : ∃ C : RelativeDmCotangentPresentation y, C.base = a :=
    ⟨_, RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := y) hY hT a⟩
  obtain ⟨A,G,ha,hm,he⟩ := relativeDmCotangentCommonRefinement_fixedBase P C g k eg l e
  refine ⟨A,G,?_⟩
  suffices ∀ (b : SmoothAtlas T.toSchPseudofunctor) (h : A.base = b)
      (m : b.U ⟶ P.base.U)
      (c : ofPresheafHom (yoneda.map m) ≫ P.base.map ≅ b.map ≫ k),
      G.baseMap = eqToHom (congrArg SmoothAtlas.U h) ≫ m → HEq G.baseComm c →
      IsSmoothAtlasLift k P.base b m c → IsSmoothAtlasLift k P.base A.base G.baseMap G.baseComm from
    this C.base ha l e hm he hl
  rintro _ rfl m c hm' he'
  rw [eqToHom_refl, Category.id_comp] at hm'
  subst m
  cases eq_of_heq he'
  exact id

end HodgeAtoms.Stack
