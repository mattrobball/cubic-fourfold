module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_cech

public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] cechSiteHasDerivedCategory
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Over a common prestable atlas, the two comparisons to the identity
atlas of the ground scheme yield the same cotangent model. -/
theorem bigJFixed_uncut_chart
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}} {B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S))
    (a a' : SmoothAtlas B.toSchPseudofunctor) (ha : a' = a)
    (b b' : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (hb : b = schemeStackSmoothAtlas S) (hb' : b' = schemeStackSmoothAtlas S)
    (k : a.U ⟶ b.U) (k' : a'.U ⟶ b'.U)
    (e : ofPresheafHom (yoneda.map k) ≫ b.map ≅ a.map ≫ h)
    (e' : ofPresheafHom (yoneda.map k') ≫ b'.map ≅ a'.map ≫ h)
    (p : Y ⟶ X) (g : X ⟶ representedSmoothCech B hB a)
    (f : Y ⟶ representedSmoothCech B hB a')
    (w : p ≫ g = f ≫ eqToHom (congrArg (representedSmoothCech B hB) ha)) :
    Nonempty ((ringedToposTotalLeftPullback _ _ (Ringed p)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed g)).obj
        (DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS b a k e))) ≅
      (ringedToposTotalLeftPullback _ _ (Ringed f)).obj
        (DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS b' a' k' e'))) := by
  subst a'
  have hbb := hb'.trans hb.symm
  clear hb'
  subst b'
  have hk : k = k' := by
    obtain ⟨A,hA,hM,hE⟩ := schemeStackSmoothAtlas_spec S
    have ab := hb.trans hE.symm
    clear hb hE
    subst b
    rcases A with ⟨U,m,_,_⟩
    dsimp only at hA hM
    subst U
    have hm := eq_of_heq hM
    subst m
    dsimp only at k k' e e' ⊢
    let z := e ≪≫ e'.symm
    have l := (z.hom.as.app ⟨Opposite.op a.U⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 a.U)))
    have he : (𝟙 a.U ≫ k : a.U ⟶ S) = 𝟙 a.U ≫ k' := Discrete.eq_of_hom l
    simpa using he
  subst k'
  have he : e = e' := Iso.ext ((subsingleton_strongTrans_hom_schemeStack _ _).elim _ _)
  subst e'
  simp only [eqToHom_refl, Category.comp_id] at w
  exact bigJFixed_uncut_cech p g f w _

end HodgeAtoms.Stack
