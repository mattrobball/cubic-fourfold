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

/-- Identification of the ground atlas and intervening atlas identifies the targets of the two comparisons. -/
theorem bigJFixed_chart_target_eq
    {Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}} {B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S))
    (a a' : SmoothAtlas B.toSchPseudofunctor) (ha : a' = a)
    (b b' : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (hb : b = schemeStackSmoothAtlas S) (hb' : b' = schemeStackSmoothAtlas S)
    (k : a.U ⟶ b.U) (k' : a'.U ⟶ b'.U)
    (e : ofPresheafHom (yoneda.map k) ≫ b.map ≅ a.map ≫ h)
    (e' : ofPresheafHom (yoneda.map k') ≫ b'.map ≅ a'.map ≫ h)
    (d : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB a))
      (SimplicialSpaceEtaleSite.structureSheaf Y))
    (d' : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB a'))
      (SimplicialSpaceEtaleSite.structureSheaf Y)) (hd : HEq d' d) :
    ringedToposCotangentComplex.{1} ((Ringed (smoothAtlasCechMap h hB hS b' a' k' e')).comp d') =
      ringedToposCotangentComplex.{1} ((Ringed (smoothAtlasCechMap h hB hS b a k e)).comp d) := by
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
  rw [eq_of_heq hd]

end HodgeAtoms.Stack
