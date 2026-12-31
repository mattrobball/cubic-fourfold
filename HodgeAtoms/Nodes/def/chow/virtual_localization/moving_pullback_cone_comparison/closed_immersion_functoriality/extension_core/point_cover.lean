module
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

/-- A chart covering the projected point still covers it after pulling back twice
and changing the intermediate scheme by an isomorphism. -/
theorem coneSpecialization_pointCover {W M L : StackInGroupoids.{u}}
    {U Z S Y : Scheme.{u}} {w : StackInGroupoids.Hom W M} {p : StackInGroupoids.Hom L W}
    {t : StackInGroupoids.Hom (schemeStack U) M} {j : StackInGroupoids.Hom (schemeStack Z) W}
    {i : Z ⟶ U} (sq : IsTwoCartesian j (schemeStackMap i) w t)
    {h : S ⟶ Z} [IsIso h] {τ : StackInGroupoids.Hom (schemeStack Y) L}
    {π : Y ⟶ S} (sq' : IsTwoCartesian τ (schemeStackMap π) p ((schemeStackMap h).vcomp j))
    (η : StackPoints L) {x : U}
    (hx : StackPoints.ofScheme t x = stackPointsMap w (stackPointsMap p η)) :
    ∃ y, StackPoints.ofScheme τ y = η := by
  obtain ⟨z,hz⟩ := (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ sq
    (stackPointsMap p η)).mp ⟨_, (stackPointsMap_ofScheme_id t x).trans hx⟩
  obtain ⟨a,rfl⟩ := (isHomeomorph_stackPointsOfScheme_id Z).bijective.surjective z
  have hz1 := (stackPointsMap_ofScheme_id j a).symm.trans hz
  have ha : h (inv h a) = a := by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  have he : StackPoints.ofScheme ((schemeStackMap h).vcomp j) (inv h a) = stackPointsMap p η := by
    rw [schemeStackMap_def]
    exact (StackPoints.ofScheme_precomp j h (inv h a)).trans ((congrArg (StackPoints.ofScheme j) ha).trans hz1)
  obtain ⟨b,hb⟩ := (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ sq' η).mp
    ⟨_, (stackPointsMap_ofScheme_id _ _).trans he⟩
  obtain ⟨y,rfl⟩ := (isHomeomorph_stackPointsOfScheme_id Y).bijective.surjective b
  exact ⟨y, (stackPointsMap_ofScheme_id τ y).symm.trans hb⟩

end HodgeAtoms.Stack
