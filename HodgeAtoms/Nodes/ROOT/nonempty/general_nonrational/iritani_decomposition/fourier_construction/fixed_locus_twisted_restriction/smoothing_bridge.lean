module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_etale_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- A common étale refinement of a node map and a closed chart identifies
the top homology of the first with the conormal module of the second.
The equality characterizes the identification on the common refinement. -/
theorem bigJFixed_smoothing_bridge {X B U P Z Q : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U) (hZ : IsDeligneMumford Z)
    (hB : IsAlgebraicStack B) (hP : IsAlgebraicStack P) (hQ : IsAlgebraicStack Q)
    {v : St[X] ⟶ St[B]} {i : St[U] ⟶ St[P]} {j : St[Z] ⟶ St[Q]}
    {n : St[Z] ⟶ St[X]} {b : St[Q] ⟶ St[B]} {l : St[Z] ⟶ St[U]} {r : St[Q] ⟶ St[P]}
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (α : n ≫ v ≅ j ≫ b) (β : l ≫ i ≅ j ≫ r)
    (E : RelativeDmCotangentPresentation v) (I : RelativeDmCotangentPresentation i)
    (J : RelativeDmCotangentPresentation j)
    (hK : (E.cotangentObject hX hB).IsLE (-1))
    (M : DifferentialStackModules U)
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z) (-1)
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj (E.cotangentObject hX hB)
    let A := (RelativeDmCotangentDescent hX hZ hB hQ v j n b α E J).val
    let D := (RelativeDmCotangentDescent hU hZ hP hQ i j l r β I J).val
    let F := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism n hX hZ) _ (-1) hK
    let G := derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism l hU hZ) _ (-1)
      (isLE_of_conormalTruncation e)
    let c := homologyToSingleAddEquiv _ (-1) (isLE_of_conormalTruncation e) _ (conormalTruncationMap e)
    ∃ (_ : IsIso A) (_ : IsIso D),
    ∃ k : (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism n hX hZ)).obj L ≅ (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism l hU hZ)).obj M,
      G.inv ≫ H.map D ≫ inv (H.map A) ≫ F.hom ≫ k.hom = (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism l hU hZ)).map c := by
  intro H L A D F G c
  obtain ⟨a⟩ := hB.nonempty_smoothAtlas
  obtain ⟨p⟩ := hP.nonempty_smoothAtlas
  have ha : IsIso A := verticalEtaleDescent hX hZ hB hQ v j n b hn hb α E
    (RelativeDmCotangentPresentation.ofSmoothAtlas hZ hB a) J
  have hd : IsIso D := verticalEtaleDescent hU hZ hP hQ i j l r hl hr β I
    (RelativeDmCotangentPresentation.ofSmoothAtlas hZ hP p) J
  have hc : IsIso c := isIso_conormalTruncationClass e _
  let K := F.symm ≪≫ H.mapIso (asIso A) ≪≫ (H.mapIso (asIso D)).symm ≪≫ G ≪≫
    (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism l hU hZ)).mapIso (asIso c)
  refine ⟨ha,hd,K,?_⟩
  simp [K]
end HodgeAtoms.Stack
