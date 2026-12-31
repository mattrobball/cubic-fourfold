module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_map_transport
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

open RelativeDmCotangentPresentationMap
local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

variable {X S X' S' X'' S'' : StackInGroupoids.{0}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}
  {C : RelativeDmCotangentPresentation f''}
variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
  {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
  {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
variable (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
    B C g' h' e')
variable (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
    A B g h e)
/-- Changing the source and base cells transports the smooth arrow
by the derived comparison on the given prestable object. -/
theorem bigJFixed_smooth_arrow_transport
    {r : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (α : g ≅ r) (β : h ≅ t)
    (u : StackIso X' S (r.vcomp f) (f'.vcomp t))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α f ≪≫ u =
        e ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f' β)
    (ha : representedSmoothCech S' hS' B.base = representedSmoothCech S hS A.base)
    (hx : HEq (smoothAtlasCechMap h hS' hS A.base B.base P.baseMap P.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (hy : HEq (smoothAtlasCechMap t hS' hS A.base B.base (P.transport α β u hc).baseMap
      (P.transport α β u hc).baseComm) (𝟙 (representedSmoothCech S hS A.base)))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS A.base)))))
    (M : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S' hS' B.base))))) (hm : HEq M L)
    {T : DerivedCategory (DifferentialStackModules X)}
    {T' : DerivedCategory (DifferentialStackModules X')}
    (i : T = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hS A))).obj L))
    (j : T' = (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') B.source hX')).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX' hS' B))).obj M)) :
    bigJFixed_smooth_arrow hX hX' hS hS' (P.transport α β u hc) ha hy L M hm i j =
      (dmEtaleDerivedTwoMorphism hX hX' α).inv.app T ≫
        bigJFixed_smooth_arrow hX hX' hS hS' P ha hx L M hm i j := by
  subst T T'
  simp only [bigJFixed_smooth_arrow,eqToHom_refl,CategoryTheory.Functor.map_id,
    Category.id_comp,Category.comp_id]
  exact bigJFixed_smooth_map_transport hX hX' hS hS' P α β u hc ha hx hy L M hm

end HodgeAtoms.Stack
