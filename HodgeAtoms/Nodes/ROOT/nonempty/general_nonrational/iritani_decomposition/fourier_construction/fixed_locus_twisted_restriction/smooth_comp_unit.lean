module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_heq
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
set_option cleanup.letToHave false in
/-- A transported composite of two presentation maps acts on the smooth
coefficient by the composite comparison and the specified two-cell. -/
theorem bigJFixed_smooth_comp_unit
    {g₂ : X''.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₂ : S''.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₂ : StackIso X'' S (g₂.vcomp f) (f''.vcomp h₂)}
    (Q : RelativeDmCotangentPresentationMap A C g₂ h₂ e₂)
    (α : g' ≫ g ≅ g₂) (β : h' ≫ h ≅ h₂)
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α f ≪≫ e₂ =
      ((Bicategory.associator (B := SchPseudofunctor.{0}) g' g f) ≪≫
        Bicategory.whiskerLeftIso g' e ≪≫ (Bicategory.associator g' f' h).symm ≪≫
        Bicategory.whiskerRightIso e' h ≪≫ Bicategory.associator f'' h' h) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f'' β)
    (ht : (P'.comp P).transport α β e₂ hc = Q)
    (ha : representedSmoothCech S' hS' B.base = representedSmoothCech S hS A.base)
    (hx : HEq (smoothAtlasCechMap h hS' hS A.base B.base P.baseMap P.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (hb : representedSmoothCech S'' hS'' C.base = representedSmoothCech S' hS' B.base)
    (hy : HEq (smoothAtlasCechMap h' hS'' hS' B.base C.base P'.baseMap P'.baseComm)
      (𝟙 (representedSmoothCech S' hS' B.base)))
    (hz : HEq (smoothAtlasCechMap h₂ hS'' hS A.base C.base Q.baseMap Q.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS A.base)))))
    (M : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S' hS' B.base)))))
    (N : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S'' hS'' C.base))))) (hm : HEq M L) (hn : HEq N M)
    {T : DerivedCategory (DifferentialStackModules X)}
    {T' : DerivedCategory (DifferentialStackModules X')}
    {T'' : DerivedCategory (DifferentialStackModules X'')}
    (i : T = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hS A))).obj L))
    (j : T' = (unboundedTotalDirectImage (relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') B.source hX')).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX' hS' B))).obj M))
    (k : T'' = (unboundedTotalDirectImage (relativeCotangentAugmentation hX''.isAlgebraicStack (𝟙 X''.toSchPseudofunctor)
      (stackIdentity_isRepresentable X'') C.source hX'')).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX'' hS'' C))).obj N)) :
    bigJFixed_smooth_arrow hX hX'' hS hS'' Q (hb.trans ha) hz L N (hn.trans hm) i k =
      (dmEtaleDerivedTwoMorphism hX hX'' α).inv.app T ≫
      (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app T ≫ (dmStackDerivedPullback g' hX' hX'').map
        (bigJFixed_smooth_arrow hX hX' hS hS' P ha hx L M hm i j) ≫
      bigJFixed_smooth_arrow hX' hX'' hS' hS'' P' hb hy M N hn j k := by
  subst Q
  have he := bigJFixed_base_heq ha hb hx hy (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.1
  have h₁ := bigJFixed_smooth_arrow_comp hX hX' hX'' hS hS' hS'' P' P ha hx hb hy he L M N hm hn i j k
  have h₂' := bigJFixed_smooth_arrow_transport hX hX'' hS hS'' (P'.comp P) α β e₂ hc
    (hb.trans ha) he hz L N (hn.trans hm) i k
  refine h₂'.trans ?_
  rw [h₁]
end HodgeAtoms.Stack
