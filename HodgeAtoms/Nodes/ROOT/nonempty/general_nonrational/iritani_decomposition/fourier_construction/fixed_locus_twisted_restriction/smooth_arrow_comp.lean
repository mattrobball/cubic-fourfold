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
/-- Composing comparisons cancels the chart identification on the
intermediate prestable object. -/
theorem bigJFixed_smooth_arrow_comp
    (ha : representedSmoothCech S' hS' B.base = representedSmoothCech S hS A.base)
    (hx : HEq (smoothAtlasCechMap h hS' hS A.base B.base P.baseMap P.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (hb : representedSmoothCech S'' hS'' C.base = representedSmoothCech S' hS' B.base)
    (hy : HEq (smoothAtlasCechMap h' hS'' hS' B.base C.base P'.baseMap P'.baseComm)
      (𝟙 (representedSmoothCech S' hS' B.base)))
    (hz : HEq (smoothAtlasCechMap (h'.vcomp h) hS'' hS A.base C.base (P'.comp P).baseMap (P'.comp P).baseComm)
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
    bigJFixed_smooth_arrow hX hX'' hS hS'' (P'.comp P) (hb.trans ha) hz L N (hn.trans hm) i k =
      (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app T ≫ (dmStackDerivedPullback g' hX' hX'').map
        (bigJFixed_smooth_arrow hX hX' hS hS' P ha hx L M hm i j) ≫
      bigJFixed_smooth_arrow hX' hX'' hS' hS'' P' hb hy M N hn j k := by
  have aux {C D E : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} E]
      (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) (θ : H ≅ F ⋙ G)
      {X U : C} {Y V : D} {Z W : E} (a : X = U) (b : Y = V) (c : Z = W)
      {x : F.obj U ⟶ V} {y : G.obj V ⟶ W} {z : H.obj U ⟶ W}
      (h : z = θ.hom.app U ≫ G.map x ≫ y) :
      H.map (eqToHom a) ≫ z ≫ eqToHom c.symm =
        θ.hom.app X ≫ G.map (F.map (eqToHom a) ≫ x ≫ eqToHom b.symm) ≫
          G.map (eqToHom b) ≫ y ≫ eqToHom c.symm := by
    subst X Y Z
    simp only [eqToHom_refl,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id,h]
  exact aux (dmStackDerivedPullback g hX hX') (dmStackDerivedPullback g' hX' hX'')
    (dmStackDerivedPullback (g'.vcomp g) hX hX'') (dmDerivedPullbackCompIso g g' hX hX' hX'')
    i j k (bigJFixed_smooth_comp hX hX' hX'' hS hS' hS'' P' P ha hb hx hy hz L M N hm hn)

end HodgeAtoms.Stack
