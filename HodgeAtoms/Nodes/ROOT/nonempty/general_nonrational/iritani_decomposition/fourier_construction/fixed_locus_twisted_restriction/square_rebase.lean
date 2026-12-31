module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_rebase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_lift

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_at_square.api

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

open scoped MonObj
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
set_option cleanup.letToHave false

/-- The same prescribed square works after changing the presenting group. -/
theorem bigJFixed_square_rebase {X V Z : StackInGroupoids.{0}} {S Y : Scheme.{0}} {G G' : Over S}
    {Q : StackOver S} {y : StackInGroupoids.Hom (schemeStack Y) (schemeStack S)}
    (z : Over.mk (𝟙 S) ⟶ G) (z' : Over.mk (𝟙 S) ⟶ G')
    (hY : IsDeligneMumford (schemeStack Y)) (hQ : IsDeligneMumford Q.X) :
    let M : StackOver S := ⟨schemeStack Y,y⟩
    let T := (groupSchemeActionProduct G M).X
    let T' := (groupSchemeActionProduct G' M).X
    let p : St T ⟶ St (schemeStack Y) := pr[G,M]
    let p' : St T' ⟶ St (schemeStack Y) := pr[G',M]
    let j := actFst (G := G) y
    let j' := actFst (G := G') y
    ∀ (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
      (a : St T ⟶ St (schemeStack Y)) (a' : St T' ⟶ St (schemeStack Y))
      (K : D[schemeStack Y])
      (α : (dmStackDerivedPullback a hY hT).obj K ⟶ (dmStackDerivedPullback p hY hT).obj K)
      (α' : (dmStackDerivedPullback a' hY hT').obj K ⟶ (dmStackDerivedPullback p' hY hT').obj K)
      (l : St (schemeStack Y) ⟶ St (schemeStack Y))
      (b : (dmStackDerivedPullback l hY hY).obj K ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y))) hY hY).obj K),
      bigJFixed_target_point hY hT p a j (y.vcomp (schemeStackMap z.left)) K α l b →
      bigJFixed_target_point hY hT' p' a' j' (y.vcomp (schemeStackMap z'.left)) K α' l b →
    ∀ (hX : IsDeligneMumford X) (hV : IsDeligneMumford V) (hZ : IsDeligneMumford Z)
      (f : St X ⟶ St V) (F : St X ⟶ St (schemeStack Y))
      (θ : St Z ⟶ St X) (r : St Z ⟶ St Q.X) (τ : St Q.X ⟶ St V)
      (k : St Z ⟶ St Z) (c : r ≅ k ≫ r)
      (A : D[Q.X]) (e : A ≅ (dmStackDerivedPullback τ hV hQ).obj
        ((R*(f,hV,hX)).obj ((dmStackDerivedPullback F hY hX).obj K))) (x : A ⟶ A)
      (sq : TwoCartesianSquareAt (Y := St Z) f τ θ r),
      bigJFixed_curve_at_square hX hV hZ hQ hY hT p a j (Q.toBase.vcomp (schemeStackMap z.left))
        K α f F θ r τ k c A e x sq →
      bigJFixed_curve_at_square hX hV hZ hQ hY hT' p' a' j' (Q.toBase.vcomp (schemeStackMap z'.left))
        K α' f F θ r τ k c A e x sq := by
  intro M T T' p p' j j' hT hT' a a' K α α' l b hb hb'
  obtain ⟨w,hp,ha,hw,hb⟩ := (bigJFixed_target_point_iff ..).mp hb
  obtain ⟨w',hp',ha',hw',hb'⟩ := (bigJFixed_target_point_iff ..).mp hb'
  intro hX hV hZ f F θ r τ k c A e x sq hx
  obtain ⟨i,u,v,χ,⟨hi⟩,hχ,hm⟩ := (bigJFixed_curve_at_square_iff ..).mp hx
  obtain ⟨⟨d⟩,hi'⟩ := bigJFixed_point_lift (Y := M) (Q := Q) z z' r (θ.vcomp F)
    i w w' hi u hw hp hw'
  obtain ⟨u',v',hχ'⟩ := bigJFixed_target_rebase hY hT hT' hZ p a p' a' w w' l hp ha hp' ha'
    K α α' b hb hb' (θ.vcomp F) ((k.vcomp θ).vcomp F) i d u v χ hχ
  exact (bigJFixed_curve_at_square_iff ..).mpr ⟨_,u',v',χ,hi',hχ',hm⟩

end HodgeAtoms.Stack
