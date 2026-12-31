module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}}
local notation "X" => (schemeStack S)

/-- The action seen at a fixed map is the pullback of the translated action.
Both faces may use any witnesses of the commuting triangles. -/
theorem bigJFixed_action_paste {F Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hZ : IsDeligneMumford Z)
    (p a : StackInGroupoids.Hom Z X) (w : StackInGroupoids.Hom X Z)
    (u : StackInGroupoids.Hom X X) (g : StackInGroupoids.Hom F X) (k : StackInGroupoids.Hom F Z)
    (ep : Cell(X,X;w.vcomp p,𝟙 (schemeStack S).toSchPseudofunctor)) (ea : Cell(X,X;w.vcomp a,u))
    (ha : g = g.vcomp u) (α : Cell(F,Z;k,g.vcomp w))
    (β : Cell(F,X;k.vcomp p,g)) (γ : Cell(F,X;k.vcomp a,g)) (A : D[X])
    (θ : (dmStackDerivedPullback p hX hZ).obj A ≅ (dmStackDerivedPullback a hX hZ).obj A)
    (d : (dmStackDerivedPullback u hX hX).obj A ⟶ A)
    (hd : (dmEtaleDerivedTriangleComparison a w u ea hZ hX hX).hom.app A ≫ d =
      (dmStackDerivedPullback w hZ hX).map θ.inv ≫
      (dmEtaleDerivedTriangleComparison p w (𝟙 (schemeStack S).toSchPseudofunctor) ep hZ hX hX).hom.app A ≫
      (dmDerivedPullbackIdentityIso X hX).hom.app A) :
    let c := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := F.toSchPseudofunctor)
      (G := (schemeStack S).toSchPseudofunctor)) _ _ ha
    (dmEtaleDerivedTriangleComparison a k g γ hZ hX hF).inv.app A ≫
      (dmStackDerivedPullback k hZ hF).map θ.inv ≫
      (dmEtaleDerivedTriangleComparison p k g β hZ hX hF).hom.app A =
    (dmEtaleDerivedTwoMorphism hX hF c ≪≫ dmDerivedPullbackCompIso u g hX hX hF).hom.app A ≫
      (dmStackDerivedPullback g hX hF).map d := by
  intro c
  let G := dmStackDerivedPullback g hX hF
  let C := dmEtaleDerivedTwoMorphism hZ hF α ≪≫ dmDerivedPullbackCompIso w g hZ hX hF
  have face (f : StackInGroupoids.Hom Z X) (v : StackInGroupoids.Hom X X)
      (e : Cell(X,X;w.vcomp f,v)) (b : Cell(F,X;k.vcomp f,g)) (t : Cell(F,X;g.vcomp v,g)) :
      (dmEtaleDerivedTriangleComparison f k g b hZ hX hF).hom.app A =
        C.hom.app ((dmStackDerivedPullback f hX hZ).obj A) ≫
        G.map ((dmEtaleDerivedTriangleComparison f w v e hZ hX hX).hom.app A) ≫
        (dmEtaleDerivedTriangleComparison v g g t hX hX hF).hom.app A := by
    have h := bigJFixed_triangle_expand hX hZ hX hF f w g v g e t A
    rw [bigJFixed_triangle_change hX hF hZ f k (g.vcomp w) g α b
      (Bicategory.associator (B := SchPseudofunctor.{0}) g w f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g e ≪≫ t) A, h]
    simp only [C, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rfl
  let r := Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g
  have hr : (dmEtaleDerivedTriangleComparison (𝟙 (schemeStack S).toSchPseudofunctor) g g r hX hX hF).hom.app A =
      G.map ((dmDerivedPullbackIdentityIso X hX).hom.app A) := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      r, dmEtaleDerivedPullbackRightUnit hX hF g, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      Iso.inv_hom_id_app_assoc]
    exact Category.comp_id (G.map ((dmDerivedPullbackIdentityIso X hX).hom.app A))
  have hc : (dmEtaleDerivedTriangleComparison u g g c.symm hX hX hF).hom.app A ≫
      (dmEtaleDerivedTwoMorphism hX hF c ≪≫ dmDerivedPullbackCompIso u g hX hX hF).hom.app A =
      𝟙 _ := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_symm_hom_app,
      Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  apply (cancel_epi ((dmEtaleDerivedTriangleComparison a k g γ hZ hX hF).hom.app A)).mp
  rw [Iso.hom_inv_id_app_assoc, face p _ ep β r, hr, face a _ ea γ c.symm,
    ← Category.assoc, C.hom.naturality θ.inv]
  simp only [Category.assoc]
  rw [← Category.assoc
    ((dmEtaleDerivedTriangleComparison u g g c.symm hX hX hF).hom.app A), hc, Category.id_comp]
  simp only [G, Functor.comp_map, ← Functor.map_comp, hd]

end HodgeAtoms.Stack
