module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# The cotangent square of a morphism of base changes

A morphism between two base changes of a morphism `p : X ⟶ S` is compatible with the pullbacks of
the relative cotangent object of `p`, also after pulling back along compatible points.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

/-- For a morphism `m : Z ⟶ Y` between two base changes of `p : X ⟶ S`, the cotangent map of
`Z ⟶ X` is the pullback along `m` of the cotangent map of `Y ⟶ X` followed by that of `m`. -/
theorem relativeDmCotangentDescent_eq_of_baseChange_map
    {X S Y D Z E : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hS : IsAlgebraicStack S) (hD : IsAlgebraicStack D) (hE : IsAlgebraicStack E)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {q' : Z.toSchPseudofunctor ⟶ E.toSchPseudofunctor}
    {r : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {r' : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : D.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {b : E.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (cY : r ≫ p ≅ q ≫ h) (cZ : r' ≫ p ≅ q' ≫ b ≫ h)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (ε : m ≫ r ≅ r') (η : m ≫ q ≅ q' ≫ b)
    (hm : ε.hom ▷ p ≫ (cZ ≪≫ (Bicategory.associator q' b h).symm).hom =
      (Bicategory.associator m r p).hom ≫ m ◁ cY.hom ≫
        (Bicategory.associator m q h).inv ≫ η.hom ▷ h)
    (A : RelativeDmCotangentPresentation p) (C : RelativeDmCotangentPresentation q)
    (C' : RelativeDmCotangentPresentation q')
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Z)] :
    ((dmEtaleDerivedTwoMorphism hX hZ ε.symm).hom.app (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso r m hX hY hZ).hom.app (A.cotangentObject hX hS)) ≫
      (dmStackDerivedPullback m hY hZ).map
          (RelativeDmCotangentDescent hX hY hS hD p q r h cY A C).val ≫
        (RelativeDmCotangentDescent hY hZ hD hE q q' m b η C C').val =
      (RelativeDmCotangentDescent hX hZ hS hE p q' r' (b ≫ h) cZ A C').val := by
  have hcell : Bicategory.whiskerRightIso ε.symm p ≪≫
      ((Bicategory.associator m r p) ≪≫ Bicategory.whiskerLeftIso m cY ≪≫
        (Bicategory.associator m q h).symm ≪≫ Bicategory.whiskerRightIso η h ≪≫
        Bicategory.associator q' b h) = cZ := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom] at hm ⊢
    rw [← Category.assoc] at hm
    have h₂ := congrArg (fun z => ε.inv ▷ p ≫ z ≫ (Bicategory.associator q' b h).hom) hm
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h₂
    rw [← h₂, ← Category.assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
      Bicategory.id_whiskerRight, Category.id_comp]
  rw [Category.assoc,
    ← relativeDmCotangentDescent_comp hX hY hZ hS hD hE (e := cY) (e' := η) A C C']
  exact relativeDmCotangentDescent_val_congr_left _ _ _ A C' hX hZ hS hE (α := ε.symm) hcell

/-- The formal step of the next theorem: the coherence of the pullbacks along the two
factorisations, naturality of the comparison along `m`, and the cotangent identity on `Z`. -/
private theorem pulled_square_formal {V₀ V₁ V₂ V₃ : Type*} [Category V₀] [Category V₁]
    [Category V₂] [Category V₃] (Pa : V₁ ⥤ V₃) (Pt : V₀ ⥤ V₁) (Ps : V₂ ⥤ V₃) (Pm : V₀ ⥤ V₂)
    (w : Pt ⋙ Pa ⟶ Pm ⋙ Ps) {M N : V₀} {O O' : V₂} {G : V₁} {K K' : V₃} {RO : V₂}
    (c : K ⟶ Pa.obj G) (τ : G ⟶ Pt.obj M) (d : M ⟶ N)
    (δ : Pm.obj N ⟶ O) (o : O ⟶ O') (α : K ⟶ K') (σ : K' ⟶ Ps.obj RO) (ρ : RO ⟶ Pm.obj M)
    (z : RO ⟶ O) (hcoh : c ≫ Pa.map τ ≫ w.app M = α ≫ σ ≫ Ps.map ρ)
    (hz : ρ ≫ Pm.map d ≫ δ = z) {N' : V₀} (ν : N ≅ N') :
    c ≫ Pa.map (τ ≫ Pt.map (d ≫ ν.hom)) ≫ w.app N' ≫ Ps.map (Pm.map ν.inv ≫ δ ≫ o) =
      α ≫ σ ≫ Ps.map (z ≫ o) := by
  have hw := w.naturality (d ≫ ν.hom)
  simp only [Functor.comp_map] at hw
  calc c ≫ Pa.map (τ ≫ Pt.map (d ≫ ν.hom)) ≫ w.app N' ≫ Ps.map (Pm.map ν.inv ≫ δ ≫ o)
      = c ≫ Pa.map τ ≫ (Pa.map (Pt.map (d ≫ ν.hom)) ≫ w.app N') ≫
          Ps.map (Pm.map ν.inv ≫ δ ≫ o) := by
        rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
    _ = (c ≫ Pa.map τ ≫ w.app M) ≫ Ps.map (Pm.map (d ≫ ν.hom)) ≫
          Ps.map (Pm.map ν.inv ≫ δ ≫ o) := by rw [hw]; simp only [Category.assoc]
    _ = α ≫ σ ≫ Ps.map (ρ ≫ Pm.map (d ≫ ν.hom) ≫ Pm.map ν.inv ≫ δ ≫ o) := by
        rw [hcoh]; simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [← hz]
        congr 3
        simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]

/-- The cotangent square of a morphism `m : Z ⟶ Y` of base changes of `p : X ⟶ S`, pulled back along
points `t : T ⟶ Y` and `s : U ⟶ Z` that agree through `a : U ⟶ T`. The objects `N` and `N'` are
isomorphic copies of the relative cotangent objects of `Y` and `Z`. -/
theorem relativeDmCotangentDescent_pulled_square
    {X S Y D Z E T U : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (hS : IsAlgebraicStack S) (hD : IsAlgebraicStack D) (hE : IsAlgebraicStack E)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {q' : Z.toSchPseudofunctor ⟶ E.toSchPseudofunctor}
    {r : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {r' : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : D.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {b : E.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (cY : r ≫ p ≅ q ≫ h) (cZ : r' ≫ p ≅ q' ≫ b ≫ h)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (ε : m ≫ r ≅ r') (η : m ≫ q ≅ q' ≫ b)
    (hm : ε.hom ▷ p ≫ (cZ ≪≫ (Bicategory.associator q' b h).symm).hom =
      (Bicategory.associator m r p).hom ≫ m ◁ cY.hom ≫
        (Bicategory.associator m q h).inv ≫ η.hom ▷ h)
    (g : T.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : T.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (s : U.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (a : U.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (α : t ≫ r ≅ g) (α' : s ≫ r' ≅ a ≫ g) (θ : s ≫ m ≅ a ≫ t)
    (hθ : θ.hom ▷ r = ((Bicategory.associator s m r) ≪≫ Bicategory.whiskerLeftIso s ε ≪≫ α' ≪≫
      ((Bicategory.associator a t r) ≪≫ Bicategory.whiskerLeftIso a α).symm).hom)
    (A : RelativeDmCotangentPresentation p) (C : RelativeDmCotangentPresentation q)
    (C' : RelativeDmCotangentPresentation q')
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves Z)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves T)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves U)]
    {N : DerivedCategory (ModuleSheaves Y)} {N' : DerivedCategory (ModuleSheaves Z)}
    (ν : N ≅ C.cotangentObject hY hD) (ν' : N' ≅ C'.cotangentObject hZ hE) :
    (dmDerivedPullbackCompIso g a hX hT hU).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback a hT hU).map
          (((dmEtaleDerivedTwoMorphism hX hT α.symm).hom.app (A.cotangentObject hX hS) ≫
              (dmDerivedPullbackCompIso r t hX hY hT).hom.app (A.cotangentObject hX hS)) ≫
            (dmStackDerivedPullback t hY hT).map
              ((RelativeDmCotangentDescent hX hY hS hD p q r h cY A C).val ≫ ν.inv)) ≫
        (dmDerivedPullbackCompIso t a hY hT hU).inv.app N ≫
        (dmEtaleDerivedTwoMorphism hY hU θ).inv.app N ≫
        (dmDerivedPullbackCompIso m s hY hZ hU).hom.app N ≫
        (dmStackDerivedPullback s hZ hU).map
          ((dmStackDerivedPullback m hY hZ).map ν.hom ≫
            (RelativeDmCotangentDescent hY hZ hD hE q q' m b η C C').val ≫ ν'.inv) =
      ((dmEtaleDerivedTwoMorphism hX hU α'.symm).hom.app (A.cotangentObject hX hS) ≫
          (dmDerivedPullbackCompIso r' s hX hZ hU).hom.app (A.cotangentObject hX hS)) ≫
        (dmStackDerivedPullback s hZ hU).map
          ((RelativeDmCotangentDescent hX hZ hS hE p q' r' (b ≫ h) cZ A C').val ≫ ν'.inv) := by
  have hcoh := dmDerivedPullback_factorisation_coherence hX hY hZ hT hU g r r' t s a m α α' ε θ hθ
    (A.cotangentObject hX hS)
  have hz := relativeDmCotangentDescent_eq_of_baseChange_map hX hY hZ hS hD hE cY cZ m ε η hm A C C'
  have H := pulled_square_formal (dmStackDerivedPullback a hT hU) (dmStackDerivedPullback t hY hT)
    (dmStackDerivedPullback s hZ hU) (dmStackDerivedPullback m hY hZ)
    ((dmDerivedPullbackCompIso t a hY hT hU).inv ≫ (dmEtaleDerivedTwoMorphism hY hU θ).inv ≫
      (dmDerivedPullbackCompIso m s hY hZ hU).hom) _ _ _ _ ν'.inv _ _ _ _ hcoh hz ν.symm
  simp only [NatTrans.comp_app, Category.assoc] at H ⊢
  exact H

end HodgeAtoms.Stack
