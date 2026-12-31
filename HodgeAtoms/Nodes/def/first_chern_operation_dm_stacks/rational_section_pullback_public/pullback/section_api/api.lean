module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u
section construction

variable {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))





variable (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))


/-- The value of the pulled representative on an étale object is obtained by
applying the inverse-image section map and then the module pullback unit. -/
theorem rationalSectionRepresentative.pullback_section_apply
    (r : rationalSectionRepresentative Y L)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hpre : ∀ (T : AlgebraicGeometry.Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) x ∈
          fPts ⁻¹' r.1.1)
    (hW : ∀ (T : AlgebraicGeometry.Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) x ∈
          (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r).1.1) :
    (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r).2.1
        (op ⟨W, hW⟩) =
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
          (rationalSectionRepresentative.toSheafHom hY L r)).hom ≫
        rationalSectionPullbackUnit φ hX hY L).app (op W)
        (Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
          r.1.1 r.1.2.1 W hpre)).default := by
  revert hW
  rw [rationalSectionRepresentative.pullback.eq_def]
  intro hW
  rfl



/-- On an étale object inside the domain, the sheaf map associated to a
rational representative recovers its given section. -/
theorem rationalSectionRepresentative.toSheafHom_yoneda
    (r : rationalSectionRepresentative Y L)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (z : (denseOpenSubterminal Y r.1.1).obj (op V)) :
    (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
        (yonedaEquiv.symm z) ≫ rationalSectionRepresentative.toSheafHom hY L r =
      ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).homEquiv
        _ _).symm (yonedaEquiv.symm (r.2.1 (op ⟨V, z.down.down⟩))) := by
  rw [rationalSectionRepresentative.toSheafHom.eq_def,
    ← Adjunction.homEquiv_naturality_left_symm]
  congr 1
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [rationalSectionRepresentative.toSubterminalHom.eq_def]
  exact (Equiv.apply_symm_apply yonedaEquiv _).symm


end construction
end HodgeAtoms.Stack
