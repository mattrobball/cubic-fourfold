module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public noncomputable section

namespace HodgeAtoms
open HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

set_option backward.isDefEq.respectTransparency false

private theorem bigJFixed_section_transport
    {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (S : D ⥤ C)
    (u : L ⋙ S ≅ 𝟭 C) {A N : D} {E K : C}
    (c : L.obj K ⟶ N) [IsIso c] (d : A ⟶ N) (φ : E ⟶ K)
    (k : A ⟶ L.obj E) (hk : k ≫ L.map φ ≫ c = d) :
    ∃ b : S.obj A ⟶ E, b ≫ φ = S.map (d ≫ inv c) ≫ u.hom.app K := by
  refine ⟨S.map k ≫ u.hom.app E, ?_⟩
  have nat : S.map (L.map φ) ≫ u.hom.app K = u.hom.app E ≫ φ := u.hom.naturality φ
  rw [← hk, Category.assoc, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    S.map_comp, Category.assoc, nat]

set_option cleanup.letToHave false in
/-- The section differential, identified by the given 2-cell and cotangent descent,
lifts through the very resolution carried by the stable map data. -/
theorem bigJFixed_section_kernel
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (T : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
    (σ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X (twoFibreProductStack p q))
    (r : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
      (σ.vcomp (TauCeti.Stack.twoFiberProduct.fst p q))
      (Pseudofunctor.StrongTrans.id (stableMapDMRealization Y n β).X.toSchPseudofunctor)) :
    let π : StackInGroupoids.Hom (twoFibreProductStack p q) (stableMapDMRealization Y n β).X :=
      TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom (twoFibreProductStack p q) C := TauCeti.Stack.twoFiberProduct.snd p q
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) T.hM T.hB T.a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) T.hU T.hC T.a'
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap Y.structureMap) (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules (twoFibreProductStack p q)) 0).obj
      (dmModulePullbackObj (SDM Y.scheme) T.hU T.F Ω)
    let L := dmStackDerivedPullback π T.hM T.hU
    let c := (RelativeDmCotangentDescent T.hM T.hU T.hB T.hC p ρ π q
      (twoFibreProductComm p q) I I').val
    let d := bigJFixed_target_differential Y.structureMap
      T.aS T.hU T.hC (TauCeti.Stack.twoFiberProduct.snd p q) T.hρ T.a' T.h T.F T.eF
    let S := dmStackDerivedPullback σ T.hU T.hM
    let u : L ⋙ S ≅ 𝟭 _ := (dmDerivedPullbackCompIso π σ T.hM T.hU T.hM).symm ≪≫
      dmEtaleDerivedTwoMorphism T.hM T.hM r ≪≫
      dmDerivedPullbackIdentityIso (stableMapDMRealization Y n β).X T.hM
    ∃ (e : T.pot.presentation = I) (_ : IsIso c)
      (b : S.obj A ⟶ DerivedCategory.Q.obj T.pot.resolution),
      b ≫ T.pot.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject T.hM T.hB) e) =
        S.map (d ≫ inv c) ≫ u.hom.app (I.cotangentObject T.hM T.hB) := by
  intro π ρ I I' Ω A L c d S u
  obtain ⟨e, k, hc, hk⟩ := bigJFixed_relative_kernel p q T
  have : IsIso c := hc
  exact ⟨e, hc, bigJFixed_section_transport L S u c d _ k hk⟩

end HodgeAtoms
