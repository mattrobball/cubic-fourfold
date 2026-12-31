module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».pullback_trivialization_generator.api

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- The basis section of a pulled-back rank-one trivialization is the pullback of the basis
section: for a morphism `f : Y ⟶ X`, an open `U` in `X`, and a trivialization `t` of an
invertible sheaf `N` over `U`, the trivialization of `f^* N` over `f ⁻¹ᵁ U` obtained by pulling
back `t` along `f` has basis section equal to the pullback of the basis section of `t`. -/
@[blueprint "def.pullback_trivialization_generator"]
theorem pullbackTrivializationGenerator {Y X : Scheme} (f : Y ⟶ X) {U : X.Opens} {N : X.Modules}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ N.over U) :
    Scheme.Modules.trivializationGenerator ((Scheme.Modules.pullback f).obj N)
      ((TauCeti.SheafOfModules.freePUnitIsoUnit _).trans
        ((Scheme.Modules.pullbackOverUnitIso f U).trans
          (((Scheme.Modules.pullbackOver f U).mapIso
            (TauCeti.SheafOfModules.freePUnitIsoUnit _)).symm.trans
            (((Scheme.Modules.pullbackOver f U).mapIso t).trans
              (Scheme.Modules.pullbackOverObjIso f U N))))) =
      f.pullbackSectionsLE N U (f ⁻¹ᵁ U) le_rfl (Scheme.Modules.trivializationGenerator N t) := by
  have hgen : ∀ {Z : Scheme} (M : Z.Modules) {W : Z.Opens}
      (e : SheafOfModules.free (R := Z.ringCatSheaf.over W) PUnit ≅ M.over W),
      Scheme.Modules.trivializationGenerator M e =
        ((Scheme.Modules.trivializationCoordinateIso M e).inv).val.app
          (op (Over.mk (𝟙 W))) (1 : Γ(Z, W)) := by
    intro Z M W e
    apply (Scheme.Modules.trivializationCoordinate M e (𝟙 W)).injective
    rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator,
      Scheme.Modules.trivializationCoordinate_apply M e (𝟙 W)
        (((Scheme.Modules.trivializationCoordinateIso M e).inv).val.app
          (op (Over.mk (𝟙 W))) (1 : Γ(Z, W)))]
    have h2 := congrArg (fun φ => φ.val.app (op (Over.mk (𝟙 W))) (1 : Γ(Z, W)))
      (Iso.inv_hom_id (Scheme.Modules.trivializationCoordinateIso M e))
    exact h2.symm
  have evalU : ∀ {Z : Scheme} (W : Z.Opens) (M : Z.Modules)
      (hUnit : (SheafOfModules.unit (W.toScheme.ringCatSheaf) : W.toScheme.Modules) =
        (Scheme.Modules.overEquiv W).functor.obj
          (SheafOfModules.unit (Z.ringCatSheaf.over W)))
      (α : SheafOfModules.unit (Z.ringCatSheaf.over W) ⟶ M.over W),
      (M.restrictAppTopIso W).hom
        ((((eqToHom hUnit ≫ (Scheme.Modules.overEquiv W).functor.map α) ≫
            ((Scheme.Modules.overFunctorEquiv W).app M).hom).val.app (op ⊤))
          (1 : Γ(W.toScheme, ⊤))) =
      (α.val.app (op (Over.mk (𝟙 W)))) (1 : Γ(Z, W)) := by
    intro Z W M hUnit α
    rw [Scheme.Modules.restrictAppTopIso_hom]
    let topOver : Over W := (TopologicalSpace.Opens.overEquivalence W).symm.functor.obj ⊤
    let fOver : Over.mk (𝟙 W) ⟶ topOver :=
      Over.homMk (eqToHom W.ι_image_top.symm) (Subsingleton.elim _ _)
    have hnat := (ConcreteCategory.congr_hom (α.val.naturality fOver.op)
      (1 : Γ(Z, W.ι ''ᵁ ⊤))).symm
    change M.presheaf.map (eqToHom W.ι_image_top.symm).op
        ((α.val.app (op topOver)) (1 : Γ(Z, W.ι ''ᵁ ⊤))) =
      (α.val.app (op (Over.mk (𝟙 W))))
        (Z.presheaf.map (eqToHom W.ι_image_top.symm).op 1) at hnat
    rw [map_one] at hnat
    exact hnat
  set t' : SheafOfModules.free (R := Y.ringCatSheaf.over (f ⁻¹ᵁ U)) PUnit ≅
      ((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U) :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).trans
      ((Scheme.Modules.pullbackOverUnitIso f U).trans
        (((Scheme.Modules.pullbackOver f U).mapIso
          (TauCeti.SheafOfModules.freePUnitIsoUnit _)).symm.trans
          (((Scheme.Modules.pullbackOver f U).mapIso t).trans
            (Scheme.Modules.pullbackOverObjIso f U N)))) with ht'
  have hLHS : Scheme.Modules.trivializationGenerator ((Scheme.Modules.pullback f).obj N) t' =
      (((Scheme.Modules.pullback f).obj N).restrictAppTopIso (f ⁻¹ᵁ U)).hom
        ((((eqToHom (rfl : (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf : (f ⁻¹ᵁ U).toScheme.Modules) =
            (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U)))) ≫
          (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
            (Scheme.Modules.trivializationCoordinateIso ((Scheme.Modules.pullback f).obj N) t').inv) ≫
            ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N)).hom).val.app (op ⊤))
          (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))) := by
    rw [hgen ((Scheme.Modules.pullback f).obj N) t']
    apply Eq.symm
    apply evalU
  have hMu : ((((eqToHom (rfl : (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf : (f ⁻¹ᵁ U).toScheme.Modules) =
            (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.obj (SheafOfModules.unit (Y.ringCatSheaf.over (f ⁻¹ᵁ U)))) ≫
          (Scheme.Modules.overEquiv (f ⁻¹ᵁ U)).functor.map
            (Scheme.Modules.trivializationCoordinateIso ((Scheme.Modules.pullback f).obj N) t').inv) ≫
            ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N)).hom).val.app (op ⊤))
          (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))) =
      (((Scheme.Modules.pullback f).obj N).restrictAppTopIso (f ⁻¹ᵁ U)).inv
        (f.pullbackSections N U (Scheme.Modules.trivializationGenerator N t)) := by
    rw [ht']
    have h1 := congrArg (fun φ => φ.val.app (op ⊤) (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤)))
      (pullbackOverMapMuPrimeInv_eq f t)
    refine h1.trans ?_
    have hsplitGen : ∀ {Z : Scheme} {A B C : Z.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Γ(A, ⊤)),
        (φ ≫ ψ).app ⊤ x = ψ.app ⊤ (φ.app ⊤ x) :=
      fun φ ψ x => (congrArg (fun θ => θ x) (Scheme.Modules.Hom.comp_app φ ψ)).trans
        (ConcreteCategory.comp_apply _ _ _)
    have hcong : ∀ {Z : Scheme} {B C : Z.Modules} (ψ : B ⟶ C) {x y : Γ(B, ⊤)}, x = y → ψ.app ⊤ x = ψ.app ⊤ y :=
      by intro Z B C ψ x y h; exact congrArg _ h
    have hconv : ∀ {Z : Scheme} {A B : Z.Modules} (φ : A ⟶ B) (x : Γ(A, ⊤)),
        φ.val.app (op ⊤) x = φ.app ⊤ x :=
      fun φ x => rfl
    have hcancel : ∀ y : Γ((((Scheme.Modules.pullback f).obj N).restrict (f ⁻¹ᵁ U).ι), ⊤),
        (((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N)).hom.app ⊤)
          ((((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app ((Scheme.Modules.pullback f).obj N)).inv.app ⊤) y) = y := by
      intro y
      simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        Iso.inv_hom_id, Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply]
    refine (hconv _ _).trans ?_
    simp only [← Category.assoc]
    refine (hsplitGen _ _ _).trans ?_
    refine (hcong ((      (((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
            ((Scheme.Modules.pullback f).obj N) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app
              ((Scheme.Modules.pullback f).obj N) ≪≫
            (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app N ≪≫
            (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app N ≪≫
            ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app N).symm ≪≫
            (Scheme.Modules.pullback (f ∣_ U)).mapIso
              ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm) ≪≫
          (Scheme.Modules.pullback (f ∣_ U)).mapIso
            ((Scheme.Modules.overFunctorEquiv U).app N).symm)).inv ≫
      ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
        ((Scheme.Modules.pullback f).obj N)).hom)) (pullbackObjUnitIso_inv_map_app f t)).trans ?_
    refine (hsplitGen _ _ _).trans ?_
    refine (hcong (((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ U)).app
        ((Scheme.Modules.pullback f).obj N)).hom) (pullbackOverBigIso_inv_app_pullbackSections f t)).trans ?_
    exact hcancel _
  rw [hLHS, hMu, Scheme.Hom.pullbackSectionsLE_self]
  simp

end HodgeAtoms
