module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_det_tilde_self_base_change

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

/-- Appending a chain identification to an affine term is the same as
composing the two linear identifications first. -/
@[blueprint "HodgeAtoms.tilde_iso_trans_linear"]
theorem tilde_iso_trans_linear {K : Type u} [CommRing K] {X : (Spec (CommRingCat.of K)).Modules}
    {M N P : ModuleCat.{u} K} (e : X ≅ (tilde.functor (CommRingCat.of K)).obj M)
    (a : M ≃ₗ[K] N) (Y : P ≅ N) :
    (e ≪≫ (tilde.functor (CommRingCat.of K)).mapIso a.toModuleIso) ≪≫
        (tilde.functor (CommRingCat.of K)).mapIso Y.symm =
      e ≪≫ (tilde.functor (CommRingCat.of K)).mapIso
        (a ≪≫ₗ Y.toLinearEquiv.symm).toModuleIso := by
  rw [Iso.trans_assoc, ← Functor.mapIso_trans]
  exact congrArg (fun t => e ≪≫ (tilde.functor (CommRingCat.of K)).mapIso t) (Iso.ext rfl)

/-- Replacing the chain identification of an affine term and composing the
two linear identifications gives the same composite. -/
@[blueprint "HodgeAtoms.tilde_iso_trans_change"]
theorem tilde_iso_trans_change {K : Type u} [CommRing K] {X : (Spec (CommRingCat.of K)).Modules}
    {M N P Q : ModuleCat.{u} K} (e : X ≅ (tilde.functor (CommRingCat.of K)).obj M)
    (Y : P ≅ M) (a : M ≃ₗ[K] N) (Z : Q ≅ N) :
    e ≪≫ (tilde.functor (CommRingCat.of K)).mapIso
        (a ≪≫ₗ Z.toLinearEquiv.symm).toModuleIso =
      (e ≪≫ (tilde.functor (CommRingCat.of K)).mapIso Y.symm) ≪≫
        (tilde.functor (CommRingCat.of K)).mapIso (Y ≪≫ a.toModuleIso ≪≫ Z.symm) := by
  rw [Iso.trans_assoc, ← Functor.mapIso_trans, Iso.symm_self_id_assoc]
  exact congrArg (fun t => e ≪≫ (tilde.functor (CommRingCat.of K)).mapIso t) (Iso.ext rfl)

/-- A map followed by a composite through its inverse is the remaining map. -/
@[blueprint "HodgeAtoms.tilde_map_cancel_inverse"]
theorem tilde_map_cancel_inverse {K : Type u} [CommRing K] {M N P : Type u}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module K M] [Module K N] [Module K P]
    (e : M ≃ₗ[K] N) (t : N ≃ₗ[K] M) (h : t = e.symm) (o : M →ₗ[K] P) :
    (tilde.functor (CommRingCat.of K)).map e.toModuleIso.hom ≫
        (tilde.functor (CommRingCat.of K)).map (ModuleCat.ofHom (o ∘ₗ t.toLinearMap)) =
      (tilde.functor (CommRingCat.of K)).map (ModuleCat.ofHom o) := by
  subst h
  rw [← Functor.map_comp]
  refine congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  exact congrArg o (e.symm_apply_apply x)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Base change of the affine determinant description along the identity of the
coefficient ring, with each term identification written as one linear map. -/
@[blueprint "HodgeAtoms.affine_det_tilde_self_base_change_lid"]
theorem affine_det_tilde_self_base_change_lid
    {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hi : IsRegularClosedImmersion i) [Smooth p] [SmoothOfRelativeDimension d p]
    (hd : 1 ≤ d)
    (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
      (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d-1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : CommRingCat.{u}} (f : Spec A ⟶ W) [Flat f]
    (M₀ M₁ N₀ N₁ : ModuleCat.{u} A)
    [Module.FinitePresentation A (N₁.exteriorPower (d-1))] :
    letI : IsClosedImmersion i := hi.1
    let ap : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' ap.hom)
    let E₀ := (Scheme.Modules.pullback i).obj Ω
    let E₁ := i.conormal.obj
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj E₀
    let N := (SheafOfModules.exteriorPower W.sheaf (d-1)).obj E₁
    ∀ [E₀.IsQuasicoherent] [E₁.IsQuasicoherent] [D.IsQuasicoherent] [N.IsFinitePresentation]
      (e₀ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde M₀)
      (e₁ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde M₁)
      (X₀ : N₀ ≅ ModuleCat.of A (A ⊗[A] M₀))
      (X₁ : N₁ ≅ ModuleCat.of A (A ⊗[A] M₁)),
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap A A))
    letI : Flat ρ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    let F := tilde.functor A
    let pullTerm {E : W.Modules} {M : ModuleCat.{u} A} (e : (Scheme.Modules.pullback f).obj E ≅ tilde M) :=
      ((Scheme.Modules.pullbackComp ρ f).symm.app E) ≪≫ (Scheme.Modules.pullback ρ).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A A))).app M ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := A) M)
    ∀ (hId : f = ρ ≫ f),
      affineLocalDeterminantTildeIso p i d hi hd hE (ρ ≫ f) N₀ N₁
          (pullTerm e₀ ≪≫ F.mapIso X₀.symm) (pullTerm e₁ ≪≫ F.mapIso X₁.symm) =
      ((Scheme.Modules.pullbackCongr hId).app (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
        affineLocalDeterminantTildeIso p i d hi hd hE f N₀ N₁
          (e₀ ≪≫ F.mapIso ((TensorProduct.lid A M₀).symm ≪≫ₗ X₀.toLinearEquiv.symm).toModuleIso)
          (e₁ ≪≫ F.mapIso ((TensorProduct.lid A M₁).symm ≪≫ₗ X₁.toLinearEquiv.symm).toModuleIso) := by
  intro ap Ω E₀ E₁ D N _ _ _ _ e₀ e₁ X₀ X₁ ρ F pullTerm hId
  refine (affineDetTilde_selfBaseChange_direct p i d hi hd hE f M₀ M₁ N₀ N₁ e₀ e₁
    X₀.symm X₁.symm hId).trans ?_
  refine congrArg₂ (fun a b =>
    ((Scheme.Modules.pullbackCongr hId).app (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
      affineLocalDeterminantTildeIso p i d hi hd hE f N₀ N₁ a b) ?_ ?_
  · exact tilde_iso_trans_linear (K := A) (N := ModuleCat.of A (A ⊗[A] M₀)) e₀
      (TensorProduct.lid A M₀).symm X₀
  · exact tilde_iso_trans_linear (K := A) (N := ModuleCat.of A (A ⊗[A] M₁)) e₁
      (TensorProduct.lid A M₁).symm X₁

end HodgeAtoms
