module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.affine_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)
open CategoryTheory.Sheaf Functor.Monoidal
set_option quotPrecheck false in
local notation "Sch" X:arg => (schemeStack X).toSchPseudofunctor

seal modulePullback inducedEtaleRingedToposMorphism in
/-- A test through an affine chart evaluates the restricted coefficient
by the ambient ring map of the test. -/
theorem bigJFixed_origin_test_scalar {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : R) (W : Scheme.{0}) (l : W ⟶ Spec (.of S))
    (T : CommRingCat.{0}) (v : Spec T ⟶ W) (k : R →+* T)
    (_hk : (v ≫ l) ≫ Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom k)) :
    let U := Spec (.of S)
    let V := IdAt U
    let V' := IdAt (Spec T)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hW : IsDeligneMumford (schemeStack W) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
    let hT := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec T))
    let g := inducedEtaleRingedToposMorphism (schemeStackMap l) hU hW
    let h := inducedEtaleRingedToposMorphism (schemeStackMap v) hW hT
    let L := modulePullback.{1} _ _ g
    let P := modulePullback.{1} _ _ h
    letI := modulePullbackMonoidal _ _ g
    letI := modulePullbackMonoidal _ _ h
    ∀ d : 𝟙_ (DifferentialStackModules (schemeStack U)) ⟶ 𝟙_ _,
    d.val.app (op V) (1 : (structureSheafCommRing (Sch U)).obj.obj (op V)) =
      (toSheafify (etaleTopology (Sch U)) (structurePresheaf (Sch U))).app (op V)
        ((representedGlobalSectionsEvaluation U).symm ((Scheme.ΓSpecIso (.of S)).inv (φ u))) →
    ((εIso P).hom ≫ P.map ((εIso L).hom ≫ L.map d ≫ (εIso L).inv) ≫
      (εIso P).inv).val.app (op V') (1 : (structureSheafCommRing (Sch (Spec T))).obj.obj (op V')) =
      (toSheafify (etaleTopology (Sch (Spec T))) (structurePresheaf (Sch (Spec T)))).app (op V')
        ((representedGlobalSectionsEvaluation (Spec T)).symm ((Scheme.ΓSpecIso T).inv (k u))) := by
  intro U V V' hU hW hT g h L P d hd
  obtain ⟨ψ,hψ⟩ := Spec.map_surjective (R := CommRingCat.of S) (S := T) (v ≫ l)
  have hc : CommRingCat.ofHom φ ≫ ψ = CommRingCat.ofHom k := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, _hk]
  have hu : ψ.hom (φ u) = k u := congrArg (fun f => CommRingCat.Hom.hom f u) hc
  rw [← hu]
  have γ : (show Sch (Spec T) ⟶ Sch W from schemeStackMap v) ≫
      (show Sch W ⟶ Sch (Spec (.of S)) from schemeStackMap l) ≅ schemeStackMap (Spec.map ψ) :=
    eqToIso ((schemeStackMap_comp_eq v l).symm.trans (congrArg schemeStackMap hψ.symm))
  exact bigJFixed_affine_scalar (R := S) (A := T) ψ.hom (φ u) (W := schemeStack W)
      hW (schemeStackMap l) (schemeStackMap v) γ d hd

end HodgeAtoms
