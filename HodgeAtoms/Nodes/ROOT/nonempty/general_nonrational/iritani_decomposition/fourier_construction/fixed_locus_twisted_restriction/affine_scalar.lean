module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_unit
import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitHomothety
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

open Functor.Monoidal

/-- Transport of a scalar through naturally isomorphic functors is independent
of the chosen identifications of the two images with the tensor unit. -/
theorem bigJFixed_scalar_conjugation {C D : Type*} [Category C] [Category D]
    [MonoidalCategory D] {F G : C ⥤ D} (κ : F ≅ G) {X : C}
    (a : 𝟙_ D ≅ F.obj X) (b : 𝟙_ D ≅ G.obj X) (d : X ⟶ X) :
    a.hom ≫ F.map d ≫ a.inv = b.hom ≫ G.map d ≫ b.inv := by
  let c := a ≪≫ κ.app X ≪≫ b.symm
  apply (cancel_mono c.hom).mp
  rw [Stacks.CategoryTheory.MonoidalCategory.comp_comm_tensorUnit
    (b.hom ≫ G.map d ≫ b.inv) c.hom]
  simp only [c, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
    Iso.inv_hom_id_assoc, κ.hom.naturality_assoc]

seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- Pulling a normalized scalar to an affine test through an intermediate
DM stack gives the image of its value at one under the test ring map. -/
theorem bigJFixed_affine_scalar {R A : Type} [CommRing R] [CommRing A]
    (k : R →+* A) (u : R) {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W) :
    let T := Spec (.of R)
    let U := Spec (.of A)
    let X := (schemeStack T).toSchPseudofunctor
    let Y := (schemeStack U).toSchPseudofunctor
    ∀ (i : W.toSchPseudofunctor ⟶ X) (v : Y ⟶ W.toSchPseudofunctor),
    (v ≫ i ≅ schemeStackMap (Spec.map (CommRingCat.ofHom k))) →
    let V := IdAt T
    let V' := IdAt U
    let hT := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism i hT hW
    let h := inducedEtaleRingedToposMorphism v hW hU
    let L := Sheaf.modulePullback.{1} _ _ g
    let P := Sheaf.modulePullback.{1} _ _ h
    letI := Sheaf.modulePullbackMonoidal _ _ g
    letI := Sheaf.modulePullbackMonoidal _ _ h
    ∀ d : 𝟙_ (DifferentialStackModules (schemeStack T)) ⟶ 𝟙_ _,
    d.val.app (op V) (1 : (structureSheafCommRing X).obj.obj (op V)) =
      (toSheafify (etaleTopology X) (structurePresheaf X)).app (op V)
        ((representedGlobalSectionsEvaluation T).symm ((Scheme.ΓSpecIso (.of R)).inv u)) →
    ((εIso P).hom ≫ P.map ((εIso L).hom ≫ L.map d ≫ (εIso L).inv) ≫
      (εIso P).inv).val.app (op V') (1 : (structureSheafCommRing Y).obj.obj (op V')) =
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op V')
        ((representedGlobalSectionsEvaluation U).symm ((Scheme.ΓSpecIso (.of A)).inv (k u))) := by
  intro T U X Y i v γ V V' hT hU g h L P d hd
  let := Sheaf.modulePullbackMonoidal _ _ g
  let := Sheaf.modulePullbackMonoidal _ _ h
  let r := schemeStackMap (Spec.map (CommRingCat.ofHom k))
  let t := inducedEtaleRingedToposMorphism r hT hU
  let Q := Sheaf.modulePullback.{1} _ _ t
  let := Sheaf.modulePullbackMonoidal _ _ t
  let κ : L ⋙ P ≅ Q := (etaleModuleCompIso i v hT hW hU).symm ≪≫
    etaleModuleTwoIso γ hT hU
  have eq : (εIso P).hom ≫ P.map ((εIso L).hom ≫ L.map d ≫ (εIso L).inv) ≫
      (εIso P).inv = (εIso Q).hom ≫ Q.map d ≫ (εIso Q).inv := by
    simpa only [Functor.map_comp, Category.assoc, Iso.trans_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.comp_map] using
        bigJFixed_scalar_conjugation κ (εIso P ≪≫ P.mapIso (εIso L)) (εIso Q) d
  rw [eq]
  exact bigJFixed_scalar_test k u d hd
end HodgeAtoms
