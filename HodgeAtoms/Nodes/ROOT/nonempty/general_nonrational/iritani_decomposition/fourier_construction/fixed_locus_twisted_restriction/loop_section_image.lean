module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X

open Functor.Monoidal MonoidalCategory
seal modulePullback inducedEtaleRingedToposMorphism in
/-- On the test, a single generator computes the descent map through
every intermediate divisor chart carrying that test. -/
theorem bigJFixed_loop_section_image {Z W T C : StackInGroupoids.{0}} {B : AlgebraicGeometry.Scheme.{0}}
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) (hT : IsDeligneMumford T)
    (hB : IsAlgebraicStack (schemeStack B)) (hC : IsAlgebraicStack C)
    {p : St Z ⟶ St (schemeStack B)} {q : St W ⟶ St C} {s : St T ⟶ St C}
    (a : St T ⟶ St Z) (v : St T ⟶ St W) (e : v ≫ q ≅ s ≫ 𝟙 _)
    (P : RelativeDmCotangentPresentation p) (J : RelativeDmCotangentPresentation q)
    (R : RelativeDmCotangentPresentation s)
    (hp : (P.cotangentObject hZ hB).IsLE (-1)) (hj : (J.cotangentObject hW hC).IsLE (-1))
    (f : 𝟙_ _ ≅ (DerivedCategory.homologyFunctor _ (-1)).obj (P.cotangentObject hZ hB)) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules T) (-1)
    let V := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism v hW hT)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism v hW hT)
    let y := (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism v hW hT) _ (-1) hj).inv ≫
      H.map (RelativeDmCotangentDescent hW hT hC hC _ _ v (𝟙 _) e J R).val
    ∃ F : 𝟙_ _ ≅ H.obj ((dmStackDerivedPullback a hZ hT).obj (P.cotangentObject hZ hB)),
      ∀ (θ : St W ⟶ St Z) (u : St C ⟶ St (schemeStack B))
        (d : θ ≫ p ≅ q ≫ u) (c : a ≫ p ≅ s ≫ u), (v ≫ θ ≅ a) →
      let M := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism θ hZ hW)
      letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ hZ hW)
      let z := (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism θ hZ hW) _ (-1) hp).inv ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          (RelativeDmCotangentDescent hZ hW hB hC _ _ θ u d P J).val
      F.hom ≫ H.map (RelativeDmCotangentDescent hZ hT hB hC _ _ a u c P R).val =
        (εIso V).hom ≫ V.map ((εIso M).hom ≫ M.map f.hom ≫ z) ≫ y := by
  intro H V y
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism v hW hT)
  let g := 𝟙 (St Z)
  let i := 𝟙 (St (schemeStack B))
  let b := (Bicategory.leftUnitor p) ≪≫ (Bicategory.rightUnitor p).symm
  let L := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism g hZ hZ)
  let A := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism a hZ hT)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g hZ hZ)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a hZ hT)
  let X := (RelativeDmCotangentDescent hZ hZ hB hB p p g i b P P).val
  have hx : X = (dmDerivedPullbackIdentityIso Z hZ).hom.app (P.cotangentObject hZ hB) :=
    (relativeDmCotangent_pasting hZ hZ hZ hB hB hB g i g i b b P P P).1
  have hi : IsIso X := by rw [hx]; infer_instance
  let Y := (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism g hZ hZ) _ (-1) hp).symm ≪≫
    (DerivedCategory.homologyFunctor _ (-1)).mapIso (@asIso _ _ _ _ X hi)
  let F := εIso A ≪≫ A.mapIso (εIso L ≪≫ L.mapIso f ≪≫ Y) ≪≫
    (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism a hZ hT) _ (-1) hp).symm
  refine ⟨F,?_⟩
  intro θ u d c ρ M z
  have he := bigJFixed_loop_restrict hZ hZ hW hT hB hB hC hC p p u u θ q a s d c
    g i (𝟙 _) v b ((Bicategory.leftUnitor u) ≪≫ (Bicategory.rightUnitor u).symm) (ρ ≪≫ (Bicategory.rightUnitor a).symm) e
    (by intro D x; exact Discrete.hom_eq (X := _) (Y := _)) P P J R (-1) hp hp hj f.hom
  unfold F
  simp only [Iso.trans_hom]
  exact he

end HodgeAtoms.Stack
