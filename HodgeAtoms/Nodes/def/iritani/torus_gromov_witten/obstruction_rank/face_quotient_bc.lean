module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_coker_pull
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_generators
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_degree_derivation
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_degree_generator
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_relative_coker
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_square
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open SimplicialSpaceEtaleSite

universe u



local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)


local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)





local notation "Tot" X:arg => SimplicialSpaceEtaleSite.structureSheaf X
local notation "Top" X:arg => SimplicialSpaceEtaleSite.topology X
/-- A differential compatible with generators induces an isomorphism on
the two face quotients when their comparison square is cartesian. -/
theorem simplicialFace_quotient_baseChange
    {W U S : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ S) (p₁ p₂ : W ⟶ U)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {P : AlgSpace.{u}} (r : U.obj k ⟶ P) (j : P ⟶ U.obj n) (s : P ⟶ S.obj k)
    (hj : r ≫ j = U.map φ) (hs : r ≫ s = t.app k)
    (hc : @IsTwoCartesian (ofAlgSpace P) (ofAlgSpace (U.obj n)) (ofAlgSpace (S.obj k)) (ofAlgSpace (S.obj n))
        (SpaceMap j) (SpaceMap s) (SpaceMap (t.app n)) (SpaceMap (S.map φ)))
    {Q : AlgSpace.{u}} (a : W.obj k ⟶ Q) (b : Q ⟶ W.obj n) (c : Q ⟶ U.obj k)
    (hb : a ≫ b = W.map φ) (hc' : a ≫ c = p₁.app k)
    (hQ : @IsTwoCartesian (ofAlgSpace Q) (ofAlgSpace (W.obj n)) (ofAlgSpace (U.obj k)) (ofAlgSpace (U.obj n))
        (SpaceMap b) (SpaceMap c) (SpaceMap (p₁.app n)) (SpaceMap (U.map φ)))
    (v : Q ⟶ P)
    (hv : @IsTwoCartesian (ofAlgSpace (W.obj k)) (ofAlgSpace (U.obj k)) (ofAlgSpace Q) (ofAlgSpace P)
        (SpaceMap (p₂.app k)) (SpaceMap a) (SpaceMap r) (SpaceMap v)) :
    let g := Ringed p₂
    let M := (sheafDifferentialPair (Ringed t).structureMap).1
    let N := (sheafDifferentialPair (Ringed p₁).structureMap).1
    let L := modulePullback (Tot U) (Tot W) g
    ∀ (f : L.obj M ⟶ N),
      (∀ (V : SimplicialSpaceEtaleSite U) (Z : SimplicialSpaceEtaleSite W)
        (a : (g.geometric.L.obj ((presheafToSheaf (Top U) (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op Z)) (b : (Tot U).obj.obj (op V)),
        f.val.app (op Z) (modulePullbackPointValue g M a
          ((sheafDifferentialPair (Ringed t).structureMap).2.d b)) =
        (sheafDifferentialPair (Ringed p₁).structureMap).2.d
          (cotangentPulledBackRingSections g.geometric g.structureMap a b)) →
    IsIso ((cokernel (faceMap_isIso_iff_simplicialFaceCartesian (D := W) φ).choose).map f) := by
  intro g M N L f hf
  let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
  let σ := (faceMap_isIso_iff_simplicialFaceCartesian (D := W) φ).choose
  let R := modulePullback (Ring (U.obj k)) (Ring (W.obj k))
    (EtMap (W.obj k) (U.obj k) (p₂.app k))
  let θ := (exists_degreePullbackIso_pointValue p₂ k).choose
  obtain ⟨i, hi⟩ := simplicialFace_relativeCokernel t φ r j s hj hs hc
  obtain ⟨i', hi'⟩ := simplicialFace_relativeCokernel p₁ φ a b c hb hc' hQ
  obtain ⟨e, he⟩ := simplicialFace_cokernel_pullback p₂ φ
  have H := isIso_of_relative_quotient_generators
    (algebraicSpace_isDeligneMumford P) (algebraicSpace_isDeligneMumford (U.obj k))
    (algebraicSpace_isDeligneMumford Q) (algebraicSpace_isDeligneMumford (W.obj k))
    (SpaceMap r) (SpaceMap a) (SpaceMap (p₂.app k)) (SpaceMap v) hv
    ((cokernel.π τ).app M) ((cokernel.π σ).app N) i i'
    (fun (V : Chart (U.obj k)) (b : (Ring (U.obj k)).obj.obj (op V)) =>
      (degreeRestriction_sheafDifferentialPair_iso_derivation t k).choose.inv.val.app (op V)
        ((sheafDifferentialPair (EtMap (U.obj k) (S.obj k) (t.app k)).structureMap).2.d b))
    (fun (V : Chart (W.obj k)) (b : (Ring (W.obj k)).obj.obj (op V)) =>
      (degreeRestriction_sheafDifferentialPair_iso_derivation p₁ k).choose.inv.val.app (op V)
        ((sheafDifferentialPair (EtMap (W.obj k) (U.obj k) (p₁.app k)).structureMap).2.d b)) hi hi'
    _ _ (cokernel_whisker_square τ σ L R θ e he f)
    (simplicialFace_degree_generator t p₁ p₂ k f hf)
  exact (isIso_comp_left_iff (e.inv.app M) ((cokernel σ).map f)).mp H

end HodgeAtoms.Stack
