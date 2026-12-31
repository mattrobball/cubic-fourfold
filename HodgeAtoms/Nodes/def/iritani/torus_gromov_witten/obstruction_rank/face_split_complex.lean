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
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_bc
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_split_differential
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_split_quotient
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_arrow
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
/-- For split pairs whose relative comparison square is cartesian,
the diagonal correction becomes invertible on the face quotient. -/
theorem simplicialFace_split_quotient_complex
    {W U S : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ S) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (Tot U)))]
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
        (SpaceMap (p₂.app k)) (SpaceMap a) (SpaceMap r) (SpaceMap v)) 
    (K : CochainComplex (SheafOfModules.{u+1} (ringCatSheaf (Tot U))) ℤ)
    (hK : K = cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht)
    [(degreeModuleRestriction U k).Additive] [(degreeModuleRestriction U n).Additive]
    [(modulePullback (Ring (U.obj n)) (Ring (U.obj k))
      (EtMap (U.obj k) (U.obj n) (U.map φ))).Additive] :
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
    IsIso ((cokernel ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
      ((K.truncLE 1).truncGE 0))).d 0 1) := by
  subst K
  intro τ
  let T := ((cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht).truncLE 1).truncGE 0
  have hm := simplicialFace_split_quotient t p₁ p₂ d hd₁ hd₂ ht φ
    r j s hj hs hc a b c hb hc' hQ v hv
  exact isIso_cokernel_d_of_arrow τ T (T.d 0 1) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hm

end HodgeAtoms.Stack
