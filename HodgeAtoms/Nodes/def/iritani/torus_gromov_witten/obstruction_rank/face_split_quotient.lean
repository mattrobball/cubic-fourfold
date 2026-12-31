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
theorem simplicialFace_split_quotient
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
        (SpaceMap (p₂.app k)) (SpaceMap a) (SpaceMap r) (SpaceMap v)) :
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
    let T := ((cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht).truncLE 1).truncGE 0
    IsIso ((cokernel τ).map (T.d 0 1)) := by
  have transport {C A : Type (u+2)} [Category.{u+1} C] [Category.{u+1} A]
      (F : C ⥤ A) {X Y M N : C} (δ : X ⟶ Y) (i : X ≅ M) (j : Y ≅ N)
      (g : M ⟶ N) (h : δ ≫ j.hom = i.hom ≫ g) (hg : IsIso (F.map g)) :
      IsIso (F.map δ) := by
    have hw : δ = (i.hom ≫ g) ≫ j.inv := by
      rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hw, Functor.map_comp, Functor.map_comp]
    exact (isIso_comp_right_iff (F.map i.hom ≫ F.map g) (F.map j.inv)).mpr
      ((isIso_comp_left_iff (F.map i.hom) (F.map g)).mpr hg)
  intro τ T
  obtain ⟨f, i, j', he, hf⟩ :=
    cechCotangentCochainSplit_truncated_differential t p₁ p₂ d hd₁ hd₂ ht
  have hW := simplicialFace_quotient_baseChange t p₁ p₂ φ r j s hj hs hc
    a b c hb hc' hQ v hv f hf
  obtain ⟨e, _⟩ := simplicialFace_cokernel_pullback d φ
  have transfer {C A B : Type (u+2)} [Category.{u+1} C] [Category.{u+1} A] [Category.{u+1} B]
      {F : C ⥤ B} {G : C ⥤ A} {R : A ⥤ B} (e : F ≅ G ⋙ R)
      {X Y : C} (g : X ⟶ Y) (hg : IsIso (G.map g)) : IsIso (F.map g) :=
    (NatIso.isIso_map_iff e g).mpr (Functor.map_isIso R (G.map g))
  have H := transfer e f hW
  exact transport (cokernel τ) (T.d 0 1) i j' _ he H

end HodgeAtoms.Stack
