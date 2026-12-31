module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_coker_pull
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_generators
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_degree_derivation
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_ringed_arrow
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_square
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.cech_arrow.api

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
/-- The two-term correction arrow is the diagonal pullback of the
differential induced by the second projection, on generators. -/
theorem cechCotangentCochainSplit_truncated_differential
    {W U S : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ S) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (Tot U)))] :
    let g := Ringed p₂
    let M := (sheafDifferentialPair (Ringed t).structureMap).1
    let N := (sheafDifferentialPair (Ringed p₁).structureMap).1
    let L := modulePullback (Tot U) (Tot W) g
    let D := modulePullback (Tot W) (Tot U) (Ringed d)
    let T := ((cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht).truncLE 1).truncGE 0
    ∃ (f : L.obj M ⟶ N) (i : T.X 0 ≅ D.obj (L.obj M)) (j : T.X 1 ≅ D.obj N),
      T.d 0 1 ≫ j.hom = i.hom ≫ D.map f ∧
      ∀ (V : SimplicialSpaceEtaleSite U) (Z : SimplicialSpaceEtaleSite W)
        (a : (g.geometric.L.obj ((presheafToSheaf (Top U) (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op Z)) (b : (Tot U).obj.obj (op V)),
        f.val.app (op Z) (modulePullbackPointValue g M a
          ((sheafDifferentialPair (Ringed t).structureMap).2.d b)) =
        (sheafDifferentialPair (Ringed p₁).structureMap).2.d
          (cotangentPulledBackRingSections g.geometric g.structureMap a b) := by
  rw [cechCotangentCochainSplit_eq]
  let P := cechRingedSplitPair t p₁ p₂ d hd₁ hd₂ ht
  obtain ⟨e, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso t p₂ t p₁ ht.symm
  obtain ⟨f, hf⟩ := ringedToposCotangentDifferential_pointValue (Ringed t) (Ringed p₁) (Ringed p₂) e
  obtain ⟨i, j, hij⟩ := ringedSplitPair_truncated_differential (Ringed p₁) (Ringed p₂)
    (Ringed d) P.choose P.choose_spec.choose (Ringed t).structureMap
    P.choose_spec.choose_spec.2.2 f hf
  exact ⟨f, i, j, hij, hf⟩

end HodgeAtoms.Stack
