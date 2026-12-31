module

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.truncated_arrow
public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation.api

public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
import all HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
import all HodgeAtoms.Nodes.Concepts.split_pair_relative_derivation
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.derivation_arrow
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_aug_univ

public section

open CategoryTheory PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The first arrow of the truncated correction is determined by applying
the augmented differential of the first section to the second section. -/
theorem cotangentCochainWithSplitCorrection_truncated_arrow
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B R : Sheaf J CommRingCat.{w}} (a : A ⟶ B) (i j : B ⟶ R) (r : R ⟶ B)
    (hi : i ≫ r = 𝟙 B) (hj : j ≫ r = 𝟙 B) (ha : a ≫ i = a ≫ j)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] :
    let h := congrArg (fun k : B ⟶ B => k.hom) hi
    let P := Over.mk (Under.homMk r.hom h : Under.mk i.hom ⟶ Under.mk (𝟙 B.obj))
    let N := PresheafCotangent.augmentedModule P
    let M := (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj N
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app N
    let T := ((cotangentCochainWithSplitCorrection a i j r hi hj ha).truncLE 1).truncGE 0
    ∃ (b : T.X 0 ≅ (sheafDifferentialPair a).1) (c : T.X 1 ≅ M)
      (m : (sheafDifferentialPair a).1 ⟶ M),
      T.d 0 1 ≫ c.hom = b.hom ≫ m ∧ ∀ (X : Cᵒᵖ) (x : B.obj.obj X),
        m.val.app X ((sheafDifferentialPair a).2.d x) =
          η.app X (PresheafCotangent.generator P X (j.hom.app X x)) := by
  intro h P N M η T
  have aux (δ : Derivation' M.val a.hom)
      (hδ : ∀ (X : Cᵒᵖ) (x : B.obj.obj X),
        δ.d x = η.app X (PresheafCotangent.generator P X (j.hom.app X x))) :
      let L := ((CochainComplex.mappingCocone
        (cotangentCochainMapOfDerivation a δ)).truncLE 1).truncGE 0
      ∃ (b : L.X 0 ≅ (sheafDifferentialPair a).1) (c : L.X 1 ≅ M)
        (m : (sheafDifferentialPair a).1 ⟶ M),
        L.d 0 1 ≫ c.hom = b.hom ≫ m ∧ ∀ (X : Cᵒᵖ) (x : B.obj.obj X),
          m.val.app X ((sheafDifferentialPair a).2.d x) =
            η.app X (PresheafCotangent.generator P X (j.hom.app X x)) := by
    obtain ⟨b, c, hbc⟩ := cotangentCochainMapOfDerivation_truncated_arrow a δ
    let E := (sheafDifferentialPair_universal a M).2 δ
    refine ⟨b, c, E.choose, hbc, fun X x => ?_⟩
    exact (congrArg (fun t => t.d x) E.choose_spec).trans (hδ X x)
  unfold T cotangentCochainWithSplitCorrection
  dsimp only
  apply aux
  intro X x
  rfl

end HodgeAtoms.Stack
