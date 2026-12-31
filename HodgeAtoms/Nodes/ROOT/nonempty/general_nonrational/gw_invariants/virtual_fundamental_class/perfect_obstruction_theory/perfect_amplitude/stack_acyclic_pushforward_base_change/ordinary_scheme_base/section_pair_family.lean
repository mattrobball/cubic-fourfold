module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_pairs

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A section pair over the charts of the top opens extends to a natural family of section pairs
over all opens, when the maps of spaces of the family are given and compatible. -/
theorem exists_natural_sectionPairs
    {X X' : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {Z Z' : Scheme.{u}} (m : Z' ⟶ Z)
    (FF : Z.Opens ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (GG : Z'.Opens ⥤ AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (top : (sectionPairPresheaf p (FF.obj ⊤) hX hX').obj (op (GG.obj (m ⁻¹ᵁ ⊤))))
    (s : ∀ O : Z.Opens, (GG.obj (m ⁻¹ᵁ O)).V ⟶ (FF.obj O).V)
    (hs : ∀ O : Z.Opens, s O ≫ (FF.map (homOfLE (le_top : O ≤ ⊤))).φ =
      (GG.map ((TopologicalSpace.Opens.map m.base).map (homOfLE (le_top : O ≤ ⊤)))).φ ≫ top.1)
    (hsn : ∀ {O' O : Z.Opens} (i : O' ⟶ O),
      (GG.map ((TopologicalSpace.Opens.map m.base).map i)).φ ≫ s O = s O' ≫ (FF.map i).φ) :
    ∃ t : ∀ O : Z.Opens, (sectionPairPresheaf p (FF.obj O) hX hX').obj (op (GG.obj (m ⁻¹ᵁ O))),
      (∀ O, (t O).1 = s O) ∧
      ∀ {O' O : Z.Opens} (i : O' ⟶ O),
        (sectionPairPresheaf p (FF.obj O) hX hX').map
            (GG.map ((TopologicalSpace.Opens.map m.base).map i)).op (t O) =
          ((sectionPairFunctor p hX hX').map (FF.map i)).hom.app (op (GG.obj (m ⁻¹ᵁ O')))
            (t O') := by
  let res : ∀ O : Z.Opens, (sectionPairPresheaf p (FF.obj ⊤) hX hX').obj (op (GG.obj (m ⁻¹ᵁ O))) :=
    fun O => (sectionPairPresheaf p (FF.obj ⊤) hX hX').map
      (GG.map ((TopologicalSpace.Opens.map m.base).map (homOfLE (le_top : O ≤ ⊤)))).op top
  have hres : ∀ O, s O ≫ (FF.map (homOfLE (le_top : O ≤ ⊤))).φ = (res O).1 := fun O =>
    (hs O).trans (sectionPairPresheaf_map_fst (g := p) (hX := hX) (hX' := hX')
      (V := FF.obj ⊤) _ _).symm
  choose t ht huniq using fun O => sectionPair_uniqueLift (f := p) (hX := hX') (hS := hX)
    (FF.map (homOfLE (le_top : O ≤ ⊤))) (GG.obj (m ⁻¹ᵁ O)) (res O) (s O) (hres O)
  refine ⟨t, fun O => (ht O).1, fun {O' O} i => ?_⟩
  obtain ⟨w, -, hw⟩ := sectionPair_uniqueLift (f := p) (hX := hX') (hS := hX)
    (FF.map (homOfLE (le_top : O ≤ ⊤))) (GG.obj (m ⁻¹ᵁ O')) (res O')
    ((GG.map ((TopologicalSpace.Opens.map m.base).map i)).φ ≫ s O) (by
      rw [hsn, Category.assoc, ← hres]
      congr 1
      have h : FF.map i ≫ FF.map (homOfLE (le_top : O ≤ ⊤)) =
          FF.map (homOfLE (le_top : O' ≤ ⊤)) := by
        rw [← FF.map_comp]
        exact congrArg FF.map (Subsingleton.elim _ _)
      exact congrArg EtaleSiteHom.φ h)
  refine (hw _ ⟨?_, ?_⟩).trans (hw _ ⟨?_, ?_⟩).symm
  · rw [sectionPairPresheaf_map_fst, (ht O).1]
  · have h1 := ((sectionPairFunctor p hX hX').map (FF.map (homOfLE (le_top : O ≤ ⊤)))).hom
    have nat := ConcreteCategory.congr_hom
      (((sectionPairFunctor p hX hX').map (FF.map (homOfLE (le_top : O ≤ ⊤)))).hom.naturality
        (GG.map ((TopologicalSpace.Opens.map m.base).map i)).op) (t O)
    refine nat.trans ?_
    refine (congrArg ((sectionPairPresheaf p (FF.obj ⊤) hX hX').map
      (GG.map ((TopologicalSpace.Opens.map m.base).map i)).op) (ht O).2).trans ?_
    have hc : (GG.map ((TopologicalSpace.Opens.map m.base).map i)) ≫
        (GG.map ((TopologicalSpace.Opens.map m.base).map (homOfLE (le_top : O ≤ ⊤)))) =
        GG.map ((TopologicalSpace.Opens.map m.base).map (homOfLE (le_top : O' ≤ ⊤))) := by
      rw [← GG.map_comp]
      exact congrArg GG.map (Subsingleton.elim _ _)
    change (sectionPairPresheaf p (FF.obj ⊤) hX hX').map _ ((sectionPairPresheaf p
      (FF.obj ⊤) hX hX').map _ top) = (sectionPairPresheaf p (FF.obj ⊤) hX hX').map _ top
    rw [← hc, op_comp, Functor.map_comp]
    rfl
  · rw [sectionPairFunctor_map_fst, (ht O').1, hsn]
  · have hc : FF.map i ≫ FF.map (homOfLE (le_top : O ≤ ⊤)) =
        FF.map (homOfLE (le_top : O' ≤ ⊤)) := by
      rw [← FF.map_comp]
      exact congrArg FF.map (Subsingleton.elim _ _)
    refine Eq.trans ?_ (ht O').2
    rw [← hc, Functor.map_comp]
    rfl

end HodgeAtoms.Stack
