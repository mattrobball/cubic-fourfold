module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import StacksFrontier.AlgebraicGeometry.Descent.SeparatedQuasiFiniteSchemeDescent
import StacksFrontier.AlgebraicGeometry.Descent.DescentDataSheaves
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical
import StacksFrontier.AlgebraicGeometry.Stacks.RelocalizedSectionsFibre
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- General bridge: an fppf sheaf over `h_S` with, along an fppf covering family of `S`,
local pullback representations by separated, locally quasi-finite, locally finite-type
scheme maps is represented by a scheme over `S`. -/
theorem existsOverIsoOfFppfLocalRepSeparated
    {S : Scheme.{u}} {W : SchemePresheaf.{u}} (π : W ⟶ yoneda.obj S)
    (hW : Presheaf.IsSheaf Scheme.fppfTopology W)
    {ι : Type u} {X : ι → Scheme.{u}} (f : (i : ι) → X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.fppfPrecoverage S)
    (hLocal : ∀ i, ∃ (V : Scheme.{u}) (b : V ⟶ X i) (c : yoneda.obj V ⟶ W),
      IsSeparated b ∧ LocallyQuasiFinite b ∧ LocallyOfFiniteType b ∧
        IsPullback c (yoneda.map b) π (yoneda.map (f i))) :
    ∃ Z : Over S, Nonempty ((Over.post yoneda).obj Z ≅ Over.mk π) := by
  classical
  have hfCov : Sieve.ofArrows X f ∈ Scheme.fppfTopology S :=
    Scheme.fppfPrecoverage.generate_mem_toGrothendieck hf
  let J := Scheme.fppfTopology
  let Bo := Over.mk π
  let E := overYonedaEquivPresheafOver S
  let P := E.functor.obj Bo
  have hP : Presheaf.IsSheaf (J.over S) P :=
    (Over.isSheaf_fppfTopology_overYonedaEquivPresheafOver_iff Bo).2 hW
  have hRep' (i : ι) : ∃ L : Stacks.AlgebraicGeometry.DescentData.LocalRep f P i,
      IsSeparated L.obj.hom ∧ LocallyQuasiFinite L.obj.hom ∧
        LocallyOfFiniteType L.obj.hom := by
    obtain ⟨V, b, c, hsep, hqf, hft, hpb⟩ := hLocal i
    let Y := Over.mk (f i)
    let Z := (Over.map (f i)).obj (Over.mk b)
    let y := (Over.post yoneda).obj Y
    let z := (Over.post yoneda).obj Z
    let v : Z ⟶ Y := Over.homMk b rfl
    let yl : z ⟶ y := (Over.post yoneda).map v
    let yr : z ⟶ Bo := Over.homMk c (by exact hpb.w)
    let fan := Stacks.AlgebraicGeometry.Stack.overBinaryFanIsLimit π y z yl yr hpb
    let isoOver : z ≅ y ⨯ Bo := fan.conePointUniqueUpToIso (limit.isLimit (pair y Bo))
    let eY := (overYonedaEquivPresheafOverYonedaIso S).app Y
    let eZ := (overYonedaEquivPresheafOverYonedaIso S).app Z
    let eProd : yoneda.obj Z ≅ yoneda.obj Y ⨯ P :=
      eZ.symm ≪≫ E.functor.mapIso isoOver ≪≫ PreservesLimitPair.iso E.functor y Bo ≪≫
        prod.mapIso eY (Iso.refl _)
    let eRep := eProd ≪≫ FunctorToTypes.binaryProductIso _ _
    refine ⟨{ obj := Over.mk b
              rep := (Functor.RepresentableBy.yoneda Z).ofIso eRep
              rep_fst := ?_ }, hsep, hqf, hft⟩
    have hi : isoOver.hom ≫ prod.fst = yl :=
      fan.conePointUniqueUpToIso_hom_comp (limit.isLimit (pair y Bo)) ⟨WalkingPair.left⟩
    have hn : E.functor.map yl ≫ eY.hom = eZ.hom ≫ yoneda.map v :=
      (overYonedaEquivPresheafOverYonedaIso S).hom.naturality v
    have he : eProd.hom ≫ prod.fst = yoneda.map v := by
      simp only [eProd, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
        prod.mapIso_hom, prod.map_fst, PreservesLimitPair.iso_hom, prodComparison_fst_assoc,
        ← E.functor.map_comp_assoc, hi, hn, Iso.inv_hom_id_assoc]
    change (eRep.hom.app (op Z) (𝟙 Z)).1 = _
    change ((eProd.hom ≫ prod.fst).app (op Z) (𝟙 Z)) = _
    rw [he]
    change 𝟙 Z ≫ v = v
    exact Category.id_comp _
  choose L hsep hqf hft using hRep'
  let D := Stacks.AlgebraicGeometry.DescentData.descentDatum L
  have hEff : D.IsFamilyEffective :=
    Stacks.AlgebraicGeometry.DescentData.isFamilyEffective_of_forall_isSeparated_of_locallyQuasiFinite f hf D
      (fun i => hsep i) (fun i => hqf i) (fun i => hft i)
  have hpR := (Stacks.AlgebraicGeometry.DescentData.isRepresentable_sheafEquivalence_functor_iff hfCov D).2 hEff
  obtain ⟨Z, ⟨r⟩⟩ := hpR.has_representation
  let r' := r.ofIso (Stacks.AlgebraicGeometry.DescentData.presheafIso L hfCov ((isSheaf_iff_isSheaf_of_type _ _).1 hP)).symm
  let e : (Over.post yoneda).obj Z ≅ Bo :=
    E.fullyFaithfulFunctor.preimageIso ((overYonedaEquivPresheafOverYonedaIso S).app Z ≪≫ r'.toIso)
  exact ⟨Z, ⟨e⟩⟩

end HodgeAtoms.Stack
