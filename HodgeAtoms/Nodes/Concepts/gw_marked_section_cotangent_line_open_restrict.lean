module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
import StacksFrontier.Topology.Sheaves.Modules.Differentials
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms.Nodes.Concepts

/-- For an open immersion `i : U ⟶ C`, the marked-section cotangent line of a section `σ' ≫ i`
factoring through `U` is isomorphic to the marked-section cotangent line of `σ'` for the
restricted curve `i ≫ π : U ⟶ S`. -/
@[blueprint "gw_marked_section_cotangent_line_open_restrict"]
theorem gwMarkedSectionCotangentLine_openRestrictIso
    {S U C : Scheme.{u}} (π : C ⟶ S) (i : U ⟶ C) [IsOpenImmersion i] (σ' : S ⟶ U) :
    Nonempty (gwMarkedSectionCotangentLine.{u} π (σ' ≫ i) ≅
      gwMarkedSectionCotangentLine.{u} (i ≫ π) σ') := by
  let απ : (TopCat.Sheaf.pullback CommRingCat π.base).obj S.sheaf ⟶ C.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base).homEquiv
      S.sheaf C.sheaf).symm ⟨π.c⟩
  let αp : (TopCat.Sheaf.pullback CommRingCat (i ≫ π).base).obj S.sheaf ⟶ U.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (i ≫ π).base).homEquiv
      S.sheaf U.sheaf).symm ⟨(i ≫ π).c⟩
  let Ωπ : C.Modules :=
    (PresheafOfModules.sheafification (𝟙 C.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' απ.hom)
  let Ωp : U.Modules :=
    (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αp.hom)
  have hL : gwMarkedSectionCotangentLine.{u} π (σ' ≫ i) =
      (Scheme.Modules.pullback (σ' ≫ i)).obj Ωπ :=
    gwMarkedSectionCotangentLine_eq π (σ' ≫ i)
  have hR : gwMarkedSectionCotangentLine.{u} (i ≫ π) σ' =
      (Scheme.Modules.pullback σ').obj Ωp :=
    gwMarkedSectionCotangentLine_eq (i ≫ π) σ'
  have hcore : Nonempty ((Ωπ).restrict i ≅ Ωp) := by
    let eπ : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π) ≅ Ωπ :=
      Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
        (Stacks.AlgebraicGeometry.inverseImageStructureMap π)
    let ep : (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ π)) ≅ Ωp :=
      Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
        (Stacks.AlgebraicGeometry.inverseImageStructureMap (i ≫ π))
    let j : (Scheme.Modules.pullback i).obj (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π) ⟶
        Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (i ≫ π) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap i π (i ≫ π) (𝟙 S) (Category.comp_id _).symm
    have : IsIso j :=
      Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_id_base i π (i ≫ π) (Category.comp_id _).symm
    exact ⟨(Scheme.Modules.restrictFunctor i).mapIso eπ.symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback i).app (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials π) ≪≫
      asIso j ≪≫ ep⟩
  obtain ⟨e⟩ := hcore
  exact ⟨CategoryTheory.Iso.mk (eqToHom hL ≫ (Scheme.Modules.pullbackComp σ' i).inv.app Ωπ ≫
    (Scheme.Modules.pullback σ').map ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app Ωπ) ≫
    (Scheme.Modules.pullback σ').map e.hom ≫ eqToHom hR.symm)
    (eqToHom hR ≫ (Scheme.Modules.pullback σ').map e.inv ≫
    (Scheme.Modules.pullback σ').map ((Scheme.Modules.restrictFunctorIsoPullback i).hom.app Ωπ) ≫
    (Scheme.Modules.pullbackComp σ' i).hom.app Ωπ ≫ eqToHom hL.symm)
    (by simp [Category.assoc]) (by simp [Category.assoc])⟩

end HodgeAtoms.Nodes.Concepts
