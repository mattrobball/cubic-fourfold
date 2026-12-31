module

public meta import HodgeAtoms.Blueprint.Attr
import StacksFrontier.Cotangent.Spaces.ModelCotangentHomologyCoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleSmallModelRingedTopos
public import StacksFrontier.Cotangent.Spaces.ModelCotangentAffineSections

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The model cotangent homology of a scheme-space map to an affine scheme space is
quasi-coherent on its site, by
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modelCotangentHomology`
(Stacks Tags 08VG, 08SX, Descent 03DX). This file is separate because
`ModelCotangentHomologyCoherent` cannot be imported together with the TauCeti
strong-transformation imports of the parent file (duplicate declaration). -/
@[blueprint "relative_dm_cotangent_affine_site_space.model_qcoh"]
theorem relativeDmCotangent_modelHomology_isQuasicoherentOnSite_space
    {V W : Scheme.{u}} (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSV : Bsite.Contains V)
    (hSW : Bsite.Contains W) (tW : W ⟶ V)
    (hT : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite V hSV).obj
      (Stacks.AlgebraicGeometry.siteObject Bsite V hSV hSV (𝟙 V)))) (i : ℤ) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv Bsite V hSV
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite V hSV hSW tW))).inverse.obj
      ((Stacks.AlgebraicGeometry.Space.modelRingedToposHom
        ((Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk tW)
          (by exact congrArg ObjectProperty.homMk (Category.comp_id tW)))) :
          Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite V hSV hSW tW) ⟶
            Stacks.AlgebraicGeometry.schemeSpace
              (Stacks.AlgebraicGeometry.siteObject Bsite V hSV hSV (𝟙 V)))).cotangentComplex.homology i)))) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modelCotangentHomology
    ((Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk tW)
      (by exact congrArg ObjectProperty.homMk (Category.comp_id tW)))) :
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject Bsite V hSV hSW tW) ⟶
        Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite V hSV hSV (𝟙 V))) hT i

end HodgeAtoms.Stack
