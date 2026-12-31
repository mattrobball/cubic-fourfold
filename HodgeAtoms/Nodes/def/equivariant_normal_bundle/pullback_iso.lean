module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.AlgebraicGeometry.NormalCone.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

universe u

/-- The isomorphism `a^* N ≅ q^* N` of the normal bundle `N = C^∨` of an equivariant closed
immersion with finite locally free conormal sheaf `C`: it is the inverse transpose of the
isomorphism `a^* C ≅ q^* C`, read through the identification of the pullback of a dual with the
dual of the pullback. -/
@[blueprint "equivariant_normal_pullback_iso"]
noncomputable def equivariantNormalPullbackIso {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left ((Scheme.Hom.conormal i.left).obj)) :
    (FiniteLocallyFreeSheaf.pullback (ModObj.smul (M := G) (X := Z)).left).obj
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩) ≅
      (FiniteLocallyFreeSheaf.pullback (snd G Z).left).obj
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i.left).obj, hC⟩) :=
  let C : FiniteLocallyFreeSheaf Z.left := ⟨(Scheme.Hom.conormal i.left).obj, hC⟩
  let a := (ModObj.smul (M := G) (X := Z)).left
  let q := (snd G Z).left
  let e : (FiniteLocallyFreeSheaf.pullback a).obj C ≅
      (FiniteLocallyFreeSheaf.pullback q).obj C :=
    ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a C) ≪≫
      equivariantConormalPullbackIso (G := G) i ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm)
  FiniteLocallyFreeSheaf.pullbackDualIso a C ≪≫
    FiniteLocallyFreeSheaf.dualFunctor.mapIso e.symm.op ≪≫
    (FiniteLocallyFreeSheaf.pullbackDualIso q C).symm

/-- `equivariantNormalPullbackIso` is the dual pullback comparison at the action,
then the functorial dual of the inverse conormal isomorphism, then the inverse
dual pullback comparison at the projection. -/
theorem equivariantNormalPullbackIso_eq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z.left ((Scheme.Hom.conormal i.left).obj)) :
    equivariantNormalPullbackIso (G := G) i hC =
      FiniteLocallyFreeSheaf.pullbackDualIso (ModObj.smul (M := G) (X := Z)).left
          ⟨(Scheme.Hom.conormal i.left).obj, hC⟩ ≪≫
        FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj
              (ModObj.smul (M := G) (X := Z)).left ⟨(Scheme.Hom.conormal i.left).obj, hC⟩) ≪≫
            equivariantConormalPullbackIso (G := G) i ≪≫
            eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (snd G Z).left
              ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).symm)).symm.op ≪≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (snd G Z).left
          ⟨(Scheme.Hom.conormal i.left).obj, hC⟩).symm := by
  simp only [equivariantNormalPullbackIso]

end HodgeAtoms
