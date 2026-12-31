module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
public import StacksFrontier.Homology.DerivedCategory.Bridge.Pullback
public import StacksFrontier.Homology.DerivedCategory.ModelComparisonBaseChange
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionUnconditional
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.BaseChangeMapUnderived

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

namespace HodgeAtoms

local instance pullbackHasLeftDerived
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

-- The comparison of the standard and locally small derived categories, as a functor.
set_option quotPrecheck false in
local notation "G[" X "]" =>
  (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor

/-- The derived pullback functors on Hodge atoms schemes at the standard model and at
the locally small model are intertwined by the comparison of the derived categories. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso"]
noncomputable def stdPullbackModelIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    L[f] ⋙ G[X] ≅ G[Y] ⋙ Stacks.Duality.derivedPullback f :=
  Functor.isoWhiskerRight (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f) G[X] ≪≫
    Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom

/-- The inverse model comparison of derived pullbacks is compatible with composition. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_inv_comp"]
theorem stdPullbackModelIso_inv_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : @DerivedCategory Z.Modules _ _ (HasDerivedCategory.standard _)) :
    (Stacks.Duality.derivedPullback f).map
        ((stdPullbackModelIso g).inv.app K) ≫
      (stdPullbackModelIso f).inv.app (L[g].obj K) =
    (Stacks.Duality.derivedPullbackCompIso f g).hom.app (G[Z].obj K) ≫
      (stdPullbackModelIso (f ≫ g)).inv.app K ≫
      G[X].map ((Scheme.Modules.derivedPullbackComp f g).inv.app K) := by
  let Bstd : {A B : Scheme.{u}} → (A ⟶ B) →
      DerivedCategory B.Modules ⥤ DerivedCategory A.Modules :=
    fun h => Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom h))
  let Cstd := Stacks.Cohomology.DerivedBaseChange.derivedPullbackCompIsoS
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))
  have hHinv :
      Cstd.inv.app K ≫
          (Bstd f).map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K) ≫
            (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K) =
        (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K ≫
          (Scheme.Modules.derivedPullbackComp f g).inv.app K := by
    let eL : L[g] ⋙ L[f] ≅ Bstd (f ≫ g) :=
      (Functor.isoWhiskerLeft (L[g]) (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f) ≪≫
        Functor.isoWhiskerRight (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g) (Bstd f)) ≪≫
        Cstd
    let eR : L[g] ⋙ L[f] ≅ Bstd (f ≫ g) :=
      (Scheme.Modules.derivedPullbackComp f g) ≪≫
        HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)
    have he : eL = eR := Iso.ext (by exact HodgeAtoms.schemeDerivedPullbackIsoRingedSpace_comp f g)
    have hinv : eL.inv.app K = eR.inv.app K := by rw [he]
    simpa [eL, eR, Cstd, Bstd, Iso.trans_inv, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app] using hinv
  have hD := Stacks.StacksDraft.DerivedModel.derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso
    (f.toLRSHom.toShHom) (g.toLRSHom.toShHom) K
  -- Naturality of the derived pullback model comparison for `f`.
  have hnat :
      (Stacks.Duality.derivedPullback f).map
          (G[Y].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K)) ≫
        (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
          (L[g].obj K) =
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
          ((Bstd g).obj K) ≫
        G[X].map ((Bstd f).map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K)) :=
    (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.naturality
      ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K)
  -- Expand the inverse of `stdPullbackModelIso`.
  have hSg : (stdPullbackModelIso g).inv.app K =
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K ≫
        G[Y].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K) := by
    simp [stdPullbackModelIso]
  have hSf : (stdPullbackModelIso f).inv.app (L[g].obj K) =
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
          (L[g].obj K) ≫
        G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K)) := by
    simp [stdPullbackModelIso]
  have hSfg : (stdPullbackModelIso (f ≫ g)).inv.app K =
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso (f ≫ g).toLRSHom.toShHom).inv.app K ≫
        G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K) := by
    simp [stdPullbackModelIso]
  rw [hSg, hSf, hSfg]
  simp only [Functor.map_comp]
  calc
    ((Stacks.Duality.derivedPullback f).map
          ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
        (Stacks.Duality.derivedPullback f).map
          (G[Y].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K))) ≫
        ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
            (L[g].obj K) ≫
          G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K)))
        = (Stacks.Duality.derivedPullback f).map
            ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
          ((Stacks.Duality.derivedPullback f).map
              (G[Y].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K)) ≫
            (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
              (L[g].obj K)) ≫
          G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K)) := by
      simp only [Category.assoc]
    _ = (Stacks.Duality.derivedPullback f).map
            ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
          (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
              ((Bstd g).obj K) ≫
          G[X].map ((Bstd f).map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K)) ≫
          G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K)) := by
      rw [hnat]; simp only [Category.assoc]
    _ = (Stacks.Duality.derivedPullback f).map
            ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
          (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
              ((Bstd g).obj K) ≫
          G[X].map ((Bstd f).map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K) ≫
            (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K)) := by
      rw [← Functor.map_comp]
    _ = (Stacks.Duality.derivedPullback f).map
            ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
          (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
              ((Bstd g).obj K) ≫
          G[X].map (Cstd.hom.app K) ≫
          G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K ≫
            (Scheme.Modules.derivedPullbackComp f g).inv.app K) := by
      have hid : Cstd.hom.app K ≫ Cstd.inv.app K = 𝟙 _ := Iso.hom_inv_id_app _ _
      have hstep : (Bstd f).map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K) ≫
            (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K) =
          Cstd.hom.app K ≫ Cstd.inv.app K ≫
            ((Bstd f).map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace g).inv.app K) ≫
              (HodgeAtoms.schemeDerivedPullbackIsoRingedSpace f).inv.app (L[g].obj K)) := by
        rw [← Category.assoc, hid, Category.id_comp]
      rw [hstep, hHinv, Functor.map_comp]
    _ = (Stacks.Duality.derivedPullbackCompIso f g).hom.app (G[Z].obj K) ≫
          (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso (f ≫ g).toLRSHom.toShHom).inv.app K ≫
          G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K) ≫
          G[X].map ((Scheme.Modules.derivedPullbackComp f g).inv.app K) := by
      rw [Functor.map_comp]
      have hD' : (Stacks.Duality.derivedPullback f).map
              ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
            (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
                ((Bstd g).obj K) ≫
            G[X].map (Cstd.hom.app K) =
          (Stacks.Duality.derivedPullbackCompIso f g).hom.app (G[Z].obj K) ≫
            (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso (f ≫ g).toLRSHom.toShHom).inv.app K :=
        hD.symm
      calc
        (Stacks.Duality.derivedPullback f).map
              ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
            (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
                ((Bstd g).obj K) ≫
            G[X].map (Cstd.hom.app K) ≫
            G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K) ≫
            G[X].map ((Scheme.Modules.derivedPullbackComp f g).inv.app K)
          = ((Stacks.Duality.derivedPullback f).map
                ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso g.toLRSHom.toShHom).inv.app K) ≫
              ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
                  ((Bstd g).obj K) ≫
                G[X].map (Cstd.hom.app K))) ≫
            (G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K) ≫
              G[X].map ((Scheme.Modules.derivedPullbackComp f g).inv.app K)) := by
            simp only [Category.assoc]
        _ = ((Stacks.Duality.derivedPullbackCompIso f g).hom.app (G[Z].obj K) ≫
              (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso (f ≫ g).toLRSHom.toShHom).inv.app K) ≫
            (G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K) ≫
              G[X].map ((Scheme.Modules.derivedPullbackComp f g).inv.app K)) := by
            rw [hD']
        _ = (Stacks.Duality.derivedPullbackCompIso f g).hom.app (G[Z].obj K) ≫
              (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso (f ≫ g).toLRSHom.toShHom).inv.app K ≫
              G[X].map ((HodgeAtoms.schemeDerivedPullbackIsoRingedSpace (f ≫ g)).inv.app K) ≫
              G[X].map ((Scheme.Modules.derivedPullbackComp f g).inv.app K) := by
            simp only [Category.assoc]
    _ = _ := by
      simp only [Category.assoc]

end HodgeAtoms

end
