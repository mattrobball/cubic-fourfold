module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.rightDerivedPushforwardUnit_comp

import StacksFrontier.Homology.DerivedIndexing.CompositeUnitSingle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward derivedPushforwardCompIso derivedAdjunction)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n


set_option quotPrecheck false in
local notation "η[" f ", " M "]" =>
  ((DerivedCategory.Q (C := Scheme.Modules _)).map
    (((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
      (ComplexShape.up ℤ) (-1 : ℤ)).app M).inv) ≫
    (Scheme.Modules.rightDerivedPushforwardUnit f).app
      ((CochainComplex.singleFunctor (Scheme.Modules _) (-1 : ℤ)).obj M))

/-- Compare direct images of a single module across a composite and a coefficient map. -/
theorem singlePushforwardUnit_pair {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (w : f ≫ g = h) {N : Y.Modules} {M : X.Modules}
    (a : N ⟶ (pushforward f).obj M) :
    (D[Z, -1]).map ((pushforward g).map a ≫ (Scheme.Modules.pushforwardComp f g).hom.app M ≫
      (Scheme.Modules.pushforwardCongr w).hom.app M) ≫ η[h, M] =
    η[g, N] ≫ R[g].map ((D[Y, -1]).map a ≫ η[f, M]) ≫
      (derivedPushforwardCompIso h f g w).inv.app _ := by
  subst h
  let SX : X.Modules ⥤ CochainComplex X.Modules ℤ :=
    CochainComplex.singleFunctor (Scheme.Modules X) (-1 : ℤ)
  let SY : Y.Modules ⥤ CochainComplex Y.Modules ℤ :=
    CochainComplex.singleFunctor (Scheme.Modules Y) (-1 : ℤ)
  let SZ : Z.Modules ⥤ CochainComplex Z.Modules ℤ :=
    CochainComplex.singleFunctor (Scheme.Modules Z) (-1 : ℤ)
  let KX : CochainComplex X.Modules ℤ := SX.obj M
  let Fc := (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)
  let Gc := (Scheme.Modules.pushforward g).mapHomologicalComplex (ComplexShape.up ℤ)
  let Ih := (HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pushforward (f ≫ g)) (ComplexShape.up ℤ) (-1 : ℤ)).inv.app M
  let IgN := (HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pushforward g) (ComplexShape.up ℤ) (-1 : ℤ)).inv.app N
  let IgP := (HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pushforward g) (ComplexShape.up ℤ) (-1 : ℤ)).inv.app
      ((Scheme.Modules.pushforward f).obj M)
  let IfM := (HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pushforward f) (ComplexShape.up ℤ) (-1 : ℤ)).inv.app M
  let Icomp := (HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g)
    (ComplexShape.up ℤ) (-1 : ℤ)).inv.app M
  let compInv := (CategoryTheory.Functor.mapHomologicalComplexCompIso
    (Scheme.Modules.pushforwardComp f g) (ComplexShape.up ℤ)).inv.app KX
  let βgN := (Scheme.Modules.rightDerivedPushforwardUnit g).app (SY.obj N)
  let βgP := (Scheme.Modules.rightDerivedPushforwardUnit g).app (Fc.obj KX)
  let βfX := (Scheme.Modules.rightDerivedPushforwardUnit f).app KX
  let compIsoInv := (Scheme.Modules.derivedPushforwardCompIso (f ≫ g) f g rfl).inv.app
    ((D[X, -1]).obj M)
  let C : (D[Z, -1]).obj ((Scheme.Modules.pushforward g).obj N) ⟶
      R[f ≫ g].obj ((D[X, -1]).obj M) :=
    DerivedCategory.Q.map (IgN ≫ Gc.map (SY.map a ≫ IfM)) ≫
      βgP ≫ R[g].map βfX ≫ compIsoInv

  have hcongr_hom :
      (Scheme.Modules.pushforwardCongr (rfl : f ≫ g = f ≫ g)).hom.app M =
        𝟙 ((Scheme.Modules.pushforward (f ≫ g)).obj M) := by
    apply Scheme.Modules.hom_ext
    intro U
    rw [Scheme.Modules.pushforwardCongr_hom_app_app, CategoryTheory.eqToHom_op,
      CategoryTheory.eqToHom_refl]
    simp only [CategoryTheory.Functor.map_id]
    change 𝟙 Γ(M, (TopologicalSpace.Opens.map (f ≫ g).base).obj U) =
      Scheme.Modules.Hom.app (𝟙 ((Scheme.Modules.pushforward (f ≫ g)).obj M)) U
    exact (Scheme.Modules.Hom.id_app ((Scheme.Modules.pushforward (f ≫ g)).obj M)).symm

  have hcongr_inv :
      (CategoryTheory.NatIso.mapHomologicalComplex
        (Scheme.Modules.pushforwardCongr (rfl : f ≫ g = f ≫ g))
        (ComplexShape.up ℤ)).inv.app KX = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro n
    rw [CategoryTheory.NatIso.mapHomologicalComplex_inv_app_f]
    apply Scheme.Modules.hom_ext
    intro U
    simp only [Scheme.Modules.pushforward_obj_obj]
    rw [Scheme.Modules.pushforwardCongr_inv_app_app, HomologicalComplex.id_f,
      CategoryTheory.eqToHom_op, CategoryTheory.eqToHom_refl]
    simp only [CategoryTheory.Functor.map_id]
    change 𝟙 Γ(KX.X n, (TopologicalSpace.Opens.map (f ≫ g).base).obj U) =
      Scheme.Modules.Hom.app (𝟙 ((Scheme.Modules.pushforward (f ≫ g)).obj (KX.X n))) U
    exact (Scheme.Modules.Hom.id_app ((Scheme.Modules.pushforward (f ≫ g)).obj (KX.X n))).symm

  have hcomplex :
      SZ.map ((Scheme.Modules.pushforward g).map a ≫
          (Scheme.Modules.pushforwardComp f g).hom.app M) ≫
        ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pushforward (f ≫ g))
            (ComplexShape.up ℤ) (-1 : ℤ)).app M).inv ≫
        (CategoryTheory.Functor.mapHomologicalComplexCompIso
            (Scheme.Modules.pushforwardComp f g) (ComplexShape.up ℤ)).inv.app KX =
      ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pushforward g)
          (ComplexShape.up ℤ) (-1 : ℤ)).app N).inv ≫
        Gc.map (SY.map a ≫
          ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pushforward f)
            (ComplexShape.up ℤ) (-1 : ℤ)).app M).inv) := by
    change SZ.map ((Scheme.Modules.pushforward g).map a ≫
        (Scheme.Modules.pushforwardComp f g).hom.app M) ≫ Ih ≫ compInv =
      IgN ≫ Gc.map (SY.map a ≫ IfM)
    have hcompInv : compInv =
        (CategoryTheory.NatTrans.mapHomologicalComplex
          (Scheme.Modules.pushforwardComp f g).inv (ComplexShape.up ℤ)).app KX := rfl
    have hnat := Stacks.DerivedIndexing.singleMapHomologicalComplex_inv_app_natTrans
      (Scheme.Modules.pushforwardComp f g).inv (-1 : ℤ) M
    have hn : Ih ≫ (CategoryTheory.NatTrans.mapHomologicalComplex
          (Scheme.Modules.pushforwardComp f g).inv (ComplexShape.up ℤ)).app KX =
        SZ.map ((Scheme.Modules.pushforwardComp f g).inv.app M) ≫ Icomp := by
      simpa [Ih, KX, Icomp, SX, SY, SZ] using hnat
    have hc : Icomp = IgP ≫ Gc.map IfM := by
      simpa [Icomp, IgP, IfM, Gc] using
        (Stacks.DerivedIndexing.singleMapHomologicalComplex_inv_app_comp
          (Scheme.Modules.pushforward f) (Scheme.Modules.pushforward g) (-1 : ℤ) M)
    have hnat_g := ((HomologicalComplex.singleMapHomologicalComplex
      (Scheme.Modules.pushforward g) (ComplexShape.up ℤ) (-1 : ℤ)).inv).naturality a
    have hnat_g' :
        SZ.map ((Scheme.Modules.pushforward g).map a) ≫ IgP =
          IgN ≫ Gc.map (SY.map a) := by
      simpa [SZ, SY, IgN, IgP, Gc] using hnat_g
    have hcancel :
        SZ.map ((Scheme.Modules.pushforwardComp f g).hom.app M) ≫
          SZ.map ((Scheme.Modules.pushforwardComp f g).inv.app M) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp,
        CategoryTheory.Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    calc
      SZ.map ((Scheme.Modules.pushforward g).map a ≫
          (Scheme.Modules.pushforwardComp f g).hom.app M) ≫ Ih ≫ compInv
        = SZ.map ((Scheme.Modules.pushforward g).map a) ≫
            SZ.map ((Scheme.Modules.pushforwardComp f g).hom.app M) ≫
            (Ih ≫ (CategoryTheory.NatTrans.mapHomologicalComplex
              (Scheme.Modules.pushforwardComp f g).inv (ComplexShape.up ℤ)).app KX) := by
          rw [CategoryTheory.Functor.map_comp, hcompInv]
          simp only [Category.assoc]
      _ = SZ.map ((Scheme.Modules.pushforward g).map a) ≫
            SZ.map ((Scheme.Modules.pushforwardComp f g).hom.app M) ≫
            (SZ.map ((Scheme.Modules.pushforwardComp f g).inv.app M) ≫ Icomp) := by
          rw [hn]
      _ = SZ.map ((Scheme.Modules.pushforward g).map a) ≫
            (SZ.map ((Scheme.Modules.pushforwardComp f g).hom.app M) ≫
              SZ.map ((Scheme.Modules.pushforwardComp f g).inv.app M)) ≫ Icomp := by
          simp only [Category.assoc]
      _ = SZ.map ((Scheme.Modules.pushforward g).map a) ≫ Icomp := by
          rw [show SZ.map ((Scheme.Modules.pushforwardComp f g).hom.app M) ≫
            SZ.map ((Scheme.Modules.pushforwardComp f g).inv.app M) = 𝟙 _ from hcancel]
          exact congrArg
            (fun u => SZ.map ((Scheme.Modules.pushforward g).map a) ≫ u)
            (Category.id_comp Icomp)
      _ = SZ.map ((Scheme.Modules.pushforward g).map a) ≫ (IgP ≫ Gc.map IfM) := by
          rw [hc]
      _ = (SZ.map ((Scheme.Modules.pushforward g).map a) ≫ IgP) ≫ Gc.map IfM := by
          simp only [Category.assoc]
      _ = (IgN ≫ Gc.map (SY.map a)) ≫ Gc.map IfM := by
          rw [hnat_g']
      _ = IgN ≫ Gc.map (SY.map a ≫ IfM) := by
          rw [Category.assoc, ← CategoryTheory.Functor.map_comp]

  have hL : (D[Z, -1]).map ((Scheme.Modules.pushforward g).map a ≫
        (Scheme.Modules.pushforwardComp f g).hom.app M ≫
        (Scheme.Modules.pushforwardCongr (rfl : f ≫ g = f ≫ g)).hom.app M) ≫
      η[f ≫ g, M] = C := by
    rw [hcongr_hom, Category.comp_id]
    rw [rightDerivedPushforwardUnit_comp f g (f ≫ g) rfl KX]
    rw [hcongr_inv]
    simp only [Category.id_comp]
    have hDZ : (D[Z, -1]).map ((Scheme.Modules.pushforward g).map a ≫
          (Scheme.Modules.pushforwardComp f g).hom.app M) =
        DerivedCategory.Q.map (SZ.map ((Scheme.Modules.pushforward g).map a ≫
          (Scheme.Modules.pushforwardComp f g).hom.app M)) := rfl
    rw [hDZ]
    rw [← Category.assoc, ← Category.assoc]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rw [Category.assoc, hcomplex]
    rfl

  have hηg : η[g, N] = DerivedCategory.Q.map IgN ≫ βgN := rfl
  have hηf : η[f, M] = DerivedCategory.Q.map IfM ≫ βfX := rfl
  have hDY : (D[Y, -1]).map a = DerivedCategory.Q.map (SY.map a) := rfl
  have hR : η[g, N] ≫ R[g].map ((D[Y, -1]).map a ≫ η[f, M]) ≫
      (derivedPushforwardCompIso (f ≫ g) f g rfl).inv.app ((D[X, -1]).obj M) = C := by
    rw [hηg, hηf, hDY]
    have hinner :
        DerivedCategory.Q.map (SY.map a) ≫
          (DerivedCategory.Q.map IfM ≫ βfX) =
        DerivedCategory.Q.map (SY.map a ≫ IfM) ≫ βfX := by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hsplit :
        R[g].map (DerivedCategory.Q.map (SY.map a ≫ IfM) ≫ βfX) =
          R[g].map (DerivedCategory.Q.map (SY.map a ≫ IfM)) ≫ R[g].map βfX :=
      R[g].map_comp _ _
    have hβg :
        DerivedCategory.Q.map (Gc.map (SY.map a ≫ IfM)) ≫ βgP =
          βgN ≫ R[g].map (DerivedCategory.Q.map (SY.map a ≫ IfM)) := by
      simpa only [βgP, βgN, Gc, Fc, KX, SX, SY,
        CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj] using
        (Scheme.Modules.rightDerivedPushforwardUnit g).naturality (SY.map a ≫ IfM)
    calc
      (DerivedCategory.Q.map IgN ≫ βgN) ≫
          R[g].map (DerivedCategory.Q.map (SY.map a) ≫
            (DerivedCategory.Q.map IfM ≫ βfX)) ≫ compIsoInv
        = (DerivedCategory.Q.map IgN ≫ βgN) ≫
            R[g].map (DerivedCategory.Q.map (SY.map a ≫ IfM) ≫ βfX) ≫ compIsoInv := by
          rw [hinner]
      _ = (DerivedCategory.Q.map IgN ≫ βgN) ≫
            (R[g].map (DerivedCategory.Q.map (SY.map a ≫ IfM)) ≫
              R[g].map βfX) ≫ compIsoInv := by
          rw [hsplit]
      _ = (DerivedCategory.Q.map IgN ≫
            (βgN ≫ R[g].map (DerivedCategory.Q.map (SY.map a ≫ IfM)))) ≫
            (R[g].map βfX ≫ compIsoInv) := by
          simp only [Category.assoc]
      _ = (DerivedCategory.Q.map IgN ≫
            (DerivedCategory.Q.map (Gc.map (SY.map a ≫ IfM)) ≫ βgP)) ≫
            (R[g].map βfX ≫ compIsoInv) := by
          rw [← hβg]
      _ = (DerivedCategory.Q.map IgN ≫
            DerivedCategory.Q.map (Gc.map (SY.map a ≫ IfM))) ≫
            βgP ≫ R[g].map βfX ≫ compIsoInv := by
          simp only [Category.assoc]
      _ = DerivedCategory.Q.map (IgN ≫ Gc.map (SY.map a ≫ IfM)) ≫
            βgP ≫ R[g].map βfX ≫ compIsoInv := by
          rw [← CategoryTheory.Functor.map_comp]

  exact hL.trans hR.symm

end HodgeAtoms
