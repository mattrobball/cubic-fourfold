module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso.api
public import HodgeAtoms.Nodes.def.SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.def.SchemeDerivedPushforwardBaseChange.api
public import HodgeAtoms.Nodes.def.SchemeModuleDerivedAdjunction_public.derivedAdjunction
public import HodgeAtoms.Nodes.def.SchemeModuleRightDerivedPushforward.api
public import StacksFrontier.Homology.PseudoCoherent.BaseChange
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionCommShift
public import StacksFrontier.CategoryTheory.Shift.Mates
public import Mathlib.CategoryTheory.Shift.Adjunction

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPushforwardBaseChange)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
attribute [local instance 3000] Scheme.Modules.rightDerivedPushforward_commShift

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

/-- Compatibility of the shift isomorphisms of total left derived functors with
composition of derived pullback. -/
theorem totalLeftDerivedShiftIso_comp
    {S S' S'' : Scheme.{0}} (g : S' ⟶ S) (h : S'' ⟶ S') (a : ℤ) (X : DerivedCategory S.Modules) :
    let lShift := fun {A B : Scheme.{0}} (u : A ⟶ B) =>
      totalLeftDerivedShiftIso
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback u) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) a
    (Scheme.Modules.derivedPullbackComp h g).inv.app (X⟦a⟧) ≫
        L[h].map ((lShift g).hom.app X) ≫
        (lShift h).hom.app (L[g].obj X) ≫
        (shiftFunctor (DerivedCategory S''.Modules) a).map
          ((Scheme.Modules.derivedPullbackComp h g).hom.app X) =
      (lShift (h ≫ g)).hom.app X := by
  intro lShift
  suffices hNat :
      Functor.whiskerRight (lShift g).hom L[h] ≫
          (Functor.associator L[g] (shiftFunctor (DerivedCategory S'.Modules) a) L[h]).hom ≫
          Functor.whiskerLeft L[g] (lShift h).hom ≫
          (Functor.associator L[g] L[h] (shiftFunctor (DerivedCategory S''.Modules) a)).inv ≫
          Functor.whiskerRight (Scheme.Modules.derivedPullbackComp h g).hom
            (shiftFunctor (DerivedCategory S''.Modules) a) =
        (Functor.associator (shiftFunctor (DerivedCategory S.Modules) a) L[g] L[h]).hom ≫
          Functor.whiskerLeft (shiftFunctor (DerivedCategory S.Modules) a)
            (Scheme.Modules.derivedPullbackComp h g).hom ≫
          (lShift (h ≫ g)).hom by
    have hX := congrArg (fun τ => τ.app X) hNat
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp] at hX
    rw [← cancel_epi ((Scheme.Modules.derivedPullbackComp h g).hom.app (X⟦a⟧)),
      Iso.hom_inv_id_app_assoc]
    exact hX
  let post : DerivedCategory.Q ⋙ (L[h ≫ g] ⋙ shiftFunctor (DerivedCategory S''.Modules) a) ⟶
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback (h ≫ g)) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) ⋙ shiftFunctor (DerivedCategory S''.Modules) a :=
    (Functor.associator DerivedCategory.Q L[h ≫ g]
        (shiftFunctor (DerivedCategory S''.Modules) a)).inv ≫
      Functor.whiskerRight α[h ≫ g] (shiftFunctor (DerivedCategory S''.Modules) a)
  have : (L[h ≫ g] ⋙ shiftFunctor (DerivedCategory S''.Modules) a).IsLeftDerivedFunctor
      post (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) := inferInstance
  apply Functor.leftDerived_ext (L[h ≫ g] ⋙ shiftFunctor (DerivedCategory S''.Modules) a) post
    (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))
  ext K
  have hComp : ∀ (M : CochainComplex S.Modules ℤ),
      (Scheme.Modules.derivedPullbackComp h g).hom.app (DerivedCategory.Q.obj M) ≫
          α[h ≫ g].app M =
        L[h].map (α[g].app M) ≫
          α[h].app (((Scheme.Modules.pullback g).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h g)
              (ComplexShape.up ℤ)).hom.app M) := by
    intro M
    simp [Scheme.Modules.derivedPullbackComp, Scheme.Modules.derivedPullbackCompComparison]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc, post, Functor.comp_obj]
  rw [← Functor.map_comp (self := shiftFunctor (DerivedCategory S''.Modules) a), hComp K]
  simp only [Functor.map_comp]
  rw [totalLeftDerivedShiftIso_hom_app_L _ _ _ a K]
  have hnatComp := ((Scheme.Modules.derivedPullbackComp h g).hom.naturality
    ((DerivedCategory.Q.commShiftIso a).inv.app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatComp
  rw [reassoc_of% hnatComp, reassoc_of% (hComp (K⟦a⟧))]
  have hnatSh := ((lShift h).hom.naturality (α[g].app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatSh
  rw [reassoc_of% hnatSh]
  rw [← Functor.map_comp_assoc (F := L[h]), totalLeftDerivedShiftIso_hom_app_L _ _ _ a K]
  simp only [Functor.map_comp, Category.assoc]
  have hnatα := (α[h].naturality
    ((((Scheme.Modules.pullback g).mapHomologicalComplex
      (ComplexShape.up ℤ)).commShiftIso a).hom.app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatα
  rw [reassoc_of% (totalLeftDerivedShiftIso_hom_app_L _ _ _ a _)]
  simp only [Functor.commShiftIso_comp_hom_app, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (F := L[h])
      ((DerivedCategory.Q.commShiftIso a).hom.app _)
      ((DerivedCategory.Q.commShiftIso a).inv.app _),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← reassoc_of% hnatα]
  have hnatQ := ((DerivedCategory.Q.commShiftIso a).hom.naturality
    ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h g)
      (ComplexShape.up ℤ)).hom.app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatQ
  rw [hnatQ]
  simp only [← Functor.map_comp_assoc]
  congr 3
  congr 1
  apply HomologicalComplex.hom_ext
  intro n
  simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f]

/-- The total left derived pullback is compatible with the shift, with commutation
isomorphisms the total-left-derived shift isomorphisms. -/
noncomputable abbrev schemeDerivedPullbackCommShift {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (L[f]).CommShift ℤ :=
  Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift (L[f]) (α[f])
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) ℤ

attribute [instance] schemeDerivedPullbackCommShift

private instance schemeMapHomologicalComplexAdjunction_commShift {X Y : Scheme.{0}} (f : X ⟶ Y) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
      (ComplexShape.up ℤ)).CommShift ℤ := by
  letI := (Scheme.Modules.pullbackPushforwardAdjunction f).right_adjoint_additive
  refine CategoryTheory.Adjunction.CommShift.mk'
    (adj := (Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
      (ComplexShape.up ℤ)) (A := ℤ) ?_
  infer_instance

/-- The commutation isomorphism of the shift structure on total left derived pullback
is the total-left-derived shift isomorphism. -/
theorem schemeDerivedPullbackCommShiftIso_eq {X Y : Scheme.{0}} (f : X ⟶ Y) (a : ℤ) :
    (L[f]).commShiftIso a =
      totalLeftDerivedShiftIso
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) a := by
  let P := Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ)
  let QY := DerivedCategory.Q (C := Y.Modules)
  let QX := DerivedCategory.Q (C := X.Modules)
  let W := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)
  let e := totalLeftDerivedShiftIso (P ⋙ QX) QY W a
  have hα : NatTrans.CommShift (α[f]) ℤ :=
    Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility
      (L[f]) (α[f]) W ℤ
  refine Iso.ext ?_
  have hcomp : ∀ K : CochainComplex Y.Modules ℤ,
      e.hom.app (QY.obj K) ≫ (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K) =
        L[f].map ((QY.commShiftIso a).inv.app K) ≫ α[f].app (K⟦a⟧) ≫
          ((P ⋙ QX).commShiftIso a).hom.app K := fun K =>
    totalLeftDerivedShiftIso_hom_app_L (P ⋙ QX) QY W a K
  have hαK : ∀ K : CochainComplex Y.Modules ℤ,
      ((QY ⋙ L[f]).commShiftIso a).hom.app K ≫ (α[f].app K)⟦a⟧' =
        α[f].app (K⟦a⟧) ≫ ((P ⋙ QX).commShiftIso a).hom.app K := fun K =>
    congrArg (fun τ => τ.app K) (NatTrans.shift_comm (α[f]) a)
  have hγ : Functor.whiskerLeft QY e.hom ≫
      ((Functor.associator QY (L[f]) (shiftFunctor (DerivedCategory X.Modules) a)).inv ≫
        Functor.whiskerRight (α[f]) (shiftFunctor (DerivedCategory X.Modules) a)) =
    Functor.whiskerLeft QY ((L[f]).commShiftIso a).hom ≫
      ((Functor.associator QY (L[f]) (shiftFunctor (DerivedCategory X.Modules) a)).inv ≫
        Functor.whiskerRight (α[f]) (shiftFunctor (DerivedCategory X.Modules) a)) := by
    ext K
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id, Functor.comp_obj]
    erw [Category.id_comp]
    change e.hom.app (QY.obj K) ≫
        (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K) =
      ((L[f]).commShiftIso a).hom.app (QY.obj K) ≫
        (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K)
    have h1 := hcomp K
    have h2 := hαK K
    rw [Functor.commShiftIso_comp_hom_app] at h2
    have hmap : (α[f].app K)⟦a⟧' =
        (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K) := rfl
    rw [hmap] at h2
    have hinv : L[f].map ((QY.commShiftIso a).inv.app K) ≫
        L[f].map ((QY.commShiftIso a).hom.app K) = 𝟙 _ := by
      rw [← Functor.map_comp]
      have hc : (QY.commShiftIso a).inv.app K ≫ (QY.commShiftIso a).hom.app K =
          𝟙 ((QY ⋙ shiftFunctor (DerivedCategory Y.Modules) a).obj K) := by
        simpa using Iso.inv_hom_id_app (QY.commShiftIso a) K
      rw [hc]
      simp
    calc
      e.hom.app (QY.obj K) ≫ (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K)
          = L[f].map ((QY.commShiftIso a).inv.app K) ≫ α[f].app (K⟦a⟧) ≫
              ((P ⋙ QX).commShiftIso a).hom.app K := h1
      _ = L[f].map ((QY.commShiftIso a).inv.app K) ≫
            (L[f].map ((QY.commShiftIso a).hom.app K) ≫
              ((L[f]).commShiftIso a).hom.app (QY.obj K)) ≫
            (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K) := by
            rw [← h2]
      _ = ((L[f]).commShiftIso a).hom.app (QY.obj K) ≫
            (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K) := by
            calc
              L[f].map ((QY.commShiftIso a).inv.app K) ≫
                  (L[f].map ((QY.commShiftIso a).hom.app K) ≫
                    ((L[f]).commShiftIso a).hom.app (QY.obj K)) ≫
                  (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K)
                  = (L[f].map ((QY.commShiftIso a).inv.app K) ≫
                      L[f].map ((QY.commShiftIso a).hom.app K)) ≫
                      ((L[f]).commShiftIso a).hom.app (QY.obj K) ≫
                      (shiftFunctor (DerivedCategory X.Modules) a).map (α[f].app K) := by
                    simp only [Category.assoc]
              _ = _ := by rw [hinv, Category.id_comp]
  have hEq : e.hom = ((L[f]).commShiftIso a).hom :=
    Functor.leftDerived_ext
      ((L[f]) ⋙ shiftFunctor (DerivedCategory X.Modules) a)
      ((Functor.associator QY (L[f]) (shiftFunctor (DerivedCategory X.Modules) a)).inv ≫
        Functor.whiskerRight (α[f]) (shiftFunctor (DerivedCategory X.Modules) a)) W
      (shiftFunctor (DerivedCategory Y.Modules) a ⋙ L[f])
      e.hom ((L[f]).commShiftIso a).hom hγ
  exact hEq.symm

/-- The commutation isomorphism of total left derived pullback with a shift, shifted by
composition of pullbacks, is compatible with the derived pullback composition. -/
instance schemeDerivedPullbackComp_commShift {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.CommShift (Scheme.Modules.derivedPullbackComp f g).hom ℤ := by
  refine ⟨fun a => ?_⟩
  ext U
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [Functor.commShiftIso_comp_hom_app]
  rw [schemeDerivedPullbackCommShiftIso_eq g a, schemeDerivedPullbackCommShiftIso_eq f a,
    schemeDerivedPullbackCommShiftIso_eq (f ≫ g) a]
  have hcomp := totalLeftDerivedShiftIso_comp g f a U
  have hcomp' : (Scheme.Modules.derivedPullbackComp f g).hom.app (U⟦a⟧) ≫
      (totalLeftDerivedShiftIso
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback (f ≫ g)) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q) DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) a).hom.app U =
      (L[f].map ((totalLeftDerivedShiftIso
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q) DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) a).hom.app U) ≫
        (totalLeftDerivedShiftIso
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q) DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) a).hom.app (L[g].obj U) ≫
        (shiftFunctor (DerivedCategory X.Modules) a).map
          ((Scheme.Modules.derivedPullbackComp f g).hom.app U)) := by
    have h1 := congrArg
      (fun k => (Scheme.Modules.derivedPullbackComp f g).hom.app (U⟦a⟧) ≫ k) hcomp
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at h1
    exact h1.symm
  simpa only [Category.assoc] using hcomp'.symm

/-- Shift compatibility of an equality of morphisms of schemes, for derived pullback. -/
private theorem derivedPullback_eqToIso_commShift {X Y : Scheme.{0}} {u v : X ⟶ Y} (h : u = v) :
    NatTrans.CommShift (eqToIso (congrArg (fun j : X ⟶ Y => L[j]) h)).hom ℤ := by
  subst h
  have hrefl : eqToIso (congrArg (fun j : X ⟶ Y => L[j]) rfl) = Iso.refl (L[u]) := rfl
  rw [hrefl]
  exact NatTrans.CommShift.isoRefl_hom (F₁ := L[u]) ℤ

/-- The derived pullback comparison square commutes with the shift. -/
instance schemeDerivedPullbackSquareIso_commShift {S C S' C' : Scheme.{0}}
    (f : C ⟶ S) (f' : C' ⟶ S') (g : S' ⟶ S) (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) :
    NatTrans.CommShift (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨sq.w⟩).hom ℤ := by
  change NatTrans.CommShift
    ((Scheme.Modules.derivedPullbackComp f' g).hom ≫
      (eqToIso (congrArg (fun j => L[j]) sq.w.symm)).hom ≫
      (Scheme.Modules.derivedPullbackComp g' f).inv) ℤ
  haveI := schemeDerivedPullbackComp_commShift f' g
  haveI := schemeDerivedPullbackComp_commShift g' f
  haveI := derivedPullback_eqToIso_commShift sq.w.symm
  haveI : NatTrans.CommShift (Scheme.Modules.derivedPullbackComp g' f).inv ℤ :=
    NatTrans.CommShift.of_iso_inv (e := Scheme.Modules.derivedPullbackComp g' f) (A := ℤ)
  infer_instance

/-- The derived pullback-pushforward adjunction is compatible with the shift. -/
instance schemeDerivedAdjunction_commShift {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.derivedAdjunction f).CommShift ℤ := by
  let P := (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  let QY := DerivedCategory.Q (C := Y.Modules)
  let QX := DerivedCategory.Q (C := X.Modules)
  let W := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)
  let adjK := (Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let β : (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QY ⟶
      QX ⋙ R[f] := Scheme.Modules.rightDerivedPushforwardUnit f
  have hunit : ∀ M : CochainComplex Y.Modules ℤ,
      (Scheme.Modules.derivedAdjunction f).unit.app (QY.obj M) ≫
          R[f].map (α[f].app M) =
        QY.map (adjK.unit.app M) ≫ β.app (P.obj M) := by
    intro M
    simp [Scheme.Modules.derivedAdjunction, adjK, P, QY, QX, W, β]
  have hα : NatTrans.CommShift (α[f]) ℤ :=
    Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility
      (L[f]) (α[f]) W ℤ
  exact Stacks.CategoryTheory.Adjunction.commShift_of_isLeftDerivedFunctor
    (adjK := adjK) (adj := Scheme.Modules.derivedAdjunction f)
    (α := α[f]) (β := β) hunit ℤ W hα

/-- Shift compatibility of the derived base-change map for a Cartesian square. -/
theorem schemeDerivedPushforwardBaseChange_commShift
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (sq : IsPullback g' f' f g) :
    NatTrans.CommShift
      (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩) ℤ := by
  rw [Scheme.Modules.derivedPushforwardBaseChange_eq_mate]
  haveI hα : NatTrans.CommShift
      (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨sq.w⟩).hom ℤ :=
    schemeDerivedPullbackSquareIso_commShift f f' g g' sq
  exact Stacks.CategoryTheory.NatTrans.commShift_mateEquiv
    (adj₁ := Scheme.Modules.derivedAdjunction f)
    (adj₂ := Scheme.Modules.derivedAdjunction f')
    (α := (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨sq.w⟩).hom)
    (A := ℤ)

/-- Compatibility of the derived base-change map with the shift by one. -/
theorem schemeDerivedPushforwardBaseChange_shift
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S')
    (g : S' ⟶ S) (g' : C' ⟶ C) (sq : IsPullback g' f' f g)
    (K : DerivedCategory C.Modules) :
    let b := Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩
    let σg := totalLeftDerivedShiftIso
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)
    let σg' := totalLeftDerivedShiftIso
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback g') (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)
    L[g].map ((R[f].commShiftIso (1 : ℤ)).inv.app K) ≫
        b.app ((shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).obj K) ≫
        R[f'].map (σg'.hom.app K) =
      σg.hom.app (R[f].obj K) ≫
        (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map (b.app K) ≫
        (R[f'].commShiftIso (1 : ℤ)).inv.app (L[g'].obj K) := by
  intro b σg σg'
  haveI : NatTrans.CommShift b ℤ :=
    schemeDerivedPushforwardBaseChange_commShift f f' g g' sq
  have hshift := NatTrans.shift_app_comm b (1 : ℤ) K
  simp only [Functor.commShiftIso_comp_hom_app] at hshift
  rw [schemeDerivedPullbackCommShiftIso_eq g (1 : ℤ),
    schemeDerivedPullbackCommShiftIso_eq g' (1 : ℤ)] at hshift
  have hshift' : (L[g].map ((R[f].commShiftIso (1 : ℤ)).hom.app K) ≫
      σg.hom.app (R[f].obj K)) ≫
        (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map (b.app K) =
      b.app ((shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).obj K) ≫
        (R[f'].map (σg'.hom.app K) ≫
          (R[f'].commShiftIso (1 : ℤ)).hom.app (L[g'].obj K)) := by
    simpa using hshift
  calc
    L[g].map ((R[f].commShiftIso (1 : ℤ)).inv.app K) ≫
        b.app ((shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).obj K) ≫
        R[f'].map (σg'.hom.app K)
        = L[g].map ((R[f].commShiftIso (1 : ℤ)).inv.app K) ≫
            (b.app ((shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).obj K) ≫
              (R[f'].map (σg'.hom.app K) ≫
                (R[f'].commShiftIso (1 : ℤ)).hom.app (L[g'].obj K))) ≫
            (R[f'].commShiftIso (1 : ℤ)).inv.app (L[g'].obj K) := by
          simp [Category.assoc]
    _ = L[g].map ((R[f].commShiftIso (1 : ℤ)).inv.app K) ≫
          ((L[g].map ((R[f].commShiftIso (1 : ℤ)).hom.app K) ≫
            σg.hom.app (R[f].obj K)) ≫
            (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map (b.app K)) ≫
          (R[f'].commShiftIso (1 : ℤ)).inv.app (L[g'].obj K) := by
          rw [hshift']
    _ = σg.hom.app (R[f].obj K) ≫
          (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map (b.app K) ≫
          (R[f'].commShiftIso (1 : ℤ)).inv.app (L[g'].obj K) := by
          have hLinv : L[g].map ((R[f].commShiftIso (1 : ℤ)).inv.app K) ≫
              L[g].map ((R[f].commShiftIso (1 : ℤ)).hom.app K) = 𝟙 _ := by
            rw [← Functor.map_comp, Iso.inv_hom_id_app]
            simp
          calc
            L[g].map ((R[f].commShiftIso (1 : ℤ)).inv.app K) ≫
                ((L[g].map ((R[f].commShiftIso (1 : ℤ)).hom.app K) ≫
                  σg.hom.app (R[f].obj K)) ≫
                  (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map (b.app K)) ≫
                (R[f'].commShiftIso (1 : ℤ)).inv.app (L[g'].obj K)
                = (L[g].map ((R[f].commShiftIso (1 : ℤ)).inv.app K) ≫
                    L[g].map ((R[f].commShiftIso (1 : ℤ)).hom.app K)) ≫
                    σg.hom.app (R[f].obj K) ≫
                    (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map (b.app K) ≫
                    (R[f'].commShiftIso (1 : ℤ)).inv.app (L[g'].obj K) := by
                  simp only [Category.assoc]
            _ = _ := by
                  rw [hLinv, Category.id_comp]
