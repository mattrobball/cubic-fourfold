module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory

universe u

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- The map induced around a square with a given module map is the map induced
with the identity followed by the pullback of the given map. -/
theorem squarePullbackMap_comp_map {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N) :
    squarePullbackMap hF hX hF' hX' i f g i' c φ =
      squarePullbackMap hF hX hF' hX' i f g i' c (𝟙 _) ≫
        (dmModulePullback i' hX' hF').map φ := by
  rw [squarePullbackMap_def, squarePullbackMap_def]
  simp [Category.assoc]

/-- The cocycle assembly: three edge identities, three vertex comparisons and
the action cocycle law on the triple domain imply the kernel-pair cocycle
identity, by cancelling the source comparison. -/
theorem dmModuleTransition_assembly {C : Type*} [Category* C]
    {JB JA IB IA KA KB mpr rpr tpr msm tsm rsm : C}
    (pj : JB ⟶ JA) (pi : IB ⟶ IA) (pk : KB ⟶ KA)
    (e1s : JA ⟶ IB) (e1 : IB ⟶ JA) (e0 : IA ⟶ KA) (e2 : JB ⟶ KB)
    (si : IA ⟶ rpr) (sk : KA ⟶ mpr) (sj : JA ⟶ tpr)
    (ti : IB ⟶ rsm) (tj : JB ⟶ tsm) (tk : KB ⟶ msm)
    (umq : mpr ⟶ rpr) (ubq : tpr ⟶ rsm) (ums : msm ⟶ tsm) (umsi : tsm ⟶ msm)
    (ar : rsm ⟶ rpr) (aT : tsm ⟶ tpr) (am : msm ⟶ mpr)
    [Mono (sk ≫ umq)]
    (Ei : pi ≫ si = ti ≫ ar) (Ej : pj ≫ sj = tj ≫ aT) (Ek : pk ≫ sk = tk ≫ am)
    (R1 : si = e0 ≫ sk ≫ umq) (R2 : ti = e1 ≫ sj ≫ ubq) (R3 : tj = e2 ≫ tk ≫ ums)
    (Hcoc : am ≫ umq = ums ≫ aT ≫ ubq ≫ ar)
    (He1 : e1s ≫ e1 = 𝟙 JA) (Hums : ums ≫ umsi = 𝟙 msm) (Humsi : umsi ≫ ums = 𝟙 tsm) :
    pj ≫ e1s ≫ pi ≫ e0 = e2 ≫ pk := by
  have Hcoc' : umsi ≫ am ≫ umq = aT ≫ ubq ≫ ar := by
    calc umsi ≫ am ≫ umq = umsi ≫ (ums ≫ aT ≫ ubq ≫ ar) := by rw [Hcoc]
      _ = aT ≫ ubq ≫ ar := by rw [← Category.assoc, Humsi, Category.id_comp]
  have HRHS : e2 ≫ tk = tj ≫ umsi := by
    rw [R3, Category.assoc, Category.assoc tk ums umsi, Hums, Category.comp_id]
  apply (cancel_mono (sk ≫ umq)).mp
  simp only [Category.assoc]
  rw [← R1, Ei, R2]
  simp only [Category.assoc]
  rw [reassoc_of% He1, reassoc_of% Ej, ← Hcoc',
    ← reassoc_of% HRHS, ← reassoc_of% Ek]

/-- The source pasting for the edge identity: the composition identification
followed by the map around the pasted source square is the pullback of the
before-square map followed by the outer square map. -/
theorem dmModuleTransition_srcHom {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (w : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
    (e : (w ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
      groupSchemeActionProjectionPseudofunctor G X
    (dmModulePullbackComp w a hD hR hP).hom.app ((dmModulePullback p hX hP).obj M) ≫
        squarePullbackMap hP hX hD ht p (f.vcomp pr) (w.vcomp a) τ
          (pasteSquareCells O.before e) (𝟙 _) =
      (dmModulePullback w hR hD).map
          (squarePullbackMap hP hX hR hGX p pr a O.transition O.before (𝟙 _)) ≫
        squarePullbackMap hR hGX hD ht O.transition f w τ e
          ((dmModulePullbackComp f pr ht hGX hX).hom.app M) := by
  intro R hR a b pr
  have hpasteSrc := squarePullbackMap_paste hP hX hR hGX hD ht p pr a O.transition f w τ
    O.before e (𝟙 _) ((dmModulePullbackComp f pr ht hGX hX).hom.app M)
  have hφ : (dmModulePullbackComp f pr ht hGX hX).inv.app M ≫
        (dmModulePullback f hGX ht).map (𝟙 ((dmModulePullback pr hX hGX).obj M)) ≫
        (dmModulePullbackComp f pr ht hGX hX).hom.app M =
      𝟙 ((dmModulePullback (f.vcomp pr) hX ht).obj M) :=
    (congrArg ((dmModulePullbackComp f pr ht hGX hX).inv.app M ≫ ·)
      ((congrArg (· ≫ (dmModulePullbackComp f pr ht hGX hX).hom.app M)
        (CategoryTheory.Functor.map_id (dmModulePullback f hGX ht)
          ((dmModulePullback pr hX hGX).obj M))).trans (Category.id_comp _))).trans
      (Iso.inv_hom_id_app _ _)
  rw [hφ] at hpasteSrc
  exact (congrArg ((dmModulePullbackComp w a hD hR hP).hom.app _ ≫ ·) hpasteSrc.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Iso.hom_inv_id_app (dmModulePullbackComp w a hD hR hP) _)).trans
          (Category.id_comp _)))

/-- The target pasting for the edge identity: the pullback of the after-square
map followed by the outer square map is the map around the pasted target
square with the conjugated pullback of the linearization inverse. -/
theorem dmModuleTransition_tgtHom {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (w : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
    (e : (w ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
      groupSchemeActionProjectionPseudofunctor G X
    (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
        (dmModulePullback w hR hD).map
          (squarePullbackMap hP hX hR hGX p act.smul b O.transition O.afterAction
            l.lin.inv) ≫
        squarePullbackMap hR hGX hD ht O.transition f w τ e
          ((dmModulePullbackComp f pr ht hGX hX).hom.app M) =
      squarePullbackMap hP hX hD ht p (f.vcomp act.smul) (w.vcomp b) τ
          (pasteSquareCells O.afterAction e)
          ((dmModulePullbackComp f act.smul ht hGX hX).inv.app M ≫
            (dmModulePullback f hGX ht).map l.lin.inv ≫
            (dmModulePullbackComp f pr ht hGX hX).hom.app M) := by
  intro R hR a b pr
  exact squarePullbackMap_paste hP hX hR hGX hD ht p act.smul b O.transition f w τ
    O.afterAction e l.lin.inv ((dmModulePullbackComp f pr ht hGX hX).hom.app M)

/-- The inverse of the descended identification followed by the before-square
map with the identity is the after-square map of the linearization inverse. -/
theorem dmModuleTransition_invA {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
      groupSchemeActionProjectionPseudofunctor G X
    (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
        hX hP hGX hR M l.lin).inv ≫
      squarePullbackMap hP hX hR hGX p pr a O.transition O.before (𝟙 _) =
    squarePullbackMap hP hX hR hGX p act.smul b O.transition O.afterAction l.lin.inv := by
  intro R hR a b pr
  have hEqR := fixedModuleDescentIso_hom_comp_squarePullbackMap hP hX hR hGX
    p O.transition pr act.smul a b O.before O.afterAction (Iso.refl _) l.lin.symm
  have hll : l.lin.symm.symm = l.lin := rfl
  simp only [hll, Iso.refl_trans, Iso.symm_hom, Iso.refl_hom] at hEqR
  simp only [← hEqR, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The source half of the edge identity: pulling the descended identification
back along a kernel-pair map and then around the source square is the
composition identification, the pulled-back after-square map, and the outer
square map. -/
theorem dmModuleTransition_edge_src {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (w : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
    (e : (w ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
      groupSchemeActionProjectionPseudofunctor G X
    (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
        (dmModulePullback w hR hD).map
          (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
            hX hP hGX hR M l.lin).inv ≫
        (dmModulePullbackComp w a hD hR hP).hom.app ((dmModulePullback p hX hP).obj M) ≫
        squarePullbackMap hP hX hD ht p (f.vcomp pr) (w.vcomp a) τ
          (pasteSquareCells O.before e) (𝟙 _) =
    (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
        (dmModulePullback w hR hD).map
          (squarePullbackMap hP hX hR hGX p act.smul b O.transition O.afterAction
            l.lin.inv) ≫
        squarePullbackMap hR hGX hD ht O.transition f w τ e
          ((dmModulePullbackComp f pr ht hGX hX).hom.app M) := by
  intro R hR a b pr
  have hInvA := dmModuleTransition_invA (ht := ht) c p act O hX hP hZ hGX M l
  have hSrcHom := dmModuleTransition_srcHom (ht := ht) c p act O hX hP hZ hGX M hD τ w f e
  calc (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
          (dmModulePullback w hR hD).map
            (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
              hX hP hGX hR M l.lin).inv ≫
          (dmModulePullbackComp w a hD hR hP).hom.app ((dmModulePullback p hX hP).obj M) ≫
          squarePullbackMap hP hX hD ht p (f.vcomp pr) (w.vcomp a) τ
            (pasteSquareCells O.before e) (𝟙 _)
      = (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
          (dmModulePullback w hR hD).map
            (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
              hX hP hGX hR M l.lin).inv ≫
          ((dmModulePullbackComp w a hD hR hP).hom.app ((dmModulePullback p hX hP).obj M) ≫
            squarePullbackMap hP hX hD ht p (f.vcomp pr) (w.vcomp a) τ
              (pasteSquareCells O.before e) (𝟙 _)) := rfl
    _ = (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
          (dmModulePullback w hR hD).map
            (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
              hX hP hGX hR M l.lin).inv ≫
          ((dmModulePullback w hR hD).map
              (squarePullbackMap hP hX hR hGX p pr a O.transition O.before (𝟙 _)) ≫
            squarePullbackMap hR hGX hD ht O.transition f w τ e
              ((dmModulePullbackComp f pr ht hGX hX).hom.app M)) :=
        congrArg (fun x => (dmModulePullbackComp w b hD hR hP).inv.app
            ((dmModulePullback p hX hP).obj M) ≫
          (dmModulePullback w hR hD).map
            (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
              hX hP hGX hR M l.lin).inv ≫ x) hSrcHom
    _ = (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
          (dmModulePullback w hR hD).map
            ((fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
              hX hP hGX hR M l.lin).inv ≫
              squarePullbackMap hP hX hR hGX p pr a O.transition O.before (𝟙 _)) ≫
          squarePullbackMap hR hGX hD ht O.transition f w τ e
            ((dmModulePullbackComp f pr ht hGX hX).hom.app M) :=
        congrArg ((dmModulePullbackComp w b hD hR hP).inv.app _ ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm))
    _ = (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
          (dmModulePullback w hR hD).map
            (squarePullbackMap hP hX hR hGX p act.smul b O.transition O.afterAction
              l.lin.inv) ≫
          squarePullbackMap hR hGX hD ht O.transition f w τ e
            ((dmModulePullbackComp f pr ht hGX hX).hom.app M) :=
        congrArg (fun x => (dmModulePullbackComp w b hD hR hP).inv.app
            ((dmModulePullback p hX hP).obj M) ≫
          (dmModulePullback w hR hD).map x ≫
          squarePullbackMap hR hGX hD ht O.transition f w τ e
            ((dmModulePullbackComp f pr ht hGX hX).hom.app M)) hInvA

/-- The target half of the edge identity: the pulled-back after-square map
followed by the outer square map is the target square map followed by the
pullback of the conjugated linearization inverse along the face. -/
theorem dmModuleTransition_edge_tgt {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (w : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
    (e : (w ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
      groupSchemeActionProjectionPseudofunctor G X
    (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
        (dmModulePullback w hR hD).map
          (squarePullbackMap hP hX hR hGX p act.smul b O.transition O.afterAction
            l.lin.inv) ≫
        squarePullbackMap hR hGX hD ht O.transition f w τ e
          ((dmModulePullbackComp f pr ht hGX hX).hom.app M) =
      squarePullbackMap hP hX hD ht p (f.vcomp act.smul) (w.vcomp b) τ
          (pasteSquareCells O.afterAction e) (𝟙 _) ≫
        (dmModulePullback τ ht hD).map
          ((dmModulePullbackComp f act.smul ht hGX hX).inv.app M ≫
            (dmModulePullback f hGX ht).map l.lin.inv ≫
            (dmModulePullbackComp f pr ht hGX hX).hom.app M) := by
  intro R hR a b pr
  exact (dmModuleTransition_tgtHom c p act O hX hP hZ hGX M l hD τ w f e).trans
    (squarePullbackMap_comp_map hP hX hD ht p (f.vcomp act.smul) (w.vcomp b) τ
      (pasteSquareCells O.afterAction e) _)

/-- Pulling the descended identification back along a kernel-pair map and then
around the source square of the action overlap is the map around the target
square followed by the pullback along the triple map of the conjugated
pullback of the linearization inverse along the face. -/
theorem dmModuleTransition_edge {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D)
    (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (w : StackInGroupoids.Hom D (twoFibreProductStack c c))
    (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
    (e : (w ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
      groupSchemeActionProjectionPseudofunctor G X
    (dmModulePullbackComp w b hD hR hP).inv.app ((dmModulePullback p hX hP).obj M) ≫
        (dmModulePullback w hR hD).map
          (fixedModuleDescentIso p O.transition pr act.smul a b O.before O.afterAction
            hX hP hGX hR M l.lin).inv ≫
        (dmModulePullbackComp w a hD hR hP).hom.app ((dmModulePullback p hX hP).obj M) ≫
        squarePullbackMap hP hX hD ht p (f.vcomp pr) (w.vcomp a) τ
          (pasteSquareCells O.before e) (𝟙 _) =
      squarePullbackMap hP hX hD ht p (f.vcomp act.smul) (w.vcomp b) τ
          (pasteSquareCells O.afterAction e) (𝟙 _) ≫
        (dmModulePullback τ ht hD).map
          ((dmModulePullbackComp f act.smul ht hGX hX).inv.app M ≫
            (dmModulePullback f hGX ht).map l.lin.inv ≫
            (dmModulePullbackComp f pr ht hGX hX).hom.app M) := by
  show (dmModulePullbackComp w (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c) hD
        (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).inv.app
        ((dmModulePullback p hX hP).obj M) ≫
      (dmModulePullback w (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hD).map
        (fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X)
          act.smul (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)
          (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)
          O.before O.afterAction hX hP hGX
          (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) M l.lin).inv ≫
      (dmModulePullbackComp w (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c) hD
        (dmStackFibreProduct_isDeligneMumford c c hP hZ hP) hP).hom.app
        ((dmModulePullback p hX hP).obj M) ≫
      squarePullbackMap hP hX hD ht p (f.vcomp (groupSchemeActionProjectionPseudofunctor G X))
        (w.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} c c)) τ
        (pasteSquareCells O.before e) (𝟙 _) =
    squarePullbackMap hP hX hD ht p (f.vcomp act.smul)
        (w.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} c c)) τ
        (pasteSquareCells O.afterAction e) (𝟙 _) ≫
      (dmModulePullback τ ht hD).map
        ((dmModulePullbackComp f act.smul ht hGX hX).inv.app M ≫
          (dmModulePullback f hGX ht).map l.lin.inv ≫
          (dmModulePullbackComp f (groupSchemeActionProjectionPseudofunctor G X)
            ht hGX hX).hom.app M)
  exact (dmModuleTransition_edge_src (ht := ht) c p act O hX hP hZ hGX M l hD τ w f e).trans
    (dmModuleTransition_edge_tgt c p act O hX hP hZ hGX M l hD τ w f e)


end HodgeAtoms
