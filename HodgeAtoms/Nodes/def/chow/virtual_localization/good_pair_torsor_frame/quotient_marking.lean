module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.intertwines
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.compatible.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.marking.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.hexagon
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_left
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.whisker_right
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The small étale module of a bundle on a stack. -/
local notation "et[" X ", " E "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- The map of small étale modules given by a map of bundles. -/
local notation "etMap[" X ", " A ", " B ", " f "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
    (stackFiniteLocallyFree_toEtaleMap (M₀ := A) (M₁ := B) f)
/-- The pullback of a bundle along a map of stacks. -/
local notation "pb[" A ", " B ", " g ", " E "]" =>
  stackFiniteLocallyFree_pullback (Z := A) (Y := B) g E
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback. -/
local notation "cmp[" Y ", " X ", " g ", " hX ", " hY ", " E "]" =>
  (show (dmModulePullback g hX hY).obj et[X, E] ⟶ et[Y, pb[Y, X, g, E]] from by
    unfold dmModulePullback
    exact stackFiniteLocallyFree_etalePullbackComparison g hX hY E)

variable {P Z F Q : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (q : StackInGroupoids.Hom Z Q)
    (p : StackInGroupoids.Hom P F) (t : StackInGroupoids.Hom F Q)
    (e : @Iso (P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp q) (p.vcomp t))
    (hZ : IsDeligneMumford Z) (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q)

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The étale bundle comparison for a cell composed with the quotient map is
the usual module square between the two iterated pullbacks. -/
theorem etaleBundleSquare_face {R W : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom R P) (b : StackInGroupoids.Hom R W)
    (s : StackInGroupoids.Hom W Z) (v : Cell(R, Z; a.vcomp c, b.vcomp s))
    (hW : IsDeligneMumford W) (hR : IsDeligneMumford R) :
    (dmModuleSquareOfCell c a s b v hZ hP hW hR).app et[Z, pb[Z, Q, q, D]] ≪≫
      (dmModulePullbackComp b s hR hW hZ).app et[Z, pb[Z, Q, q, D]] =
    (dmModulePullbackComp a c hR hP hZ).app et[Z, pb[Z, Q, q, D]] ≪≫
      etaleBundleSquare (a.vcomp c) q (b.vcomp s) q
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) v q) hZ hZ hR D := by
  rw [← etaleBundleSquare_whiskerRight]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.app_hom, dmModuleSquareOfCell_hom_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- Comparison along three successive cells equals comparison along the composite. -/
theorem etaleBundleSquare_three {H J : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom P H) (i : StackInGroupoids.Hom H Q)
    (l : StackInGroupoids.Hom P J) (m : StackInGroupoids.Hom J Q)
    (y : Cell(P, Q; p.vcomp t, b.vcomp i)) (z : Cell(P, Q; b.vcomp i, l.vcomp m))
    (hH : IsDeligneMumford H) (hJ : IsDeligneMumford J) :
    etaleBundleSquare c q p t e hZ hF hP D ≪≫ etaleBundleSquare p t b i y hF hH hP D ≪≫
      etaleBundleSquare b i l m z hH hJ hP D =
      etaleBundleSquare c q l m (e ≪≫ y ≪≫ z) hZ hJ hP D := by
  rw [etaleBundleSquare_comp p, etaleBundleSquare_comp]

/-- A commuting atlas diagram for transition cells gives a commuting diagram of
étale pullbacks of any bundle on the quotient. -/
theorem etaleBundleSquare_hexagon {R W : StackInGroupoids.{u}}
    (a b : StackInGroupoids.Hom R P) (m : StackInGroupoids.Hom R W)
    (s l : StackInGroupoids.Hom W F)
    (v : Cell(R, Z; a.vcomp c, b.vcomp c))
    (x : Cell(R, F; a.vcomp p, m.vcomp s))
    (y : Cell(R, F; b.vcomp p, m.vcomp l))
    (w : Cell(W, Q; s.vcomp t, l.vcomp t))
    (hW : IsDeligneMumford W) (hR : IsDeligneMumford R)
    (h : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) y t ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) m l t ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m w.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) m s t).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) x.symm t).hom =
      (Bicategory.associator (B := SchPseudofunctor.{u}) b p t ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b e.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) b c q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) v.symm q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) a c q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a p t).symm).hom) :
    (dmModulePullback a hP hR).mapIso (etaleBundleSquare c q p t e hZ hF hP D) ≪≫
      (dmModuleSquareOfCell p a s m x hF hP hW hR).app et[F, pb[F, Q, t, D]] ≪≫
      (dmModulePullback m hW hR).mapIso (etaleBundleSquare s t l t w hF hF hW D) =
    (dmModuleSquareOfCell c a c b v hZ hP hP hR).app et[Z, pb[Z, Q, q, D]] ≪≫
      (dmModulePullback b hP hR).mapIso (etaleBundleSquare c q p t e hZ hF hP D) ≪≫
      (dmModuleSquareOfCell p b l m y hF hP hW hR).app et[F, pb[F, Q, t, D]] := by
  have h₁ := three_iso_paste (etaleBundleSquare_whiskerLeft c q p t e hZ hF hP D a hR)
    (etaleBundleSquare_face p t hF hP D a m s x hW hR)
    (etaleBundleSquare_whiskerLeft s t l t w hF hF hW D m hR)
  have h₂ := three_iso_paste (etaleBundleSquare_face c q hZ hP D a b c v hP hR)
    (etaleBundleSquare_whiskerLeft c q p t e hZ hF hP D b hR)
    (etaleBundleSquare_face p t hF hP D b m l y hW hR)
  rw [etaleBundleSquare_three] at h₁ h₂
  apply Iso.ext
  apply (cancel_mono ((dmModulePullbackComp m l hR hW hF).app et[F, pb[F, Q, t, D]]).hom).mp
  rw [← Iso.trans_hom, ← Iso.trans_hom, h₁, h₂]
  congr 3
  apply hexagon_of_inverse
  simpa only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc] using! h

section
set_option cleanup.letToHave false
open scoped MonObj
/-- A hexagon of comparison isomorphisms yields the marking of the module. -/
theorem torsorModuleMarking_of_hexagon
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {N : DifferentialStackModules Z} {M : DifferentialStackModules X.X}
    (j : (dmModulePullback c hZ hP).obj N ≅ (dmModulePullback p hX hP).obj M)
    (L : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj M ≅
      (dmModulePullback act.smul hX hGX).obj M)
    (hR : IsDeligneMumford (twoFibreProductStack c c)) :
    let R := twoFibreProductStack c c
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let s : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X := groupSchemeActionProjectionPseudofunctor G X
    (dmModulePullback a hP hR).mapIso j ≪≫
      (dmModuleSquareOfCell (W := R) (U := P) (V := (groupSchemeActionProduct G X).X) (X := X.X) p a s O.transition O.before hX hP hGX hR).app M ≪≫
      (dmModulePullback O.transition hGX hR).mapIso L =
    (dmModuleSquareOfCell (W := R) (U := P) (V := P) (X := Z) c a c b (twoFibreProductComm.{0,1} c c) hZ hP hP hR).app N ≪≫
      (dmModulePullback b hP hR).mapIso j ≪≫
      (dmModuleSquareOfCell (W := R) (U := P) (V := (groupSchemeActionProduct G X).X) (X := X.X) p b act.smul O.transition O.afterAction hX hP hGX hR).app M →
    DmTorsorModuleMarking c p act O hX hP hZ hGX j.hom L := by
  intro R a b s h
  apply (DmTorsorModuleMarking_iff c p act O hX hP hZ hGX j.hom L).mpr
  apply (fixedModuleDescentIso_iff_commSq p O.transition s act.smul a b O.before O.afterAction
    hX hP hGX hR M L j.hom
    ((dmModuleSquareOfCell (W := R) (U := P) (V := P) (X := Z) c a c b (twoFibreProductComm.{0,1} c c) hZ hP hP hR).hom.app N)).mp
  constructor
  rw [Category.assoc]
  exact congrArg Iso.hom h

/-- A quotient linearization marks the corresponding bundle on a cover with
compatible labelled atlas and transition cells. -/
theorem torsorModuleMarking_of_quotient
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z Q : StackInGroupoids.{0}}
    (c : StackInGroupoids.Hom P Z) (q : StackInGroupoids.Hom Z Q)
    (p : StackInGroupoids.Hom P X.X) (t : StackInGroupoids.Hom X.X Q)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (e : Cell(P, Q; c.vcomp q, p.vcomp t))
    (w : Cell((groupSchemeActionProduct G X).X, Q;
      (groupSchemeActionProjectionPseudofunctor G X).vcomp t, act.smul.vcomp t))
    (D : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules X.X)
    (ε : et[X.X, pb[X.X, Q, t, D]] ≅ M)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj M ≅
      (dmModulePullback act.smul hX hGX).obj M)
    (hl : IsQuotientModuleLinearization (F := X.X) (P := (groupSchemeActionProduct G X).X) (Q := Q) t (groupSchemeActionProjectionPseudofunctor G X)
      act.smul hX hGX D M ε w lin) :
    let R := twoFibreProductStack c c
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let m : StackInGroupoids.Hom R (groupSchemeActionProduct G X).X := O.transition
    let s : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X := groupSchemeActionProjectionPseudofunctor G X
    let l : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X := act.smul
    let x : Cell(R, X.X; a.vcomp p, m.vcomp s) := O.before
    let y : Cell(R, X.X; b.vcomp p, m.vcomp l) := O.afterAction
    let v : Cell(R, Z; a.vcomp c, b.vcomp c) := twoFibreProductComm.{0,1} c c
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) y t ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) m l t ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m w.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) m s t).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) x.symm t).hom =
      (Bicategory.associator (B := SchPseudofunctor.{0}) b p t ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b e.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) b c q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) v.symm q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) a c q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) a p t).symm).hom →
    ∃ j : (dmModulePullback c hZ hP).obj et[Z, pb[Z, Q, q, D]] ≅
        (dmModulePullback p hX hP).obj M,
      DmTorsorModuleMarking c p act O hX hP hZ hGX j.hom lin := by
  intro R a b m s l x y v h
  let hR := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
  let j := etaleBundleSquare c q p t e hZ hX hP D
  let L := etaleBundleSquare s t l t w hX hX hGX D
  refine ⟨j ≪≫ (dmModulePullback p hX hP).mapIso ε,
    DmTorsorModuleMarking_comp (X := X) (P := P) (Z := Z) (N := et[Z, pb[Z, Q, q, D]]) (M := et[X.X, pb[X.X, Q, t, D]]) c p act O hX hP hZ hGX j.hom ε.hom L lin ?_
      (etaleBundleSquare_intertwines t s l hX hGX D M ε w lin hl)⟩
  exact torsorModuleMarking_of_hexagon (X := X) (P := P) (Z := Z) (N := et[Z, pb[Z, Q, q, D]]) (M := et[X.X, pb[X.X, Q, t, D]]) c p act O hX hP hZ hGX j L hR
    (etaleBundleSquare_hexagon (W := (groupSchemeActionProduct G X).X) (R := R) (P := P) (Z := Z) (F := X.X) (Q := Q) c q p t e hZ hX hP D a b m s l v x y w hGX hR h)

end
end HodgeAtoms
