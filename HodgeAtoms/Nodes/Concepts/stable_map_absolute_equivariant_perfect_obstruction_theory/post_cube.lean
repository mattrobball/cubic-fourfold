module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smul_cube
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_cube
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.product_cube
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.faces
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
section
attribute [local instance] Pseudofunctor.StrongTrans.homCategory
theorem TwoFiberProductActionPackage.smulCube_components
    {S : Scheme.{u}} {G : Over S} [GrpObj G] {M : StackOver S}
    {B C : StackInGroupoids.{u}}
    {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p}
    {a : DmStackGroupAction (G := G) M.X M.toBase}
    {hi : a.smul.vcomp p = (pr[G,M]).vcomp p}
    (K : TwoFiberProductActionPackage g p q ψ a hi) :
    let π := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} g q
    let ρ := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} g q
    let U : StackOver S := ⟨twoFibreProductStack g q, π.vcomp M.toBase⟩
    let V := (groupSchemeActionProduct G U).X
    ∀ (P : StackInGroupoids.Hom (groupSchemeActionProduct G M).X B)
      {D : StackInGroupoids.{u}} (v : StackInGroupoids.Hom V D) (i : StackInGroupoids.Hom D C)
      (t₀ : (pr[G,M]).vcomp p = P) (t₁ : a.smul.vcomp p = P)
      (v₀ : (pr[G,U]).vcomp ρ = v.vcomp i) (v₁ : K.action.smul.vcomp ρ = v.vcomp i)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : V.toSchPseudofunctor.obj T)
      {W : B.toSchPseudofunctor.obj T}
      (w : (q.app T).toFunctor.obj ((i.app T).toFunctor.obj ((v.app T).toFunctor.obj z)) ⟶ W)
      (E : (P.app T).toFunctor.obj ((K.projection.onProduct.app T).toFunctor.obj z) ⟶ W),
      (g.app T).toFunctor.map (cellAt ((eqc K.projection.onProduct_snd.symm).hom) T z) ≫
        cellAt (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (pr[G,M]) ψ ≪≫
          eqc t₀).hom T ((K.projection.onProduct.app T).toFunctor.obj z) ≫ E =
        ((twoFibreProductComm.{u,u+1,u,u+1} (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor) (H := C.toSchPseudofunctor) g q).hom.as.app T).toNatTrans.app (((pr[G,U]).app T).toFunctor.obj z) ≫
          (q.app T).toFunctor.map (cellAt ((eqc v₀).hom) T z) ≫ w →
      (g.app T).toFunctor.map (cellAt ((eqc K.projection.smul_hom).hom) T z) ≫
        cellAt (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a.smul ψ ≪≫
          eqc t₁).hom T ((K.projection.onProduct.app T).toFunctor.obj z) ≫ E =
        ((twoFibreProductComm.{u,u+1,u,u+1} (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor) (H := C.toSchPseudofunctor) g q).hom.as.app T).toNatTrans.app ((K.action.smul.app T).toFunctor.obj z) ≫
          (q.app T).toFunctor.map (cellAt ((eqc v₁).hom) T z) ≫ w := by
  intro π ρ U V P D v i t₀ t₁ v₀ v₁ T z W w E hp
  have h := K.smulCube_of_projection P (v.vcomp i) t₀ t₁ v₀ v₁
  have hw := h T z (W := W) w E
  apply hw
  exact hp

end
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {M B C : StackOver S}
    {g p : StackInGroupoids.Hom M.X B.X} {q : StackInGroupoids.Hom C.X B.X}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor)) g p}
    {a : DmStackGroupAction (G := G) M.X M.toBase}
    {hi : a.smul.vcomp p = (pr[G,M]).vcomp p}
    (K : TwoFiberProductActionPackage g p q ψ a hi)
variable
    {b : DmStackGroupAction (G := G) B.X B.toBase}
    {t : DmStackGroupAction (G := G) C.X C.toBase}
    (r : EquivariantDmStackMorphism M.X B.X M.toBase B.toBase p a b)
    (v : EquivariantDmStackMorphism (twoFibreProductStack g q) C.X (U[g,q,M]).toBase C.toBase ρ[g,q] K.action t)
    (hv : t.smul = pr[G,C]) (hq : q.vcomp B.toBase = C.toBase)
    (hM : IsDeligneMumford M.X) (hU : IsDeligneMumford (twoFibreProductStack g q))
    (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hGU : IsDeligneMumford (groupSchemeActionProduct G U[g,q,M]).X)
    (hB : IsAlgebraicStack B.X) (hC : IsAlgebraicStack C.X)
    (hGB : IsAlgebraicStack (groupSchemeActionProduct G B).X)
    (hGC : IsAlgebraicStack (groupSchemeActionProduct G C).X)
    (hZ : IsDeligneMumford (tripDom (G := G) (U[g,q,M]).toBase))
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    (hf : Flat G.hom)
    (P : RelativeDmCotangentPresentation g) (P' : RelativeDmCotangentPresentation r.onProduct)
    (R : RelativeDmCotangentPresentation (X := (twoFibreProductStack g q)) (S := C.X) ρ[g,q]) (R' : RelativeDmCotangentPresentation v.onProduct)
    (dL : EquivariantActionGroupoidDescent S G hM a (P.cotangentObject hM hB)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (hm : dL.descentIso.hom ≫ (RelativeDmCotangentDescent hM hGM hB hGB g r.onProduct a.smul pr[G,B]
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ ≪≫ eqToIso (hi.trans r.onProduct_snd.symm)) P P').val =
    (RelativeDmCotangentDescent hM hGM hB hGB g r.onProduct pr[G,M] pr[G,B]
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) pr[G,M] ψ ≪≫ eqToIso r.onProduct_snd.symm) P P').val)
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd
include hv hq hm in
theorem postcompositionCube (sq : DmActionCartesianSquares (C := U[g,q,M]) (M := M) K.projection) :
    let c := (RelativeDmCotangentDescent hM hU hB hC g ρ[g,q] π[g,q] q (twoFibreProductComm (F := M.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor) (H := C.X.toSchPseudofunctor) g q) P R).val
    let dR := dmCotangentActionDescent (X := U[g,q,M]) (Y := C) v hU hC hGU hGC R R' hf hZ
    let L := dmStackDerivedPullback K.projection.onProduct hGM hGU
    let J := P.cotangentObject hM hB
    let face (j : StackInGroupoids.Hom (groupSchemeActionProduct G M).X M.X)
        (k : StackInGroupoids.Hom (groupSchemeActionProduct G U[g,q,M]).X (twoFibreProductStack g q))
        (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct G U[g,q,M]).X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
          (k.vcomp π[g,q]) (K.projection.onProduct.vcomp j)) :=
      ((dmDerivedPullbackCompIso j K.projection.onProduct hM hGM hGU).symm ≪≫
        (dmEtaleDerivedTwoMorphism hM hGU w).symm ≪≫
        dmDerivedPullbackCompIso (X := M.X) (Y := twoFibreProductStack g q) (Z := (groupSchemeActionProduct G U[g,q,M]).X) π[g,q] k hM hU hGU).hom.app J ≫ (dmStackDerivedPullback k hU hGU).map c
    L.map dL.descentIso.hom ≫ face a.smul K.action.smul (cartesianSquareCell sq.action) =
      face pr[G,M] pr[G,U[g,q,M]] (cartesianSquareCell sq.projection) ≫ dR.descentIso.hom := by
  dsimp only
  rw [sq.projection_cell, sq.action_cell, dmCotangentActionDescent_descentIso]
  have hfaces := cotangentTrivialFaces (X := U[g,q,M]) (B := C) v hU hC hGU hGC R R' hf hv K.smul_rho
  have his := hfaces.1
  let f : StackOver.Hom C B := Over.homMk q hq
  have hg := equivariantSquare_product_fst (U := (U[g,q,M])) (M := M) (B := B) (C := C) f K.projection r v
  have step := relativeDmCotangentDescent_actionProduct (schemeOverStack G).toBase B.toBase
    hM hGM hU hGU hB hGB hC hGC g r.onProduct q (groupSchemeActionProductMap G f).left
    π[g,q] ρ[g,q] K.projection.onProduct v.onProduct (twoFibreProductComm (F := M.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor) (H := C.X.toSchPseudofunctor) g q) (eqc hg)
  have first := step pr[G,M] pr[G,C] pr[G,U[g,q,M]]
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) pr[G,M] ψ ≪≫ eqc r.onProduct_snd.symm)
    (eqc (groupSchemeActionProductMap_projections G f).2.symm)
    (eqc K.projection.onProduct_snd.symm) (eqc v.onProduct_snd.symm)
  have both := first a.smul K.action.smul
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ ≪≫ eqc (hi.trans r.onProduct_snd.symm))
    (eqc K.projection.smul_hom) (eqc (K.smul_rho.trans v.onProduct_snd.symm))
  have hc := K.smulCube_components (r.onProduct.vcomp pr[G,B]) v.onProduct pr[G,C]
    r.onProduct_snd.symm (hi.trans r.onProduct_snd.symm)
    v.onProduct_snd.symm (K.smul_rho.trans v.onProduct_snd.symm)
  have ready := both hc P P' R R'
  have last := ready dL.descentIso (dmCotangentTorusLinearization v hU hC hGU hGC R R' hf)
  have hh := last hm hfaces.2
  exact hh

end HodgeAtoms
