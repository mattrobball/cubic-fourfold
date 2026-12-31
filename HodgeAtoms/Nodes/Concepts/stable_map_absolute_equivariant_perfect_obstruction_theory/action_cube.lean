module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smul_cube
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u
attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

/-- The same product square works on the action face as on the projection
face, using the structural cell of the action on the universal curve. -/
theorem TwoFiberProductActionPackage.smulCube_of_projection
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
      (R : StackInGroupoids.Hom V C)
      (t₀ : (pr[G,M]).vcomp p = P) (t₁ : a.smul.vcomp p = P)
      (v₀ : (pr[G,U]).vcomp ρ = R) (v₁ : K.action.smul.vcomp ρ = R)
      (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : V.toSchPseudofunctor.obj T)
      {W : B.toSchPseudofunctor.obj T}
      (w : (q.app T).toFunctor.obj ((R.app T).toFunctor.obj z) ⟶ W)
      (E : (P.app T).toFunctor.obj ((K.projection.onProduct.app T).toFunctor.obj z) ⟶ W),
      (g.app T).toFunctor.map (cellAt (eqToHom K.projection.onProduct_snd.symm) T z) ≫
        cellAt (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (pr[G,M]) ψ ≪≫
          eqc t₀).hom T ((K.projection.onProduct.app T).toFunctor.obj z) ≫ E =
        z.snd.iso.hom ≫
          (q.app T).toFunctor.map (cellAt (eqToHom v₀) T z) ≫ w →
      (g.app T).toFunctor.map (cellAt (eqToHom K.projection.smul_hom) T z) ≫
        cellAt (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a.smul ψ ≪≫
          eqc t₁).hom T ((K.projection.onProduct.app T).toFunctor.obj z) ≫ E =
        ((K.action.smul.app T).toFunctor.obj z).iso.hom ≫
          (q.app T).toFunctor.map (cellAt (eqToHom v₁) T z) ≫ w := by
  intro π ρ U V P R t₀ t₁ v₀ v₁ T z W w E hp
  have atEq : ∀ {A B : SchPseudofunctor.{u}} {l m : A ⟶ B} (t : l = m)
      (L : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj L),
      cellAt (eqToHom t) L x =
        eqToHom (congrArg (fun y : A ⟶ B => (y.app L).toFunctor.obj x) t) := by
    intro A B l m t L x
    subst m
    rfl
  have atComp : ∀ {A B : SchPseudofunctor.{u}} {l m n : A ⟶ B}
      (i : l ≅ m) (j : m ≅ n) (L : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj L),
      cellAt (i ≪≫ j).hom L x = cellAt i.hom L x ≫ cellAt j.hom L x := by
    intros
    rfl
  simp only [atComp, eqToIso.hom, atEq] at hp ⊢
  obtain ⟨h, ha⟩ := K.smul_iso T z
  exact smulIso_projectionCube (g.app T).toFunctor (p.app T).toFunctor (q.app T).toFunctor
    (Cat.Hom.toNatIso (F := g.app T) (G := p.app T)
      ⟨ψ.hom.as.app T, ψ.inv.as.app T, congrArg (fun m => m.as.app T) ψ.hom_inv_id,
       congrArg (fun m => m.as.app T) ψ.inv_hom_id⟩)
    (congrArg (fun y => (y.app T).toFunctor.obj z) K.projection.onProduct_snd.symm)
    (K.smul_fst_coord T z)
    (congrArg (fun y => (y.app T).toFunctor.obj z) v₀)
    (congrArg (fun y => (y.app T).toFunctor.obj z) v₁)
    (congrArg (fun y => (y.app T).toFunctor.obj ((K.projection.onProduct.app T).toFunctor.obj z)) t₀)
    (congrArg (fun y => (y.app T).toFunctor.obj ((K.projection.onProduct.app T).toFunctor.obj z)) t₁)
    z.snd.iso.hom ((K.action.smul.app T).toFunctor.obj z).iso.hom w E h
    (K.smul_snd_coord T z) ha hp

end HodgeAtoms
