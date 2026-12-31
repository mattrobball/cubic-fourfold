module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack.api

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}

/-- An equivariant map of torsor sections over a chain map, compatible with the
maps to the target sheaves, extends uniquely to an isomorphism from the
push-forward of the source quotient object to the target quotient object: a map
of torsors over the same base is an isomorphism. -/
theorem QuotientObject.pushforwardIsoOfMap {φ₀ : A ⟶ A'} {φ₁ : B ⟶ B'}
    (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d) (y : QuotientObject J A' B' d')
    (F : x.torsor.sheaf ⟶ y.torsor.sheaf)
    (hF : ∀ (X : C) (a : A.obj.obj (op X)) (p : x.torsor.sheaf.obj.obj (op X)),
      F.hom.app (op X) (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • p) =
        abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd (φ₀.hom.app (op X) a)) •
          F.hom.app (op X) p)
    (hB : ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
      y.toB X (F.hom.app (op X) p) = φ₁.hom.app (op X) (x.toB X p)) :
    ∃ e : QuotientObject.pushforwardObj φ₀ φ₁ comm x ≅ y,
      ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
        e.hom.toIso.hom.hom.hom.app (op X)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p) =
          F.hom.app (op X) p := by
  have hF' : ∀ (U : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf J).obj A).obj.obj U)
      (p : x.torsor.sheaf.obj.obj U),
      F.hom.app U (g • p) =
        ((abelianSheafToGrpSheaf J).map φ₀).hom.app U g • F.hom.app U p := by
    intro U g p
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A U).surjective g
    rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
    exact hF U.unop a.toAdd p
  have hΦ : ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
      (x.torsor.mapLift F hF').hom.hom.app (op X)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op X) p) =
        F.hom.app (op X) p :=
    fun X p => congrArg (fun k => k.hom.app (op X) p) (Sheaf.Torsor.toMap_mapLift F hF')
  have hcompat : ∀ (X : C)
      (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)),
      y.toB X ((x.torsor.mapLift F hF').hom.hom.app (op X) q) =
        (QuotientObject.pushforwardObj φ₀ φ₁ comm x).toB X q := by
    intro X q
    have hspec : ∀ ⦃Y : C⦄ (g : Y ⟶ X) (p : x.torsor.sheaf.obj.obj (op Y))
        (ν : A'.obj.obj (op Y)),
        (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.map g.op q =
          abelianSheafToGrpSheafObjEquiv A' (op Y) (Multiplicative.ofAdd ν) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op Y) p →
        B'.obj.map g.op (y.toB X ((x.torsor.mapLift F hF').hom.hom.app (op X) q)) =
          φ₁.hom.app (op Y) (x.toB Y p) + d'.hom.app (op Y) ν := by
      intro Y g p ν hq
      rw [y.toB_natural g, ← NatTrans.naturality_apply (x.torsor.mapLift F hF').hom.hom g.op q,
        hq, (x.torsor.mapLift F hF').map_smul, hΦ, y.equivariant, hB]
      exact add_comm _ _
    have hchoose := Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)
    exact (hchoose.2 _ hspec).trans
      (QuotientObject.pushforwardToB_def φ₀ φ₁ comm x X q).symm
  have eΦ : IsIso (x.torsor.mapLift F hF') := inferInstance
  set Φiso : x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀) ≅ y.torsor :=
    @asIso _ _ _ _ _ eΦ with hΦiso
  refine ⟨⟨⟨Φiso, fun X q => hcompat X q⟩,
    ⟨Φiso.symm, fun X q => ?_⟩, ?_, ?_⟩, fun X p => hΦ X p⟩
  · have h := hcompat X (Φiso.symm.hom.hom.hom.app (op X) q)
    have h2 : (x.torsor.mapLift F hF').hom.hom.app (op X)
        (Φiso.symm.hom.hom.hom.app (op X) q) = q :=
      congrArg (fun k => k.hom.hom.app (op X) q) Φiso.inv_hom_id
    rw [h2] at h
    exact h.symm
  · apply QuotientIso.ext
    exact Iso.ext Φiso.hom_inv_id
  · apply QuotientIso.ext
    exact Iso.ext Φiso.inv_hom_id

end HodgeAtoms.Stack
