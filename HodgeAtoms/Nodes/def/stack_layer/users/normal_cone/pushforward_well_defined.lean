module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map

/-!
# The map to `B'` on the push-forward of an object of `[B/A]` is well defined

Let `φ = (φ₀, φ₁)` be a chain map from `d : A ⟶ B` to `d' : A' ⟶ B'` and `(P, f)` an object of
`[B/A]`. The push-forward torsor is TauCeti's contracted product `P ×^A A'`
(`CategoryTheory.Sheaf.Torsor.map` along the morphism of group sheaves underlying `φ₀`), with
the equivariant map `p ↦ [p, 0]` (`Sheaf.Torsor.toMap`). Every section of `P ×^A A'` is locally
of the form `ν • [p, 0]`, and the rule `ν • [p, 0] ↦ φ₁(f p) + d' ν` defines a unique section of
`B'`.

This restates, on the TauCeti torsors, the project's old `pushforward_well_defined` (whose
push-forward was the project's own presheaf of anti-equivariant maps `P → A'`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- For a chain map `(φ₀, φ₁)` from `d` to `d'` and an object `(P, f)` of `[B/A]`, every section
`q` of the push-forward `P ×^A A'` over `X` determines a unique `b ∈ B'(X)` such that
`b|_Y = φ₁(f p) + d' ν` whenever `g : Y ⟶ X`, `p ∈ P(Y)`, `ν ∈ A'(Y)` and `q|_Y = ν • [p, 0]`. -/
@[blueprint "def.stack_layer.users.normal_cone.pushforward_well_defined"]
theorem QuotientObject.exists_unique_pushforward_toB {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d)
    (X : C) (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)) :
    ∃! b : B'.obj.obj (op X), ∀ ⦃Y : C⦄ (g : Y ⟶ X) (p : x.torsor.sheaf.obj.obj (op Y))
      (ν : A'.obj.obj (op Y)),
      (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.map g.op q =
        abelianSheafToGrpSheafObjEquiv A' (op Y) (Multiplicative.ofAdd ν) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op Y) p →
      B'.obj.map g.op b = φ₁.hom.app (op Y) (x.toB Y p) + d'.hom.app (op Y) ν := by
  classical
  let φ := (abelianSheafToGrpSheaf J).map φ₀
  let M := x.torsor.map φ
  let t := x.torsor.toMap φ
  let e : ∀ Y : C, Multiplicative (A'.obj.obj (op Y)) ≃* _ := fun Y =>
    abelianSheafToGrpSheafObjEquiv A' (op Y)
  let v : ∀ Y : C, x.torsor.sheaf.obj.obj (op Y) → A'.obj.obj (op Y) → B'.obj.obj (op Y) :=
    fun Y p ν => φ₁.hom.app (op Y) (x.toB Y p) + d'.hom.app (op Y) ν
  -- the value does not depend on the presentation `ν • [p, 0]`
  have vi : ∀ (Y : C) (p p' : x.torsor.sheaf.obj.obj (op Y)) (ν ν' : A'.obj.obj (op Y)),
      e Y (Multiplicative.ofAdd ν) • t.hom.app (op Y) p =
        e Y (Multiplicative.ofAdd ν') • t.hom.app (op Y) p' → v Y p ν = v Y p' ν' := by
    intro Y p p' ν ν' h
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf J).obj A).obj.obj (op Y)) p p'
    obtain ⟨α, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op Y)).surjective a
    rw [Sheaf.Torsor.toMap_smul, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      smul_smul, ← map_mul] at h
    have h2 := (M.smul_left_injective _ h)
    have h3 : ν = ν' + φ₀.hom.app (op Y) α.toAdd := by
      have := congrArg Multiplicative.toAdd ((e Y).injective h2)
      exact this
    have hc := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op Y)) comm) α.toAdd
    change φ₁.hom.app _ (d.hom.app _ α.toAdd) = d'.hom.app _ (φ₀.hom.app _ α.toAdd) at hc
    have heq := x.equivariant Y α.toAdd p
    simp only [ofAdd_toAdd] at heq
    dsimp only [v]
    rw [heq, h3, (φ₁.hom.app _).hom.map_add, (d'.hom.app _).hom.map_add, hc]
    abel
  -- the relation and the value commute with restriction
  have rn : ∀ (Y Z : C) (f : Z ⟶ Y) (r : M.sheaf.obj.obj (op Y)) (p : x.torsor.sheaf.obj.obj (op Y))
      (ν : A'.obj.obj (op Y)), r = e Y (Multiplicative.ofAdd ν) • t.hom.app (op Y) p →
      M.sheaf.obj.map f.op r = e Z (Multiplicative.ofAdd (A'.obj.map f.op ν)) •
        t.hom.app (op Z) (x.torsor.sheaf.obj.map f.op p) := by
    rintro Y Z f r p ν rfl
    rw [M.map_smul, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    congr 1
    exact (NatTrans.naturality_apply t.hom f.op p).symm
  have vn : ∀ (Y Z : C) (f : Z ⟶ Y) (p : x.torsor.sheaf.obj.obj (op Y)) (ν : A'.obj.obj (op Y)),
      B'.obj.map f.op (v Y p ν) = v Z (x.torsor.sheaf.obj.map f.op p) (A'.obj.map f.op ν) := by
    intro Y Z f p ν
    have hφ := ConcreteCategory.congr_hom (φ₁.hom.naturality f.op) (x.toB Y p)
    have hd := ConcreteCategory.congr_hom (d'.hom.naturality f.op) ν
    change φ₁.hom.app _ (B.obj.map f.op (x.toB Y p)) = B'.obj.map f.op (φ₁.hom.app _ (x.toB Y p)) at hφ
    change d'.hom.app _ (A'.obj.map f.op ν) = B'.obj.map f.op (d'.hom.app _ ν) at hd
    dsimp only [v]
    rw [(B'.obj.map _).hom.map_add, ← hφ, ← hd, x.toB_natural]
  -- every section is `ν • [p, 0]` for any given `p`
  have ex : ∀ (Y : C) (r : M.sheaf.obj.obj (op Y)) (p : x.torsor.sheaf.obj.obj (op Y)),
      ∃ ν : A'.obj.obj (op Y), r = e Y (Multiplicative.ofAdd ν) • t.hom.app (op Y) p := by
    intro Y r p
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf J).obj A').obj.obj (op Y)) (t.hom.app (op Y) p) r
    obtain ⟨ν, rfl⟩ := (e Y).surjective g
    exact ⟨ν.toAdd, hg.symm⟩
  have restr : ∀ (Y Z : C) (g : Y ⟶ X) (f : Z ⟶ Y) (p : x.torsor.sheaf.obj.obj (op Y))
      (ν : A'.obj.obj (op Y)), M.sheaf.obj.map g.op q = e Y (Multiplicative.ofAdd ν) •
        t.hom.app (op Y) p →
      M.sheaf.obj.map (f ≫ g).op q = e Z (Multiplicative.ofAdd (A'.obj.map f.op ν)) •
        t.hom.app (op Z) (x.torsor.sheaf.obj.map f.op p) := by
    intro Y Z g f p ν h
    rw [op_comp, Functor.map_comp, types_comp_apply]
    exact rn Y Z f _ p ν h
  -- a covering sieve of `X` on which `P` has sections
  let S : Sieve X := Sieve.ofObjects
    (fun U : {U : C // Nonempty (x.torsor.sheaf.obj.obj (op U))} ↦ U.1) X
  have hS : S ∈ J X := x.torsor.coversTop X
  have hl : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → Nonempty (x.torsor.sheaf.obj.obj (op Y)) := by
    rintro Y f ⟨⟨W, ⟨w⟩⟩, ⟨h⟩⟩
    exact ⟨x.torsor.sheaf.obj.map h.op w⟩
  let p : ∀ (Y : C) (f : Y ⟶ X), S f → x.torsor.sheaf.obj.obj (op Y) :=
    fun Y f hf => Classical.choice (hl f hf)
  let ν : ∀ (Y : C) (f : Y ⟶ X), S f → A'.obj.obj (op Y) :=
    fun Y f hf => Classical.choose (ex Y (M.sheaf.obj.map f.op q) (p Y f hf))
  have hν : ∀ (Y : C) (f : Y ⟶ X) (hf : S f), M.sheaf.obj.map f.op q =
      e Y (Multiplicative.ofAdd (ν Y f hf)) • t.hom.app (op Y) (p Y f hf) :=
    fun Y f hf => Classical.choose_spec (ex Y (M.sheaf.obj.map f.op q) (p Y f hf))
  let F := B'.obj ⋙ forget AddCommGrpCat.{w}
  have hF : Presieve.IsSheaf J F := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj B').property
  let fam : Presieve.FamilyOfElements F S.arrows := fun Y f hf => v Y (p Y f hf) (ν Y f hf)
  have ht : fam.Compatible := (Presieve.compatible_iff_sieveCompatible fam).mpr (by
    intro Y Z f g hf
    change v Z (p Z (g ≫ f) (S.downward_closed hf g)) (ν Z (g ≫ f) (S.downward_closed hf g)) =
      B'.obj.map g.op (v Y (p Y f hf) (ν Y f hf))
    rw [vn]
    exact vi Z _ _ _ _ ((hν Z (g ≫ f) (S.downward_closed hf g)).symm.trans (restr Y Z f g _ _ (hν Y f hf))))
  obtain ⟨b, hb, -⟩ := hF S hS fam ht
  have hbr : ∀ (Y : C) (f : Y ⟶ X) (hf : S f),
      B'.obj.map f.op b = v Y (p Y f hf) (ν Y f hf) := fun Y f hf => hb f hf
  have all : ∀ ⦃Y : C⦄ (g : Y ⟶ X) (p' : x.torsor.sheaf.obj.obj (op Y))
      (ν' : A'.obj.obj (op Y)), M.sheaf.obj.map g.op q =
        e Y (Multiplicative.ofAdd ν') • t.hom.app (op Y) p' →
      B'.obj.map g.op b = v Y p' ν' := by
    intro Y g p' ν' h
    apply (hF (S.pullback g) (J.pullback_stable g hS)).isSeparatedFor.ext
    intro Z f hf
    change B'.obj.map f.op (B'.obj.map g.op b) = B'.obj.map f.op (v Y p' ν')
    have hc : B'.obj.map f.op (B'.obj.map g.op b) = B'.obj.map (f ≫ g).op b := by
      change (B'.obj.map g.op ≫ B'.obj.map f.op) b = _
      rw [← B'.obj.map_comp, ← op_comp]
    rw [hc, hbr Z (f ≫ g) hf, vn]
    exact vi Z _ _ _ _ ((hν Z (f ≫ g) hf).symm.trans (restr Y Z g f p' ν' h))
  refine ⟨b, all, ?_⟩
  intro c hc
  apply (hF S hS).isSeparatedFor.ext
  intro Y f hf
  change B'.obj.map f.op c = B'.obj.map f.op b
  exact (hc f (p Y f hf) (ν Y f hf) (hν Y f hf)).trans (hbr Y f hf).symm

end HodgeAtoms.Stack
