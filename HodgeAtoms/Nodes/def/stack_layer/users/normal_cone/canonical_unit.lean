module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

/-!
# The canonical unit isomorphism `h(id) ≅ Id`

There is a family of natural isomorphisms `ι_d : h(𝟙_A, 𝟙_B) ≅ 𝟭 [B/A]`, one for each morphism
`d : A ⟶ B` of sheaves of abelian groups, whose inverse sends a section `p` of the torsor `P` of an
object `(P, f)` to the class `[p, 0]` of the contracted product `P ×^{𝟙} A`.

This restates, on TauCeti's torsors, the project's old `canonical_unit` (there the push-forward
was a presheaf of anti-equivariant maps `P → A`, and `ι_d⁻¹ p` was the map with value `0` at `p`).
-/

public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- There is a family of natural isomorphisms `ι_d : h(𝟙, 𝟙) ≅ 𝟭 [B/A]` whose inverse sends each
section `p` of the torsor of an object to the class `[p, 0]` of the contracted product. -/
@[blueprint "def.stack_layer.users.normal_cone.canonical_unit"]
theorem QuotientObject.exists_canonical_pushforward_unit :
    ∃ (ι : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B),
        QuotientObject.pushforward (J := J) (𝟙 A) (𝟙 B) (by simp : d ≫ 𝟙 B = 𝟙 A ≫ d) ≅
          𝟭 (QuotientObject J A B d)),
      (∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (x : QuotientObject J A B d) (X : C)
        (p : x.torsor.sheaf.obj.obj (op X)),
        ((ι d).inv.app x).toIso.hom.hom.hom.app (op X) p =
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app (op X) p) := by
  classical
  let torsorHomToId : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A)) ⟶ x.torsor :=
    fun {A B} d x =>
      Sheaf.Torsor.mapLift (C := C) (J := J)
        (G := (abelianSheafToGrpSheaf J).obj A)
        (G' := (abelianSheafToGrpSheaf J).obj A)
        (P := x.torsor) (R := x.torsor)
        (φ := (abelianSheafToGrpSheaf J).map (𝟙 A)) (𝟙 x.torsor.sheaf) (by
        intro U g p
        simp)
  let torsorHomFromId : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      x.torsor ⟶ x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A)) :=
    fun {A B} d x =>
      { hom := x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))
        map_smul := by
          intro U g p
          simp }
  have toMap_toId : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
          (torsorHomToId d x).hom = 𝟙 x.torsor.sheaf := by
    intro A B d x
    dsimp [torsorHomToId]
    exact Sheaf.Torsor.toMap_mapLift _ _
  have toId_toMap : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      (torsorHomToId d x) ≫ (torsorHomFromId d x) =
        𝟙 (x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A))) := by
    intro A B d x
    apply Sheaf.Torsor.map_hom_ext
    change x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
        (torsorHomToId d x).hom ≫ (torsorHomFromId d x).hom =
      x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫ 𝟙 _
    calc
      _ = (x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
          (torsorHomToId d x).hom) ≫ (torsorHomFromId d x).hom := by
            simp [Category.assoc]
      _ = 𝟙 x.torsor.sheaf ≫ (torsorHomFromId d x).hom := by rw [toMap_toId]
      _ = x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫ 𝟙 _ := by
            simp [torsorHomFromId]
  let torsorIso : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      x.torsor.map ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≅ x.torsor :=
    fun {A B} d x =>
      { hom := torsorHomToId d x
        inv := torsorHomFromId d x
        hom_inv_id := toId_toMap d x
        inv_hom_id := by
          apply Sheaf.Torsor.hom_ext
          exact toMap_toId d x }
  let componentHom : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      (QuotientObject.pushforward (J := J) (𝟙 A) (𝟙 B)
        (by simp : d ≫ 𝟙 B = 𝟙 A ≫ d)).obj x ⟶ x :=
    fun {A B} d x =>
      { toIso := torsorIso d x
        compatible := by
          let φ := (abelianSheafToGrpSheaf J).map (𝟙 A)
          let M := x.torsor.map φ
          let comm : d ≫ 𝟙 B = 𝟙 A ≫ d := by simp
          intro X q
          refine Eq.trans ?_ (QuotientObject.pushforwardToB_def (𝟙 A) (𝟙 B) comm x X q).symm
          apply (Classical.choose_spec
            (x.exists_unique_pushforward_toB (𝟙 A) (𝟙 B) comm X q)).2
          intro Y g p ν hq
          have h₀ := toMap_toId d x
          have h₁ : (torsorHomToId d x).hom.hom.app (op Y)
              (M.sheaf.obj.map g.op q) =
              abelianSheafToGrpSheafObjEquiv A (op Y) (Multiplicative.ofAdd ν) • p := by
            calc
              _ = (torsorHomToId d x).hom.hom.app (op Y)
                  (abelianSheafToGrpSheafObjEquiv A (op Y) (Multiplicative.ofAdd ν) •
                    (x.torsor.toMap φ).hom.app (op Y) p) := by rw [hq]
              _ = abelianSheafToGrpSheafObjEquiv A (op Y) (Multiplicative.ofAdd ν) •
                  (torsorHomToId d x).hom.hom.app (op Y)
                    ((x.torsor.toMap φ).hom.app (op Y) p) :=
                    (torsorHomToId d x).map_smul _ _ _
              _ = abelianSheafToGrpSheafObjEquiv A (op Y) (Multiplicative.ofAdd ν) • p := by
                    congr 1
                    have h := congrArg (fun k => k.hom.app (op Y) p) h₀
                    simpa using h
          calc
            B.obj.map g.op (x.toB X ((torsorHomToId d x).hom.hom.app (op X) q)) =
                x.toB Y (x.torsor.sheaf.obj.map g.op
                  ((torsorHomToId d x).hom.hom.app (op X) q)) :=
              x.toB_natural g _
            _ = x.toB Y ((torsorHomToId d x).hom.hom.app (op Y)
                (M.sheaf.obj.map g.op q)) := by
              exact congrArg (x.toB Y)
                (NatTrans.naturality_apply (torsorHomToId d x).hom.hom g.op q).symm
            _ = d.hom.app (op Y) ν + x.toB Y p := by
              rw [h₁]
              exact x.equivariant Y ν p
            _ = _ := by simp [add_comm]
      }
  let componentInv : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      x ⟶ (QuotientObject.pushforward (J := J) (𝟙 A) (𝟙 B)
        (by simp : d ≫ 𝟙 B = 𝟙 A ≫ d)).obj x :=
    fun {A B} d x =>
      { toIso := (torsorIso d x).symm
        compatible := by
          intro X p
          have hc := (componentHom d x).compatible X
            ((torsorHomFromId d x).hom.hom.app (op X) p)
          have hp : (torsorHomToId d x).hom.hom.app (op X)
              ((torsorHomFromId d x).hom.hom.app (op X) p) = p := by
            simpa using congrArg (fun k => k.hom.app (op X) p) (toMap_toId d x)
          change x.toB X
              ((torsorHomToId d x).hom.hom.app (op X)
                ((torsorHomFromId d x).hom.hom.app (op X) p)) = _ at hc
          rw [hp] at hc
          exact hc.symm }
  let componentIso : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
      (x : QuotientObject J A B d),
      (QuotientObject.pushforward (J := J) (𝟙 A) (𝟙 B)
        (by simp : d ≫ 𝟙 B = 𝟙 A ≫ d)).obj x ≅ x :=
    fun {A B} d x =>
      { hom := componentHom d x
        inv := componentInv d x
        hom_inv_id := by
          apply QuotientIso.ext
          apply Iso.ext
          exact (torsorIso d x).hom_inv_id
        inv_hom_id := by
          apply QuotientIso.ext
          apply Iso.ext
          exact (torsorIso d x).inv_hom_id }
  let ι : ∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B),
      QuotientObject.pushforward (J := J) (𝟙 A) (𝟙 B)
          (by simp : d ≫ 𝟙 B = 𝟙 A ≫ d) ≅ 𝟭 (QuotientObject J A B d) :=
    fun {A B} d =>
      NatIso.ofComponents (fun x => componentIso d x) (by
        intro x y f
        apply QuotientIso.ext
        apply Iso.ext
        apply Sheaf.Torsor.map_hom_ext
        ext U p
        have h₀ := toMap_toId d x
        have h₁ := toMap_toId d y
        change (torsorHomToId d y).hom.hom.app U
              ((f.pushforwardCarrierMap (𝟙 A)).hom.hom.app U
                ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app U p)) =
            f.toIso.hom.hom.hom.app U
              ((torsorHomToId d x).hom.hom.app U
                ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app U p))
        have h₂' : (f.pushforwardCarrierMap (𝟙 A)).hom.hom.app U
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app U p) =
            (y.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app U
              (f.toIso.hom.hom.hom.app U p) := by
          have h₂ : x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) ≫
              (f.pushforwardCarrierMap (𝟙 A)).hom = f.toIso.hom.hom ≫
                y.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A)) := by
            dsimp only [QuotientIso.pushforwardCarrierMap]
            exact Sheaf.Torsor.toMap_mapLift _ _
          exact congrArg (fun k => k.hom.app U p) h₂
        rw [h₂']
        have h₁' : (torsorHomToId d y).hom.hom.app U
            ((y.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app U
              (f.toIso.hom.hom.hom.app U p)) = f.toIso.hom.hom.hom.app U p := by
          simpa using
            congrArg (fun k => k.hom.app U (f.toIso.hom.hom.hom.app U p)) h₁
        have h₀' : (torsorHomToId d x).hom.hom.app U
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map (𝟙 A))).hom.app U p) = p := by
          simpa using congrArg (fun k => k.hom.app U p) h₀
        rw [h₁']
        exact congrArg (f.toIso.hom.hom.hom.app U) h₀'.symm)
  refine ⟨ι, ?_⟩
  intro A B d x X p
  change (componentInv d x).toIso.hom.hom.hom.app (op X) p = _
  rfl

end HodgeAtoms.Stack
