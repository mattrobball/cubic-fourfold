module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import Mathlib.CategoryTheory.Discrete.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N)
  (U : C) (a : O.obj.obj (op U))

/-- The scalar pushforward of the trivial quotient object at `b` along multiplication by `a` is
the trivial quotient object at the image of `b`, with the induced map on sections. -/
theorem quotientPicardLinear_trivial_scalar_iso
    (b : (((SheafOfModules.toSheaf (ringCatSheaf O)).obj N).over U).obj.obj
      (op (Over.mk (𝟙 U)))) :
    ∃ e : (moduleScalar d U a).obj
          (trivialQuotientObject J
            ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
            ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U b) ≅
        trivialQuotientObject J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U
          ((_root_.SheafOfModules.sliceSMul N U a).hom.app (op (Over.mk (𝟙 U))) b),
      (∀ (W : Over U)
        (p : (trivialQuotientObject J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U b).torsor.sheaf.obj.obj (op W)),
        e.hom.toIso.hom.hom.hom.app (op W)
          (moduleScalarGen d U a
            (trivialQuotientObject J
              ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
              ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U b) W p) =
          (((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M U a)).hom.app (op W)) p) ∧
      (∀ (W : Over U)
        (c : (((SheafOfModules.toSheaf (ringCatSheaf O)).obj M).over U).obj.obj (op W)),
        e.hom.toIso.hom.hom.hom.app (op W)
          (moduleScalarGen d U a
            (trivialQuotientObject J
              ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M)
              ((SheafOfModules.toSheaf (ringCatSheaf O)).obj N)
              ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U b) W
            (abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf (ringCatSheaf O)).obj M).over U) (op W)
              (Multiplicative.ofAdd c))) =
        abelianSheafToGrpSheafObjEquiv
          (((SheafOfModules.toSheaf (ringCatSheaf O)).obj M).over U) (op W)
          (Multiplicative.ofAdd
            ((_root_.SheafOfModules.sliceSMul M U a).hom.app (op W) c))) := by
  let F := SheafOfModules.toSheaf (ringCatSheaf O)
  let A : Sheaf J AddCommGrpCat.{w} := F.obj M
  let B : Sheaf J AddCommGrpCat.{w} := F.obj N
  let δ : A ⟶ B := F.map d
  let x : sliceQuotientObjects J A B δ U :=
    trivialQuotientObject J A B δ U b
  let φ₀ : A.over U ⟶ A.over U := _root_.SheafOfModules.sliceSMul M U a
  let φ₁ : B.over U ⟶ B.over U := _root_.SheafOfModules.sliceSMul N U a
  let b' : (B.over U).obj.obj (op (Over.mk (𝟙 U))) :=
    φ₁.hom.app (op (Over.mk (𝟙 U))) b
  let y : sliceQuotientObjects J A B δ U :=
    trivialQuotientObject J A B δ U b'
  let dU : A.over U ⟶ B.over U := (J.overPullback AddCommGrpCat U).map δ
  have hcomm0 : dU ≫ φ₁ = φ₀ ≫ dU := by
    dsimp only [dU, φ₀, φ₁, A, B, δ, F]
    exact sliceSMul_comm d U a
  let G : Sheaf (J.over U) GrpCat.{w} :=
    (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let fG : G ⟶ G := (abelianSheafToGrpSheaf (J.over U)).map φ₀
  let D := Discrete Unit
  let S : D ⥤ sliceQuotientObjects J A B δ U :=
    Discrete.functor (fun _ : Unit => x)
  let T : D ⥤ sliceQuotientObjects J A B δ U :=
    Discrete.functor (fun _ : Unit => y)
  let t : ∀ (d : D) (X : Over U),
      (S.obj d).torsor.sheaf.obj.obj (op X) →
      (T.obj d).torsor.sheaf.obj.obj (op X) :=
    fun _ X p => fG.hom.app (op X) p
  have t_res : ∀ (d : D) {X Y : Over U} (g : Y ⟶ X)
      (p : (S.obj d).torsor.sheaf.obj.obj (op X)),
      (T.obj d).torsor.sheaf.obj.map g.op (t d X p) =
        t d Y ((S.obj d).torsor.sheaf.obj.map g.op p) := by
    intro d X Y g p
    dsimp only [t]
    exact (NatTrans.naturality_apply fG.hom g.op p).symm
  have t_smul : ∀ (d : D) (X : Over U)
      (c : (A.over U).obj.obj (op X))
      (p : (S.obj d).torsor.sheaf.obj.obj (op X)),
      t d X (abelianSheafToGrpSheafObjEquiv (A.over U) (op X)
          (Multiplicative.ofAdd c) • p) =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op X)
          (Multiplicative.ofAdd (φ₀.hom.app (op X) c)) • t d X p := by
    intro d X c p
    let pG : G.obj.obj (op X) := p
    change (((abelianSheafToGrpSheaf (J.over U)).map φ₀).hom.app (op X))
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op X)
          (Multiplicative.ofAdd c) * pG) =
      abelianSheafToGrpSheafObjEquiv (A.over U) (op X)
          (Multiplicative.ofAdd (φ₀.hom.app (op X) c)) *
        (((abelianSheafToGrpSheaf (J.over U)).map φ₀).hom.app (op X)) pG
    exact map_mul (ConcreteCategory.hom
      (((abelianSheafToGrpSheaf (J.over U)).map φ₀).hom.app (op X))) _ _
  have t_toB : ∀ (d : D) (X : Over U)
      (p : (S.obj d).torsor.sheaf.obj.obj (op X)),
      (T.obj d).toB X (t d X p) =
        φ₁.hom.app (op X) ((S.obj d).toB X p) := by
    intro d X p
    obtain ⟨c, rfl⟩ :=
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op X)).surjective p
    change (trivialQuotientObject J A B δ U b').toB X
        ((((abelianSheafToGrpSheaf (J.over U)).map φ₀).hom.app (op X))
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op X)
            (Multiplicative.ofAdd c))) =
      φ₁.hom.app (op X) ((trivialQuotientObject J A B δ U b).toB X
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op X)
          (Multiplicative.ofAdd c)))
    rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
    change dU.hom.app (op X) (φ₀.hom.app (op X) c) +
          (B.over U).obj.map (Over.homMk X.hom (by simp)).op b' =
        φ₁.hom.app (op X)
          (dU.hom.app (op X) c +
            (B.over U).obj.map (Over.homMk X.hom (by simp)).op b)
    have hc : φ₁.hom.app (op X) (dU.hom.app (op X) c) =
        dU.hom.app (op X) (φ₀.hom.app (op X) c) := by
      have h := congrArg (fun ψ : A.over U ⟶ B.over U =>
        ψ.hom.app (op X) c) hcomm0
      change φ₁.hom.app (op X) (dU.hom.app (op X) c) =
        dU.hom.app (op X) (φ₀.hom.app (op X) c) at h
      exact h
    have hn : (B.over U).obj.map (Over.homMk X.hom (by simp)).op b' =
        φ₁.hom.app (op X)
          ((B.over U).obj.map (Over.homMk X.hom (by simp)).op b) := by
      dsimp only [b']
      exact (NatTrans.naturality_apply φ₁.hom
        (Over.homMk X.hom (by simp)).op b).symm
    rw [map_add, hc, ← hn]
  have t_map : ∀ {d₁ d₂ : D} (f : d₁ ⟶ d₂) (X : Over U)
      (p : (S.obj d₁).torsor.sheaf.obj.obj (op X)),
      (T.map f).toIso.hom.hom.hom.app (op X) (t d₁ X p) =
        t d₂ X ((S.map f).toIso.hom.hom.hom.app (op X) p) := by
    intro d₁ d₂ f X p
    have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
    subst hd
    have hf : f = 𝟙 d₁ := Subsingleton.elim f (𝟙 d₁)
    subst hf
    rw [S.map_id, T.map_id]
    rfl
  obtain ⟨ρ, hρ⟩ :=
    QuotientObject.exists_pushforward_iso_of_sections
      (J := J.over U) (A := A.over U) (B := B.over U)
      (A' := A.over U) (B' := B.over U) (d := dU) (d' := dU)
      φ₀ φ₁ hcomm0 S T t t_res t_smul t_toB t_map
  let x0 : D := Discrete.mk ()
  let e : (moduleScalar d U a).obj x ≅ y :=
    { hom := ρ.hom.app x0
      inv := Groupoid.inv (ρ.hom.app x0)
      hom_inv_id := Groupoid.comp_inv (ρ.hom.app x0)
      inv_hom_id := Groupoid.inv_comp (ρ.hom.app x0) }
  have hformula : ∀ (W : Over U)
      (p : (trivialQuotientObject J A B δ U b).torsor.sheaf.obj.obj (op W)),
      e.hom.toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d U a x W p) =
      (((abelianSheafToGrpSheaf (J.over U)).map φ₀).hom.app (op W)) p := by
    intro W p
    have h := hρ x0 W p
    dsimp only [e, t, S, x0, moduleScalarGen, Discrete.functor_obj_eq_as] at h ⊢
    exact h
  refine ⟨e, ?_, ?_⟩
  · intro W p
    exact hformula W p
  · intro W c
    have h1 := hformula W
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
        (Multiplicative.ofAdd c))
    have h2 := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv
      φ₀ (op W) (Multiplicative.ofAdd c)
    dsimp only [φ₀] at h2 ⊢
    exact h1.trans h2

end HodgeAtoms.Stack
