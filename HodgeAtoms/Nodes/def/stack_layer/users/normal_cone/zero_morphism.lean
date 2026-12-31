module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_examples_public.trivialQuotientObject_exists

/-!
# The zero chain map induces a constant functor on fibres

For morphisms `d : A ⟶ B` and `d' : A' ⟶ B'` of sheaves of abelian groups and an object `U` of the
site, the functor `[B/A](U) ⥤ [B'/A'](U)` of the zero chain map (`QuotientObject.pushforward` on
the slice site `J.over U`) is isomorphic to the constant functor at the trivial object `τ_0` of
`[B'/A'](U)` chosen by `trivialQuotientObject_exists`.

This restates, on TauCeti's torsors, the project's old `zero_morphism`.
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The functor on `U`-fibres of the zero chain map from `d` to `d'` is isomorphic to the constant
functor at the trivial object `τ_0` of `[B'/A'](U)` chosen by `trivialQuotientObject_exists`. -/
@[blueprint "def.stack_layer.users.normal_cone.zero_morphism"]
theorem QuotientObject.pushforward_zero {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)] :
    let z := Classical.choose (trivialQuotientObject_exists J A' B' d' U 0)
    Nonempty (QuotientObject.pushforward (J := J.over U)
        (0 : A.over U ⟶ A'.over U) (0 : B.over U ⟶ B'.over U)
        (by simp : ((J.overPullback AddCommGrpCat U).map d) ≫ 0 =
          0 ≫ ((J.overPullback AddCommGrpCat U).map d')) ≅ (Functor.const _).obj z) := by
  classical
  intro z
  obtain ⟨e, he⟩ := Classical.choose_spec
    (trivialQuotientObject_exists J A' B' d' U 0)
  let G := (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let G' := (abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)
  let T := Sheaf.Torsor.trivial G'
  let φ := (abelianSheafToGrpSheaf (J.over U)).map
    (0 : A.over U ⟶ A'.over U)
  let u (x : sliceQuotientObjects J A B d U) :
      x.torsor.sheaf ⟶ T.sheaf :=
    ObjectProperty.homMk
      { app W := ↾fun (_p : x.torsor.sheaf.obj.obj W) => (1 : G'.obj.obj W)
        naturality X Y f := by
          ext p
          change (1 : G'.obj.obj Y) = (G'.obj.map f) (1 : G'.obj.obj X)
          simp }
  have hu (x : sliceQuotientObjects J A B d U)
      (W : (Over U)ᵒᵖ) (g : G.obj.obj W) (p : x.torsor.sheaf.obj.obj W) :
      (u x).hom.app W (g • p) = φ.hom.app W g • (u x).hom.app W p := by
    have hφ : φ.hom.app W g = 1 := by
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) W).surjective g
      rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
      simp
    rw [hφ, one_smul]
    change (1 : G'.obj.obj W) = 1
    rfl
  let φ₀ : A.over U ⟶ A'.over U := 0
  let φ₁ : B.over U ⟶ B'.over U := 0
  let comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d') := by simp [φ₀, φ₁]
  let lift (x : sliceQuotientObjects J A B d U) : x.torsor.map φ ⟶ T :=
    x.torsor.mapLift (φ := φ) (u x) (hu x)
  let objIso (x : sliceQuotientObjects J A B d U) :
      QuotientIso (QuotientObject.pushforwardObj φ₀ φ₁ comm x) z := by
    let liftIsoInst : IsIso (lift x) := IsGroupoid.all_isIso (lift x)
    let liftInv := Classical.choose liftIsoInst.out
    have hlift : lift x ≫ liftInv = 𝟙 _ := (Classical.choose_spec liftIsoInst.out).1
    have hInv : liftInv ≫ lift x = 𝟙 _ := (Classical.choose_spec liftIsoInst.out).2
    let liftIso : x.torsor.map φ ≅ T := ⟨lift x, liftInv, hlift, hInv⟩
    refine ⟨liftIso ≪≫ e, ?_⟩
    intro X q
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def φ₀ φ₁ comm x X q).symm
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)).2
    intro Y g p a hq
    let ψ := (liftIso ≪≫ e).hom
    have hbase : ψ.hom.hom.app (op Y)
        ((x.torsor.toMap φ).hom.app (op Y) p) =
        e.hom.hom.hom.app (op Y) (1 : G'.obj.obj (op Y)) := by
      change e.hom.hom.hom.app (op Y)
          ((lift x).hom.hom.app (op Y) ((x.torsor.toMap φ).hom.app (op Y) p)) = _
      congr 1
      exact congrArg (fun k => k.hom.app (op Y) p)
        (Sheaf.Torsor.toMap_mapLift (u x) (hu x))
    calc
      (B'.over U).obj.map g.op (z.toB X (ψ.hom.hom.app (op X) q)) =
          z.toB Y (ψ.hom.hom.app (op Y)
            ((x.torsor.map φ).sheaf.obj.map g.op q)) := by
        rw [z.toB_natural g]
        congr 1
        exact (NatTrans.naturality_apply ψ.hom.hom g.op q).symm
      _ = z.toB Y (ψ.hom.hom.app (op Y)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Y)
            (Multiplicative.ofAdd a) • (x.torsor.toMap φ).hom.app (op Y) p)) := by
        rw [hq]
      _ = z.toB Y (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Y)
          (Multiplicative.ofAdd a) • ψ.hom.hom.app (op Y)
            ((x.torsor.toMap φ).hom.app (op Y) p)) := by
        rw [ψ.map_smul]
      _ = φ₁.hom.app (op Y) (x.toB Y p) +
          ((J.overPullback AddCommGrpCat U).map d').hom.app (op Y) a := by
        rw [hbase]
        rw [← e.hom.map_smul (op Y)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op Y) (Multiplicative.ofAdd a))
          (1 : G'.obj.obj (op Y))]
        let ν := abelianSheafToGrpSheafObjEquiv (A'.over U) (op Y)
          (Multiplicative.ofAdd a)
        have hunit : ν • (1 : G'.obj.obj (op Y)) = ν := by
          calc
            ν • (1 : G'.obj.obj (op Y)) = ν * 1 := rfl
            _ = ν := mul_one _
        change z.toB Y (e.hom.hom.hom.app (op Y)
          (ν • (1 : G'.obj.obj (op Y)))) = _
        rw [hunit]
        simpa [z, φ₁] using he Y a
  have h : QuotientObject.pushforward (J := J.over U) φ₀ φ₁ comm ≅
      (Functor.const _).obj z := by
    refine NatIso.ofComponents (fun x =>
      (Groupoid.isoEquivHom (QuotientObject.pushforwardObj φ₀ φ₁ comm x) z).symm
        (objIso x)) ?_
    intro x y f
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    dsimp [QuotientObject.pushforward, objIso]
    ext W p
    have hkey : (f.pushforwardCarrierMap φ₀).hom.hom.app W
        ((x.torsor.toMap φ).hom.app W p) =
        (y.torsor.toMap φ).hom.app W
          (f.toIso.hom.hom.hom.app W p) := by
      exact congrArg (fun k => k.hom.app W p)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          x.torsor.toMap φ ≫ (f.pushforwardCarrierMap φ₀).hom =
            f.toIso.hom.hom ≫ y.torsor.toMap φ)
    change e.hom.hom.hom.app W
        ((lift y).hom.hom.app W
          ((f.pushforwardCarrierMap φ₀).hom.hom.app W
            ((x.torsor.toMap φ).hom.app W p))) =
      e.hom.hom.hom.app W
        ((lift x).hom.hom.app W ((x.torsor.toMap φ).hom.app W p))
    rw [hkey]
    have hx : (lift x).hom.hom.app W
        ((x.torsor.toMap φ).hom.app W p) = (1 : G'.obj.obj W) := by
      exact congrArg (fun k => k.hom.app W p)
        (Sheaf.Torsor.toMap_mapLift (u x) (hu x))
    have hy : (lift y).hom.hom.app W
        ((y.torsor.toMap φ).hom.app W (f.toIso.hom.hom.hom.app W p)) =
          (1 : G'.obj.obj W) := by
      exact congrArg (fun k => k.hom.app W (f.toIso.hom.hom.hom.app W p))
        (Sheaf.Torsor.toMap_mapLift (u y) (hu y))
    rw [hy, hx]
  exact ⟨h⟩

end HodgeAtoms.Stack
