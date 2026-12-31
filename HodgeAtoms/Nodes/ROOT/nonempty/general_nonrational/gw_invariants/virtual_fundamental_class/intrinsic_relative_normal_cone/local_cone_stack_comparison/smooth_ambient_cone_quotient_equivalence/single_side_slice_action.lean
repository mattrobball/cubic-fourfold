module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackIdIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackCompIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.eqToIso_pushforward_app_toMap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.cone_setup

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)

section PushforwardEqToIso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

lemma toMap_mapLift_app {G G' : Sheaf J GrpCat.{w}} {φ : G ⟶ G'}
    {P : Sheaf.Torsor G} {R : Sheaf.Torsor G'}
    (u : P.sheaf ⟶ R.sheaf)
    (hu : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U),
      u.hom.app U (g • p) = φ.hom.app U g • u.hom.app U p)
    (W : Cᵒᵖ) (p : P.sheaf.obj.obj W) :
    (P.mapLift (φ := φ) u hu).hom.hom.app W ((P.toMap φ).hom.app W p) = u.hom.app W p :=
  congrArg (fun k => k.hom.app W p) (Sheaf.Torsor.toMap_mapLift u hu)

end PushforwardEqToIso

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

local instance instSheafify (T : Over X) :
    HasWeakSheafify ((Scheme.fppfTopology.over X).over T) (Type 0) :=
  (fppfOver_sheafify_and_locallyBijective X).1 T

local instance instLocallyBijective (T : Over X) :
    ((Scheme.fppfTopology.over X).over T).WEqualsLocallyBijective (Type 0) :=
  (fppfOver_sheafify_and_locallyBijective X).2 T

/-! ### Trivial quotient objects on the cone -/

/-- The trivial quotient object in `[B/A](T)` associated to a `T`-point `c : T ⟶ S.H`. -/
def trivialQuotObjRaw (T : Over X) (c : T ⟶ S.H) :
    sliceQuotientObjects (Scheme.fppfTopology.over X) S.A S.B S.δ T where
  torsor := Sheaf.Torsor.trivial
    ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S.A.over T))
  toB W g :=
    let a := (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)).symm g
    let b₁ : (S.B.over T).obj.obj (op W) :=
      (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ).hom.app (op W) a.toAdd
    let b₂ : (S.B.over T).obj.obj (op W) := S.jB W.left (W.hom ≫ c)
    b₁ + b₂
  equivariant W a g := by
    let e := abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)
    let g' : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S.A.over T)).obj.obj (op W) := g
    let dW := (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ).hom.app (op W)
    let b₂ : (S.B.over T).obj.obj (op W) := S.jB W.left (W.hom ≫ c)
    change dW (e.symm (e (Multiplicative.ofAdd a) * g')).toAdd + b₂ =
      dW a + (dW (e.symm g').toAdd + b₂)
    rw [map_mul, e.symm_apply_apply, toAdd_mul, toAdd_ofAdd, map_add, add_assoc]
  toB_natural {W W'} u g := by
    let eW := abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)
    let eW' := abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W')
    obtain ⟨m, rfl⟩ := eW'.surjective g
    have hm : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S.A.over T)).obj.map
        u.op (eW' m) = eW (Multiplicative.ofAdd ((S.A.over T).obj.map u.op m.toAdd)) :=
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (S.A.over T) u.op m
    let dW := (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ).hom.app (op W)
    let dW' := (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ).hom.app (op W')
    let bW : (S.B.over T).obj.obj (op W) := S.jB W.left (W.hom ≫ c)
    let bW' : (S.B.over T).obj.obj (op W') := S.jB W'.left (W'.hom ≫ c)
    change (S.B.over T).obj.map u.op (dW' (eW'.symm (eW' m)).toAdd + bW') =
      dW (eW.symm (((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S.A.over T)).obj.map
        u.op (eW' m))).toAdd + bW
    rw [hm, eW'.symm_apply_apply, eW.symm_apply_apply, toAdd_ofAdd, map_add]
    congr 1
    · exact (congrArg
        (fun f : (S.A.over T).obj.obj (op W') ⟶ (S.B.over T).obj.obj (op W) => f m.toAdd)
        ((((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ).hom.naturality u.op)).symm
    · have hw : u.left ≫ W'.hom = W.hom := Over.w u
      change S.B.obj.map u.left.op (S.jB W'.left (W'.hom ≫ c)) = S.jB W.left (W.hom ≫ c)
      rw [← hw, Category.assoc]
      exact (S.jB_comp u.left (W'.hom ≫ c)).symm

/-- `trivialQuotObjRaw T c` satisfies `NormalConeFactors`. -/
lemma trivialQuotObjRaw_factors (T : Over X) (c : T ⟶ S.H) :
    NormalConeFactors (Scheme.fppfTopology.over X) S.A S.B S.δ (yoneda.obj S.H) S.jB T
      (S.trivialQuotObjRaw T c) := by
  let lift : ∀ (W : Over T), (S.trivialQuotObjRaw T c).torsor.sheaf.obj.obj (op W) → (W.left ⟶ S.H) :=
    fun W g =>
      let a := (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)).symm g
      Act S.act (S.vecOfA W.left a.toAdd) (W.hom ≫ c)
  have fac : ∀ (W : Over T) (g : (S.trivialQuotObjRaw T c).torsor.sheaf.obj.obj (op W)),
      S.jB W.left (lift W g) = (S.trivialQuotObjRaw T c).toB W g := by
    intro W g
    dsimp only [lift, trivialQuotObjRaw]
    let a : S.A.obj.obj (op W.left) :=
      ((abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)).symm g).toAdd
    refine (S.jB_act W.left (S.vecOfA W.left a) (W.hom ≫ c)).trans ?_
    rw [S.aOfVec_vecOfA W.left a]
    rfl
  refine ⟨lift, fac, fun {W W'} u g => ?_⟩
  apply S.jB_injective W'.left
  refine (fac W' _).trans ?_
  refine ((S.trivialQuotObjRaw T c).toB_natural u g).symm.trans ?_
  refine (congrArg (S.B.obj.map u.left.op) (fac W g).symm).trans ?_
  exact (S.jB_comp u.left (lift W g)).symm

/-- The trivial quotient object in `S.Q(T)` associated to `c : T ⟶ S.H`. -/
def trivialQuotObj (T : Over X) (c : T ⟶ S.H) : S.Q.obj ⟨op T⟩ :=
  ⟨S.trivialQuotObjRaw T c,
    (normalConeObjectProperty_prop (Scheme.fppfTopology.over X) S.A S.B S.δ
      (yoneda.obj S.H) S.jB ⟨op T⟩ _).mpr (S.trivialQuotObjRaw_factors T c)⟩

/-- Canonical trivialization of `trivialQuotObj T c` at `S.jB T c`. -/
def trivialQuotObjTriv (T : Over X) (c : T ⟶ S.H) :
    QuotientObject.Trivialization (Scheme.fppfTopology.over X) S.A S.B S.δ T
      ((S.incl.app ⟨op T⟩).toFunctor.obj (S.trivialQuotObj T c)) (S.jB T c) where
  iso := by exact Iso.refl _
  toB_eq W a := by
    let dW := (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ).hom.app (op W)
    let bW : (S.B.over T).obj.obj (op W) := S.jB W.left (W.hom ≫ c)
    let bW' : (S.B.over T).obj.obj (op W) :=
      (S.B.over T).obj.map (Over.homMk W.hom (Category.comp_id W.hom) : W ⟶ Over.mk (𝟙 T)).op (S.jB T c)
    change dW ((abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)).symm
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd a))).toAdd + bW =
      dW a + bW'
    rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]
    congr 1
    exact S.jB_comp W.hom c

/-- Pullback of `trivialQuotObj T c` along `f : T' ⟶ T` is canonically isomorphic to
`trivialQuotObj T' (f ≫ c)`, via the identity on sections of `A`. -/
def trivialQuotObjPullIso {T T' : Over X} (f : T' ⟶ T) (c : T ⟶ S.H) :
    (S.Q.map f.op.toLoc).toFunctor.obj (S.trivialQuotObj T c) ≅ S.trivialQuotObj T' (f ≫ c) := by
  let J := Scheme.fppfTopology.over X
  let tIso : ((QuotientObject.pullbackFunctor J S.A S.B S.δ f).obj (S.trivialQuotObjRaw T c)).torsor ≅
      (S.trivialQuotObjRaw T' (f ≫ c)).torsor :=
    { hom :=
        { hom := ObjectProperty.homMk
            { app := fun W => ↾fun g => (Torsor.pullbackGroupEquiv J S.A f W).symm g
              naturality := fun {W₁ W₂} u => by
                ext g
                let g' : ((abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)).obj.obj
                    (op ((Over.map f).obj W₁.unop)) := g
                obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T') W₁).surjective
                  ((Torsor.pullbackGroupEquiv J S.A f W₁).symm g')
                have hg : g' = Torsor.pullbackGroupEquiv J S.A f W₁
                    (abelianSheafToGrpSheafObjEquiv (S.A.over T') W₁ m) :=
                  (MulEquiv.symm_apply_eq _).mp hm.symm
                change (Torsor.pullbackGroupEquiv J S.A f W₂).symm
                    (((abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)).obj.map
                      ((Over.map f).map u.unop).op g') =
                  ((abelianSheafToGrpSheaf (J.over T')).obj (S.A.over T')).obj.map u
                    ((Torsor.pullbackGroupEquiv J S.A f W₁).symm g')
                let mT : Multiplicative ↑((S.A.over T).obj.obj (op ((Over.map f).obj W₁.unop))) := m
                have h1 := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
                  (S.A.over T) ((Over.map f).map u.unop).op mT
                have h2 := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
                  (S.A.over T') u m
                rw [hg, MulEquiv.symm_apply_apply]
                refine (congrArg (Torsor.pullbackGroupEquiv J S.A f W₂).symm
                  (((congrArg _ (Torsor.pullbackGroupEquiv_apply J S.A f W₁ m)).trans h1).trans
                    (Torsor.pullbackGroupEquiv_apply J S.A f W₂
                      (Multiplicative.ofAdd ((S.A.over T').obj.map u m.toAdd))).symm)).trans ?_
                exact ((Torsor.pullbackGroupEquiv J S.A f W₂).symm_apply_apply _).trans h2.symm }
          map_smul := fun W a p => by
            let p' : ((abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)).obj.obj
                (op ((Over.map f).obj W.unop)) := p
            change (Torsor.pullbackGroupEquiv J S.A f W).symm
                (Torsor.pullbackGroupEquiv J S.A f W a * p') =
              a * (Torsor.pullbackGroupEquiv J S.A f W).symm p'
            rw [map_mul, MulEquiv.symm_apply_apply] }
      inv :=
        { hom := ObjectProperty.homMk
            { app := fun W => ↾fun g => Torsor.pullbackGroupEquiv J S.A f W g
              naturality := fun {W₁ W₂} u => by
                ext g
                obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T') W₁).surjective g
                change ((abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)).obj.map
                    ((Over.map f).map u.unop).op
                    (Torsor.pullbackGroupEquiv J S.A f W₁
                      (abelianSheafToGrpSheafObjEquiv (S.A.over T') W₁ m)) =
                  Torsor.pullbackGroupEquiv J S.A f W₂
                    (((abelianSheafToGrpSheaf (J.over T')).obj (S.A.over T')).obj.map u
                      (abelianSheafToGrpSheafObjEquiv (S.A.over T') W₁ m))
                let mT : Multiplicative ↑((S.A.over T).obj.obj (op ((Over.map f).obj W₁.unop))) := m
                have h1 := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
                  (S.A.over T) ((Over.map f).map u.unop).op mT
                have h2 := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
                  (S.A.over T') u m
                refine ((congrArg _ (Torsor.pullbackGroupEquiv_apply J S.A f W₁ m)).trans h1).trans ?_
                refine (Torsor.pullbackGroupEquiv_apply J S.A f W₂
                  (Multiplicative.ofAdd ((S.A.over T').obj.map u m.toAdd))).symm.trans ?_
                exact congrArg (Torsor.pullbackGroupEquiv J S.A f W₂) h2.symm }
          map_smul := fun W a p => by
            let p' : ((abelianSheafToGrpSheaf (J.over T')).obj (S.A.over T')).obj.obj W := p
            change Torsor.pullbackGroupEquiv J S.A f W (a * p') =
              Torsor.pullbackGroupEquiv J S.A f W a * Torsor.pullbackGroupEquiv J S.A f W p'
            exact map_mul _ _ _ }
      hom_inv_id := by
        apply Sheaf.Torsor.hom_ext
        ext W g
        exact (Torsor.pullbackGroupEquiv J S.A f W).apply_symm_apply g
      inv_hom_id := by
        apply Sheaf.Torsor.hom_ext
        ext W g
        exact (Torsor.pullbackGroupEquiv J S.A f W).symm_apply_apply g }
  let qIso : (QuotientObject.pullbackFunctor J S.A S.B S.δ f).obj (S.trivialQuotObjRaw T c) ≅
      S.trivialQuotObjRaw T' (f ≫ c) :=
    (Groupoid.isoEquivHom _ _).symm
      { toIso := tIso
        compatible := fun W p => by
          let p' : ((abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)).obj.obj
              (op ((Over.map f).obj W)) := p
          obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W)).surjective
            ((Torsor.pullbackGroupEquiv J S.A f (op W)).symm p')
          have hp : p' = Torsor.pullbackGroupEquiv J S.A f (op W)
              (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) m) :=
            (MulEquiv.symm_apply_eq _).mp hm.symm
          let dW' := ((J.overPullback AddCommGrpCat T').map S.δ).hom.app (op W)
          let dW := ((J.overPullback AddCommGrpCat T).map S.δ).hom.app (op ((Over.map f).obj W))
          let b₁ : (S.B.over T').obj.obj (op W) := S.jB W.left (W.hom ≫ f ≫ c)
          let b₂ : (S.B.over T).obj.obj (op ((Over.map f).obj W)) := S.jB W.left ((W.hom ≫ f) ≫ c)
          change (dW' ((abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W)).symm
                ((Torsor.pullbackGroupEquiv J S.A f (op W)).symm p')).toAdd + b₁) =
            (dW ((abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W))).symm p').toAdd + b₂)
          rw [hp, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
            Torsor.pullbackGroupEquiv_apply]
          have hm' : (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W))).symm
              (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m) = m :=
            (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W))).symm_apply_apply m
          rw [hm']
          congr 1 }
  exact {
    hom := ObjectProperty.homMk qIso.hom
    inv := ObjectProperty.homMk qIso.inv
    hom_inv_id := congrArg ObjectProperty.homMk qIso.hom_inv_id
    inv_hom_id := congrArg ObjectProperty.homMk qIso.inv_hom_id }

lemma trivialQuotObjPullIso_hom_apply {T T' : Over X} (f : T' ⟶ T) (c : T ⟶ S.H)
    (W : Over T') (m : Multiplicative (S.A.obj.obj (op W.left))) :
    (S.trivialQuotObjPullIso f c).hom.hom.toIso.hom.hom.hom.app (op W)
        ((S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op ((Over.map f).obj W))
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m)) =
      (S.trivialQuotObjTriv T' (f ≫ c)).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) m) := by
  change (Torsor.pullbackGroupEquiv (Scheme.fppfTopology.over X) S.A f (op W)).symm
      (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m) = _
  rw [← Torsor.pullbackGroupEquiv_apply (Scheme.fppfTopology.over X) S.A f (op W) m]
  exact (Torsor.pullbackGroupEquiv _ S.A f (op W)).symm_apply_apply _

lemma trivialQuotObjPullIso_id (T : Over X) (c : T ⟶ S.H) :
    (S.trivialQuotObjPullIso (𝟙 T) c).hom =
      (S.Q.mapId ⟨op T⟩).hom.toNatTrans.app (S.trivialQuotObj T c) ≫
        eqToHom (congrArg (S.trivialQuotObj T) (Category.id_comp c).symm) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext
  ext W g
  obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T)
    (op ((Over.map (𝟙 T)).obj W.unop))).surjective g
  have hL : (S.trivialQuotObjPullIso (𝟙 T) c).hom.hom.toIso.hom.hom.hom.app W
      (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map (𝟙 T)).obj W.unop)) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T) W m :=
    S.trivialQuotObjPullIso_hom_apply (𝟙 T) c W.unop m
  have hR : (((S.Q.mapId ⟨op T⟩).hom.toNatTrans.app (S.trivialQuotObj T c) ≫
      eqToHom (congrArg (S.trivialQuotObj T) (Category.id_comp c).symm)).hom.toIso.hom.hom.hom.app W)
      (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map (𝟙 T)).obj W.unop)) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T) W m := by
    have h1 : ((S.Q.mapId ⟨op T⟩).hom.toNatTrans.app (S.trivialQuotObj T c)).hom.toIso.hom.hom.hom.app W
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map (𝟙 T)).obj W.unop)) m) =
        abelianSheafToGrpSheafObjEquiv (S.A.over T) W m := by
      change ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S.A.over T)).obj.map
          ((Over.mapId T).inv.app W.unop).op
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map (𝟙 T)).obj W.unop)) m) = _
      rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
      congr 1; simp; rfl
    have hEq : 𝟙 T ≫ c = c := Category.id_comp c
    change (eqToHom (congrArg (S.trivialQuotObj T) hEq.symm)).hom.toIso.hom.hom.hom.app W
        (((S.Q.mapId ⟨op T⟩).hom.toNatTrans.app (S.trivialQuotObj T c)).hom.toIso.hom.hom.hom.app W
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map (𝟙 T)).obj W.unop)) m)) = _
    rw [h1]
    generalize_proofs
    cases hEq
    rfl
  exact hL.trans hR.symm

lemma trivialQuotObjPullIso_comp {T₀ T₁ T₂ : Over X} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁) (c : T₀ ⟶ S.H) :
    (S.trivialQuotObjPullIso (g ≫ f) c).hom =
      (S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app (S.trivialQuotObj T₀ c) ≫
      (S.Q.map g.op.toLoc).toFunctor.map (S.trivialQuotObjPullIso f c).hom ≫
      (S.trivialQuotObjPullIso g (f ≫ c)).hom ≫
      eqToHom (congrArg (S.trivialQuotObj T₂) (Category.assoc g f c).symm) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T₂⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext
  ext W p
  obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T₀)
    (op ((Over.map (g ≫ f)).obj W.unop))).surjective p
  have hL : (S.trivialQuotObjPullIso (g ≫ f) c).hom.hom.toIso.hom.hom.hom.app W
      (abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map (g ≫ f)).obj W.unop)) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T₂) W m :=
    S.trivialQuotObjPullIso_hom_apply (g ≫ f) c W.unop m
  have hstep1 : ((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app (S.trivialQuotObj T₀ c)).hom.toIso.hom.hom.hom.app W
      (abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map (g ≫ f)).obj W.unop)) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map f).obj ((Over.map g).obj W.unop))) m := by
    change ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T₀)).obj (S.A.over T₀)).obj.map
        ((Over.mapComp g f).inv.app W.unop).op
        (abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map (g ≫ f)).obj W.unop)) m) = _
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    congr 1; simp; rfl
  have hstep2 : (S.trivialQuotObjPullIso f c).hom.hom.toIso.hom.hom.hom.app (op ((Over.map g).obj W.unop))
      (abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map f).obj ((Over.map g).obj W.unop))) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T₁) (op ((Over.map g).obj W.unop)) m :=
    S.trivialQuotObjPullIso_hom_apply f c ((Over.map g).obj W.unop) m
  have hstep3 : (S.trivialQuotObjPullIso g (f ≫ c)).hom.hom.toIso.hom.hom.hom.app W
      (abelianSheafToGrpSheafObjEquiv (S.A.over T₁) (op ((Over.map g).obj W.unop)) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T₂) W m :=
    S.trivialQuotObjPullIso_hom_apply g (f ≫ c) W.unop m
  have hR : (((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app (S.trivialQuotObj T₀ c) ≫
      (S.Q.map g.op.toLoc).toFunctor.map (S.trivialQuotObjPullIso f c).hom ≫
      (S.trivialQuotObjPullIso g (f ≫ c)).hom ≫
      eqToHom (congrArg (S.trivialQuotObj T₂) (Category.assoc g f c).symm)).hom.toIso.hom.hom.hom.app W)
      (abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map (g ≫ f)).obj W.unop)) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T₂) W m := by
    have hEq : (g ≫ f) ≫ c = g ≫ f ≫ c := Category.assoc g f c
    change (eqToHom (congrArg (S.trivialQuotObj T₂) hEq.symm)).hom.toIso.hom.hom.hom.app W
        ((S.trivialQuotObjPullIso g (f ≫ c)).hom.hom.toIso.hom.hom.hom.app W
          ((S.trivialQuotObjPullIso f c).hom.hom.toIso.hom.hom.hom.app (op ((Over.map g).obj W.unop))
            (((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
              (S.trivialQuotObj T₀ c)).hom.toIso.hom.hom.hom.app W
              (abelianSheafToGrpSheafObjEquiv (S.A.over T₀) (op ((Over.map (g ≫ f)).obj W.unop)) m)))) = _
    rw [hstep1, hstep2, hstep3]
    generalize_proofs
    cases hEq
    rfl
  exact hL.trans hR.symm

/-- Transparent abbreviation for the zero object in `S.Q(T)`. -/
abbrev zeroQuotObj (T : Over X) : S.Q.obj ⟨op T⟩ :=
  S.trivialQuotObj T ((Over.mkIdTerminal (X := X)).from T ≫ S.zero)

/-- Canonical trivialization of `zeroQuotObj T` at `0 : B(T)`. -/
abbrev zeroQuotObjTriv (T : Over X) :
    QuotientObject.Trivialization (Scheme.fppfTopology.over X) S.A S.B S.δ T
      ((S.incl.app ⟨op T⟩).toFunctor.obj (S.zeroQuotObj T)) 0 where
  iso := (S.trivialQuotObjTriv T ((Over.mkIdTerminal (X := X)).from T ≫ S.zero)).iso
  toB_eq W a := by
    have h := (S.trivialQuotObjTriv T ((Over.mkIdTerminal (X := X)).from T ≫ S.zero)).toB_eq W a
    refine h.trans ?_
    congr 1
    exact congrArg _ (S.jB_zero_base T)

/-- Pullback isomorphism for `zeroQuotObj`. -/
abbrev zeroQuotObjPullIso {T T' : Over X} (f : T' ⟶ T) :
    (S.Q.map f.op.toLoc).toFunctor.obj (S.zeroQuotObj T) ≅ S.zeroQuotObj T' :=
  S.trivialQuotObjPullIso f ((Over.mkIdTerminal (X := X)).from T ≫ S.zero) ≪≫
    eqToIso (by
      dsimp only [zeroQuotObj]
      congr 1
      rw [← Category.assoc]
      congr 1
      exact (Over.mkIdTerminal (X := X)).hom_ext _ _)

/-! ### Slice-level scalar pushforward on `S.Q` -/

/-- Transparent abbreviation for slice scalar multiplication on `S.A.over T`. -/
abbrev scaleA (T : Over X) (r : Γ(T.left, ⊤)) : S.A.over T ⟶ S.A.over T :=
  linearFormsSliceScale S.eA S.addA T r

/-- Transparent abbreviation for slice scalar multiplication on `S.B.over T`. -/
abbrev scaleB (T : Over X) (r : Γ(T.left, ⊤)) : S.B.over T ⟶ S.B.over T :=
  linearFormsSliceScale S.eB S.addB T r

lemma scaleComm (T : Over X) (r : Γ(T.left, ⊤)) :
    ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ ≫ S.scaleB T r =
      S.scaleA T r ≫ ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ :=
  linearFormsSliceScale_comm S.d S.eA S.eB S.addA S.addB S.δ S.dual_δ T r

/-- Transparent abbreviation for pushforward along `(S.scaleA T r, S.scaleB T r)`. -/
abbrev scalePush (T : Over X) (r : Γ(T.left, ⊤)) :
    sliceQuotientObjects (Scheme.fppfTopology.over X) S.A S.B S.δ T ⥤
      sliceQuotientObjects (Scheme.fppfTopology.over X) S.A S.B S.δ T :=
  QuotientObject.pushforward (J := (Scheme.fppfTopology.over X).over T)
    (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r)

lemma scalePush_preserves_normalConeFactors (T : Over X) (r : Γ(T.left, ⊤))
    (x : sliceQuotientObjects (Scheme.fppfTopology.over X) S.A S.B S.δ T)
    (hx : NormalConeFactors (Scheme.fppfTopology.over X) S.A S.B S.δ (yoneda.obj S.H) S.jB T x) :
    NormalConeFactors (Scheme.fppfTopology.over X) S.A S.B S.δ (yoneda.obj S.H) S.jB T
      ((S.scalePush T r).obj x) := by
  refine normalConeFactors_pushforward T (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r) ?_ x hx
  intro W c
  let rW := W.hom.left.appTop r
  refine ⟨Act S.scale (Over.homMk (AffineSpace.homOfVector W.left.hom (fun _ : PUnit.{1} => rW))
      (AffineSpace.homOfVector_over _ _)) c, ?_⟩
  rw [S.jB_scale]
  apply (S.eB.app (op W.left)).toEquiv.injective
  let vb : (PB W.left).obj S.I ⟶ (PB W.left).obj (UnitModule X) :=
    S.eB.hom.app (op W.left) (S.jB W.left c)
  have h1 := linearFormsSliceScale_eval S.eB S.addB W.left rW (Over.mk (𝟙 W.left)) (S.jB W.left c)
  have h2 := linearFormsSliceScale_eval S.eB S.addB T r W (S.jB W.left c)
  have hr : (Over.mk (𝟙 W.left)).hom.left.appTop rW = W.hom.left.appTop r := by
    change Scheme.Hom.appTop (𝟙 W.left.left) rW = rW
    rw [Scheme.Hom.id_appTop]; rfl
  exact h1.trans ((congrArg (fun s =>
    vb ≫ Scheme.Modules.globalSectionsSmul ((PB W.left).obj (UnitModule X)) s) hr).trans h2.symm)

/-- Transparent abbreviation for the scalar multiplication endofunctor on `S.Q(T)` induced by
`scalePush` via `ObjectProperty.lift`. -/
abbrev scaleQ (T : Over X) (r : Γ(T.left, ⊤)) : S.Q.obj ⟨op T⟩ ⥤ S.Q.obj ⟨op T⟩ :=
  ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
      (yoneda.obj S.H) S.jB).prop ⟨op T⟩).lift
    (((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
      (yoneda.obj S.H) S.jB).prop ⟨op T⟩).ι ⋙ S.scalePush T r)
    (fun x => (normalConeObjectProperty_prop (Scheme.fppfTopology.over X) S.A S.B S.δ
      (yoneda.obj S.H) S.jB ⟨op T⟩ _).mpr
      (S.scalePush_preserves_normalConeFactors T r x.obj
        ((normalConeObjectProperty_prop (Scheme.fppfTopology.over X) S.A S.B S.δ
          (yoneda.obj S.H) S.jB ⟨op T⟩ _).mp x.property)))

lemma scaleQ_comp_incl (T : Over X) (r : Γ(T.left, ⊤)) :
    S.scaleQ T r ⋙ (S.incl.app ⟨op T⟩).toFunctor =
      (S.incl.app ⟨op T⟩).toFunctor ⋙ S.scalePush T r := by rfl

/-- Helper: lift a natural isomorphism after whiskering by `S.incl.app ⟨op T⟩`. -/
abbrev liftNatIsoQ {C : Type*} [Category* C] (T : Over X)
    {F₁ F₂ : C ⥤ S.Q.obj ⟨op T⟩}
    (e : F₁ ⋙ (S.incl.app ⟨op T⟩).toFunctor ≅ F₂ ⋙ (S.incl.app ⟨op T⟩).toFunctor) :
    F₁ ≅ F₂ :=
  NatIso.ofComponents
    (fun x =>
      { hom := ObjectProperty.homMk (e.hom.app x)
        inv := ObjectProperty.homMk (e.inv.app x)
        hom_inv_id := congrArg ObjectProperty.homMk (congrFun (congrArg NatTrans.app e.hom_inv_id) x)
        inv_hom_id := congrArg ObjectProperty.homMk (congrFun (congrArg NatTrans.app e.inv_hom_id) x) })
    (fun {_ _} f => congrArg ObjectProperty.homMk (e.hom.naturality f))

lemma scalePush_one_eq (T : Over X) :
    S.scalePush T 1 = QuotientObject.pushforward (J := (Scheme.fppfTopology.over X).over T)
      (𝟙 (S.A.over T)) (𝟙 (S.B.over T))
      (by simp : ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ ≫ 𝟙 _ =
        𝟙 _ ≫ ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ) :=
  QuotientObject.pushforward_congr (linearFormsSliceScale_one S.eA S.addA T)
    (linearFormsSliceScale_one S.eB S.addB T) _ _

lemma scalePush_mul_eq (T : Over X) (r t : Γ(T.left, ⊤)) :
    S.scalePush T (r * t) = QuotientObject.pushforward (J := (Scheme.fppfTopology.over X).over T)
      (S.scaleA T t ≫ S.scaleA T r) (S.scaleB T t ≫ S.scaleB T r)
      (by rw [← Category.assoc, S.scaleComm T t, Category.assoc, S.scaleComm T r, Category.assoc]) :=
  QuotientObject.pushforward_congr (linearFormsSliceScale_mul S.eA S.addA T r t)
    (linearFormsSliceScale_mul S.eB S.addB T r t) _ _

/-- Unit isomorphism `𝟭 ≅ S.scaleQ T 1`. -/
def scaleQUnitIso (T : Over X) : 𝟭 (S.Q.obj ⟨op T⟩) ≅ S.scaleQ T 1 :=
  let coh := QuotientObject.pushforward_coherence (J := (Scheme.fppfTopology.over X).over T)
  S.liftNatIsoQ T
    (Functor.isoWhiskerLeft (S.incl.app ⟨op T⟩).toFunctor
      ((coh.choose (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ)).symm ≪≫
        eqToIso (S.scalePush_one_eq T).symm))

lemma scaleQUnitIso_whisker (T : Over X) :
    let coh := QuotientObject.pushforward_coherence (J := (Scheme.fppfTopology.over X).over T)
    Functor.isoWhiskerRight (S.scaleQUnitIso T) (S.incl.app ⟨op T⟩).toFunctor ≪≫
        eqToIso (S.scaleQ_comp_incl T 1) =
      Functor.isoWhiskerLeft (S.incl.app ⟨op T⟩).toFunctor
          (coh.choose (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ)).symm ≪≫
        Functor.isoWhiskerLeft (S.incl.app ⟨op T⟩).toFunctor
          (eqToIso (S.scalePush_one_eq T).symm) := by
  ext x; rfl

lemma scaleQUnitIso_hom_gen (T : Over X) (x : S.Q.obj ⟨op T⟩) (W : Over T)
    (p : x.obj.torsor.sheaf.obj.obj (op W)) :
    ((S.scaleQUnitIso T).hom.app x).hom.toIso.hom.hom.hom.app (op W) p =
      (x.obj.torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T 1))).hom.app
          (op W) p := by
  let J := Scheme.fppfTopology.over X
  let coh := QuotientObject.pushforward_coherence (J := J.over T)
  have h1 := coh.choose_spec.choose_spec.2.2.2.2.1 ((J.overPullback AddCommGrpCat T).map S.δ) x.obj W p
  have h2 := eqToIso_pushforward_app_toMap
    (linearFormsSliceScale_one S.eA S.addA T).symm
    (linearFormsSliceScale_one S.eB S.addB T).symm
    _ _ (S.scalePush_one_eq T).symm x.obj W p
  change ((eqToIso (S.scalePush_one_eq T).symm).hom.app x.obj).toIso.hom.hom.hom.app (op W)
      (((coh.choose ((J.overPullback AddCommGrpCat T).map S.δ)).inv.app x.obj).toIso.hom.hom.hom.app (op W) p) = _
  rw [h1, h2]

/-- Associativity isomorphism `S.scaleQ T (r * t) ≅ S.scaleQ T t ⋙ S.scaleQ T r`. -/
def scaleQMulIso (T : Over X) (r t : Γ(T.left, ⊤)) :
    S.scaleQ T (r * t) ≅ S.scaleQ T t ⋙ S.scaleQ T r :=
  let coh := QuotientObject.pushforward_coherence (J := (Scheme.fppfTopology.over X).over T)
  S.liftNatIsoQ T
    (Functor.isoWhiskerLeft (S.incl.app ⟨op T⟩).toFunctor
      (eqToIso (S.scalePush_mul_eq T r t) ≪≫
        coh.choose_spec.choose (S.scaleA T t) (S.scaleB T t) (S.scaleComm T t)
          (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r)))

lemma scaleQMulIso_whisker (T : Over X) (r t : Γ(T.left, ⊤)) :
    let coh := QuotientObject.pushforward_coherence (J := (Scheme.fppfTopology.over X).over T)
    (eqToIso (S.scaleQ_comp_incl T (r * t))).symm ≪≫
        Functor.isoWhiskerRight (S.scaleQMulIso T r t) (S.incl.app ⟨op T⟩).toFunctor ≪≫
        Functor.isoWhiskerLeft (S.scaleQ T t) (eqToIso (S.scaleQ_comp_incl T r)) ≪≫
        Functor.isoWhiskerRight (eqToIso (S.scaleQ_comp_incl T t)) (S.scalePush T r) =
      Functor.isoWhiskerLeft (S.incl.app ⟨op T⟩).toFunctor
        (eqToIso (S.scalePush_mul_eq T r t) ≪≫
          coh.choose_spec.choose (S.scaleA T t) (S.scaleB T t) (S.scaleComm T t)
            (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r)) := by
  apply Iso.ext; apply NatTrans.ext; funext x
  have hCD : ((S.scaleQ T t).isoWhiskerLeft (eqToIso (S.scaleQ_comp_incl T r))).hom.app x ≫
      (Functor.isoWhiskerRight (eqToIso (S.scaleQ_comp_incl T t)) (S.scalePush T r)).hom.app x = 𝟙 _ :=
    (Category.id_comp _).trans ((S.scalePush T r).map_id _)
  exact (Category.id_comp _).trans
    ((congrArg ((Functor.isoWhiskerRight (S.scaleQMulIso T r t)
      (S.incl.app ⟨op T⟩).toFunctor).hom.app x ≫ ·) hCD).trans (Category.comp_id _))

lemma scaleQMulIso_inv_gen (T : Over X) (r t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩)
    (W : Over T) (p : x.obj.torsor.sheaf.obj.obj (op W)) :
    ((S.scaleQMulIso T r t).inv.app x).hom.toIso.hom.hom.hom.app (op W)
        ((((S.scalePush T t).obj x.obj).torsor.toMap
          ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T r))).hom.app
            (op W)
          ((x.obj.torsor.toMap
            ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T t))).hom.app
              (op W) p)) =
      (x.obj.torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T (r * t)))).hom.app
          (op W) p := by
  let J := Scheme.fppfTopology.over X
  let coh := QuotientObject.pushforward_coherence (J := J.over T)
  have hc := coh.choose_spec.choose_spec.2.2.2.2.2
    (S.scaleA T t) (S.scaleB T t) (S.scaleComm T t)
    (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r) x.obj W p 0 0
  simp only [map_zero, add_zero, ofAdd_zero, map_one, one_smul] at hc
  have heq := eqToIso_pushforward_app_toMap
    (linearFormsSliceScale_mul S.eA S.addA T r t).symm
    (linearFormsSliceScale_mul S.eB S.addB T r t).symm
    _ _ (S.scalePush_mul_eq T r t).symm x.obj W p
  change ((eqToIso (S.scalePush_mul_eq T r t).symm).hom.app x.obj).toIso.hom.hom.hom.app (op W)
      (((coh.choose_spec.choose (S.scaleA T t) (S.scaleB T t) (S.scaleComm T t)
        (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r)).inv.app x.obj).toIso.hom.hom.hom.app (op W) _) = _
  exact (congrArg (((eqToIso (S.scalePush_mul_eq T r t).symm).hom.app x.obj).toIso.hom.hom.hom.app (op W)) hc).trans heq

lemma scaleQMulIso_hom_gen (T : Over X) (r t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩)
    (W : Over T) (p : x.obj.torsor.sheaf.obj.obj (op W)) :
    ((S.scaleQMulIso T r t).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((x.obj.torsor.toMap
          ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T (r * t)))).hom.app
            (op W) p) =
      (((S.scalePush T t).obj x.obj).torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T r))).hom.app
          (op W)
        ((x.obj.torsor.toMap
          ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T t))).hom.app
            (op W) p) := by
  let q := (((S.scalePush T t).obj x.obj).torsor.toMap
    ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T r))).hom.app (op W)
      ((x.obj.torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T t))).hom.app (op W) p)
  refine (congrArg (((S.scaleQMulIso T r t).hom.app x).hom.toIso.hom.hom.hom.app (op W))
    (S.scaleQMulIso_inv_gen T r t x W p).symm).trans ?_
  exact congrArg (fun k => k.hom.toIso.hom.hom.hom.app (op W) q)
    (congrFun (congrArg NatTrans.app (S.scaleQMulIso T r t).inv_hom_id) x)

/-- Helper: `eqToHom` on `scaleQ T r` sends `toMap_{r₁} p` to `toMap_{r₂} p`. -/
lemma eqToHom_scaleQ_gen (T : Over X) {r₁ r₂ : Γ(T.left, ⊤)} (hr : r₁ = r₂)
    (x : S.Q.obj ⟨op T⟩) (W : Over T) (p : x.obj.torsor.sheaf.obj.obj (op W)) :
    (eqToHom (congrArg (fun c => (S.scaleQ T c).obj x) hr)).hom.toIso.hom.hom.hom.app (op W)
        ((x.obj.torsor.toMap
          ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T r₁))).hom.app
            (op W) p) =
      (x.obj.torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T r₂))).hom.app
          (op W) p := by
  subst hr; rfl

/-- Outer unit triangle on `S.Q`: `mul(1, s) ≫ unit⁻¹ = eqToHom (1 * s = s)`. -/
lemma scaleQ_unit_outer (T : Over X) (s : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    (S.scaleQMulIso T 1 s).hom.app x ≫ (S.scaleQUnitIso T).inv.app ((S.scaleQ T s).obj x) =
      eqToHom (congrArg (fun c => (S.scaleQ T c).obj x) (one_mul s)) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let q := (x.obj.torsor.toMap
    ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T s))).hom.app (op W) p
  have h1 := S.scaleQMulIso_hom_gen T 1 s x W p
  have h2 := S.eqToHom_scaleQ_gen T (one_mul s) x W p
  have h3 := S.scaleQUnitIso_hom_gen T ((S.scaleQ T s).obj x) W q
  have h4 : ((S.scaleQUnitIso T).inv.app ((S.scaleQ T s).obj x)).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQUnitIso T).hom.app ((S.scaleQ T s).obj x)).hom.toIso.hom.hom.hom.app (op W) q) = q :=
    congrArg (fun k => k.hom.toIso.hom.hom.hom.app (op W) q)
      (congrFun (congrArg NatTrans.app (S.scaleQUnitIso T).hom_inv_id) ((S.scaleQ T s).obj x))
  exact (congrArg (((S.scaleQUnitIso T).inv.app ((S.scaleQ T s).obj x)).hom.toIso.hom.hom.hom.app (op W))
    (h1.trans h3.symm)).trans (h4.trans h2.symm)

/-- Inner unit triangle on `S.Q`: `mul(s, 1) ≫ scaleQ s (unit⁻¹) = eqToHom (s * 1 = s)`. -/
lemma scaleQ_unit_inner (T : Over X) (s : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    (S.scaleQMulIso T s 1).hom.app x ≫ (S.scaleQ T s).map ((S.scaleQUnitIso T).inv.app x) =
      eqToHom (congrArg (fun c => (S.scaleQ T c).obj x) (mul_one s)) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let q1 := (x.obj.torsor.toMap
    ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T 1))).hom.app (op W) p
  have h1 := S.scaleQMulIso_hom_gen T s 1 x W p
  have h2 := S.eqToHom_scaleQ_gen T (mul_one s) x W p
  have hpush : ((S.scaleQ T s).map ((S.scaleQUnitIso T).inv.app x)).hom.toIso.hom.hom.hom.app (op W)
      ((((S.scalePush T 1).obj x.obj).torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T s))).hom.app (op W) q1) =
      (x.obj.torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T s))).hom.app (op W)
        (((S.scaleQUnitIso T).inv.app x).hom.toIso.hom.hom.hom.app (op W) q1) :=
    congrArg (fun k => k.hom.app (op W) q1)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T s) ((S.scaleQUnitIso T).inv.app x).hom)
  have h3 := S.scaleQUnitIso_hom_gen T x W p
  have h4 : ((S.scaleQUnitIso T).inv.app x).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQUnitIso T).hom.app x).hom.toIso.hom.hom.hom.app (op W) p) = p :=
    congrArg (fun k => k.hom.toIso.hom.hom.hom.app (op W) p)
      (congrFun (congrArg NatTrans.app (S.scaleQUnitIso T).hom_inv_id) x)
  exact ((congrArg (((S.scaleQ T s).map ((S.scaleQUnitIso T).inv.app x)).hom.toIso.hom.hom.hom.app (op W))
    h1).trans hpush).trans
    ((congrArg ((x.obj.torsor.toMap
      ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T s))).hom.app (op W))
      ((congrArg (((S.scaleQUnitIso T).inv.app x).hom.toIso.hom.hom.hom.app (op W)) h3.symm).trans h4)).trans
      h2.symm)

/-- Associativity pentagon on `S.Q`. -/
lemma scaleQ_assoc_pentagon (T : Over X) (r s t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    (S.scaleQMulIso T r (s * t)).hom.app x ≫ (S.scaleQ T r).map ((S.scaleQMulIso T s t).hom.app x) =
      eqToHom (congrArg (fun c => (S.scaleQ T c).obj x) (mul_assoc r s t).symm) ≫
        (S.scaleQMulIso T (r * s) t).hom.app x ≫
        (S.scaleQMulIso T r s).hom.app ((S.scaleQ T t).obj x) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let grp (φ : S.A.over T ⟶ S.A.over T) :=
    (abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map φ
  let qst := (x.obj.torsor.toMap (grp (S.scaleA T (s * t)))).hom.app (op W) p
  have hL1 := S.scaleQMulIso_hom_gen T r (s * t) x W p
  have hpush : ((S.scaleQ T r).map ((S.scaleQMulIso T s t).hom.app x)).hom.toIso.hom.hom.hom.app (op W)
      ((((S.scalePush T (s * t)).obj x.obj).torsor.toMap (grp (S.scaleA T r))).hom.app (op W) qst) =
      ((((S.scalePush T s).obj ((S.scalePush T t).obj x.obj)).torsor.toMap (grp (S.scaleA T r))).hom.app (op W)
        (((S.scaleQMulIso T s t).hom.app x).hom.toIso.hom.hom.hom.app (op W) qst)) :=
    congrArg (fun k => k.hom.app (op W) qst)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T r) ((S.scaleQMulIso T s t).hom.app x).hom)
  have hL2 := S.scaleQMulIso_hom_gen T s t x W p
  have hR1 := S.eqToHom_scaleQ_gen T (mul_assoc r s t).symm x W p
  have hR2 := S.scaleQMulIso_hom_gen T (r * s) t x W p
  have hR3 := S.scaleQMulIso_hom_gen T r s ((S.scaleQ T t).obj x) W
    ((x.obj.torsor.toMap (grp (S.scaleA T t))).hom.app (op W) p)
  have hLHS : ((S.scaleQ T r).map ((S.scaleQMulIso T s t).hom.app x)).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQMulIso T r (s * t)).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((x.obj.torsor.toMap (grp (S.scaleA T (r * (s * t))))).hom.app (op W) p)) =
      (((S.scalePush T s).obj ((S.scalePush T t).obj x.obj)).torsor.toMap (grp (S.scaleA T r))).hom.app (op W)
        ((((S.scalePush T t).obj x.obj).torsor.toMap (grp (S.scaleA T s))).hom.app (op W)
          ((x.obj.torsor.toMap (grp (S.scaleA T t))).hom.app (op W) p)) :=
    ((congrArg _ hL1).trans hpush).trans (congrArg _ hL2)
  have hRHS : ((S.scaleQMulIso T r s).hom.app ((S.scaleQ T t).obj x)).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQMulIso T (r * s) t).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((eqToHom (congrArg (fun c => (S.scaleQ T c).obj x) (mul_assoc r s t).symm)).hom.toIso.hom.hom.hom.app (op W)
          ((x.obj.torsor.toMap (grp (S.scaleA T (r * (s * t))))).hom.app (op W) p))) =
      (((S.scalePush T s).obj ((S.scalePush T t).obj x.obj)).torsor.toMap (grp (S.scaleA T r))).hom.app (op W)
        ((((S.scalePush T t).obj x.obj).torsor.toMap (grp (S.scaleA T s))).hom.app (op W)
          ((x.obj.torsor.toMap (grp (S.scaleA T t))).hom.app (op W) p)) :=
    (congrArg _ ((congrArg _ hR1).trans hR2)).trans hR3
  exact hLHS.trans hRHS.symm

/-! ### Zero contraction isomorphism on `S.Q` -/

/-- Zero contraction isomorphism `S.scaleQ T 0 ≅ const (S.zeroQuotObj T)`. -/
def scaleQZeroIso (T : Over X) : S.scaleQ T 0 ≅ (Functor.const _).obj (S.zeroQuotObj T) := by
  let J := Scheme.fppfTopology.over X
  let G := (abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)
  let Ttriv := Sheaf.Torsor.trivial G
  let φ := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T 0)
  have hφ0 : S.scaleA T 0 = 0 := linearFormsSliceScale_zero S.eA S.addA T
  have hB0 : S.scaleB T 0 = 0 := linearFormsSliceScale_zero S.eB S.addB T
  let u (x : S.Q.obj ⟨op T⟩) : x.obj.torsor.sheaf ⟶ Ttriv.sheaf :=
    ObjectProperty.homMk
      { app := fun W => ↾fun _ => (1 : G.obj.obj W)
        naturality := fun {W₁ W₂} f => by
          ext p
          change (1 : G.obj.obj W₂) = (G.obj.map f) (1 : G.obj.obj W₁)
          simp }
  have hu (x : S.Q.obj ⟨op T⟩) (W : (Over T)ᵒᵖ) (g : G.obj.obj W)
      (p : x.obj.torsor.sheaf.obj.obj W) :
      (u x).hom.app W (g • p) = φ.hom.app W g • (u x).hom.app W p := by
    have h1 : φ.hom.app W g = 1 := by
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T) W).surjective g
      rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
      have ha : (S.scaleA T 0).hom.app W a.toAdd = 0 := by rw [hφ0]; rfl
      rw [ha]; simp
    rw [h1, one_smul]; rfl
  let lift (x : S.Q.obj ⟨op T⟩) : ((S.scalePush T 0).obj x.obj).torsor ⟶ Ttriv :=
    x.obj.torsor.mapLift (φ := φ) (u x) (hu x)
  let lift' (x : S.Q.obj ⟨op T⟩) :
      ((S.scalePush T 0).obj x.obj).torsor ⟶ (S.zeroQuotObj T).obj.torsor :=
    lift x ≫ (S.zeroQuotObjTriv T).iso.hom
  let objIso (x : S.Q.obj ⟨op T⟩) : (S.scalePush T 0).obj x.obj ≅ (S.zeroQuotObj T).obj := by
    refine (Groupoid.isoEquivHom _ _).symm ⟨asIso (lift x) ≪≫ (S.zeroQuotObjTriv T).iso, fun W q => ?_⟩
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def (S.scaleA T 0) (S.scaleB T 0)
      (S.scaleComm T 0) x.obj W q).symm
    apply (Classical.choose_spec (x.obj.exists_unique_pushforward_toB (S.scaleA T 0) (S.scaleB T 0)
      (S.scaleComm T 0) W q)).2
    intro Y g p a hq
    have hbase : (lift' x).hom.hom.app (op Y) ((x.obj.torsor.toMap φ).hom.app (op Y) p) =
        (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op Y) (1 : G.obj.obj (op Y)) :=
      congrArg ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op Y))
        (congrArg (fun k => k.hom.app (op Y) p) (Sheaf.Torsor.toMap_mapLift (u x) (hu x)))
    have hstep1 : (S.B.over T).obj.map g.op
          ((S.zeroQuotObj T).obj.toB W ((lift' x).hom.hom.app (op W) q)) =
        (S.zeroQuotObj T).obj.toB Y ((lift' x).hom.hom.app (op Y)
          (((S.scalePush T 0).obj x.obj).torsor.sheaf.obj.map g.op q)) :=
      ((S.zeroQuotObj T).obj.toB_natural g ((lift' x).hom.hom.app (op W) q)).trans
        (congrArg ((S.zeroQuotObj T).obj.toB Y)
          (NatTrans.naturality_apply (lift' x).hom.hom g.op q).symm)
    have hstep2 : (S.zeroQuotObj T).obj.toB Y ((lift' x).hom.hom.app (op Y)
          (((S.scalePush T 0).obj x.obj).torsor.sheaf.obj.map g.op q)) =
        (S.zeroQuotObj T).obj.toB Y ((lift' x).hom.hom.app (op Y)
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y) (Multiplicative.ofAdd a) •
            (x.obj.torsor.toMap φ).hom.app (op Y) p)) :=
      congrArg (fun z => (S.zeroQuotObj T).obj.toB Y ((lift' x).hom.hom.app (op Y) z)) hq
    have hstep3 : (S.zeroQuotObj T).obj.toB Y ((lift' x).hom.hom.app (op Y)
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y) (Multiplicative.ofAdd a) •
            (x.obj.torsor.toMap φ).hom.app (op Y) p)) =
        (S.zeroQuotObj T).obj.toB Y ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op Y)
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y) (Multiplicative.ofAdd a))) := by
      refine congrArg ((S.zeroQuotObj T).obj.toB Y) ?_
      let ga := abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y) (Multiplicative.ofAdd a)
      refine ((lift' x).map_smul (op Y) ga _).trans ?_
      refine (congrArg (ga • ·) hbase).trans ?_
      refine ((S.zeroQuotObjTriv T).iso.hom.map_smul (op Y) ga (1 : G.obj.obj (op Y))).symm.trans ?_
      exact congrArg ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op Y)) (mul_one ga)
    have htriv : (S.zeroQuotObj T).obj.toB Y
        ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op Y)
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y) (Multiplicative.ofAdd a))) =
        ((J.overPullback AddCommGrpCat T).map S.δ).hom.app (op Y) a := by
      have ht := (S.zeroQuotObjTriv T).toB_eq Y a
      rw [map_zero, add_zero] at ht
      exact ht
    have hb0 : (S.scaleB T 0).hom.app (op Y) (x.obj.toB Y p) = 0 := by rw [hB0]; rfl
    exact ((hstep1.trans hstep2).trans hstep3).trans (htriv.trans (by rw [hb0, zero_add]))
  refine S.liftNatIsoQ T (NatIso.ofComponents objIso fun {x y} f => ?_)
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext W p
  have hkey : ((S.scalePush T 0).map f.hom).toIso.hom.hom.hom.app W
      ((x.obj.torsor.toMap φ).hom.app W p) =
      (y.obj.torsor.toMap φ).hom.app W (f.hom.toIso.hom.hom.hom.app W p) :=
    congrArg (fun k => k.hom.app W p)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T 0) f.hom)
  change (lift' y).hom.hom.app W (((S.scalePush T 0).map f.hom).toIso.hom.hom.hom.app W
      ((x.obj.torsor.toMap φ).hom.app W p)) =
    (lift' x).hom.hom.app W ((x.obj.torsor.toMap φ).hom.app W p)
  have hx := congrArg (fun k => k.hom.app W p) (Sheaf.Torsor.toMap_mapLift (u x) (hu x))
  have hy := congrArg (fun k => k.hom.app W (f.hom.toIso.hom.hom.hom.app W p))
    (Sheaf.Torsor.toMap_mapLift (u y) (hu y))
  exact congrArg ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app W)
    (((congrArg ((lift y).hom.hom.app W) hkey).trans hy).trans hx.symm)

lemma scaleQZeroIso_hom_gen (T : Over X) (x : S.Q.obj ⟨op T⟩) (W : Over T)
    (p : x.obj.torsor.sheaf.obj.obj (op W)) :
    ((S.scaleQZeroIso T).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((x.obj.torsor.toMap
          ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T 0))).hom.app
            (op W) p) =
      (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd 0)) := by
  let J := Scheme.fppfTopology.over X
  let G := (abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)
  let Ttriv := Sheaf.Torsor.trivial G
  let φ := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T 0)
  have hφ0 : S.scaleA T 0 = 0 := linearFormsSliceScale_zero S.eA S.addA T
  let u : x.obj.torsor.sheaf ⟶ Ttriv.sheaf :=
    ObjectProperty.homMk
      { app := fun V => ↾fun _ => (1 : G.obj.obj V)
        naturality := fun {V₁ V₂} f => by
          ext q
          change (1 : G.obj.obj V₂) = (G.obj.map f) (1 : G.obj.obj V₁)
          simp }
  have hu (V : (Over T)ᵒᵖ) (g : G.obj.obj V) (q : x.obj.torsor.sheaf.obj.obj V) :
      u.hom.app V (g • q) = φ.hom.app V g • u.hom.app V q := by
    have h1 : φ.hom.app V g = 1 := by
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T) V).surjective g
      rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
      have ha : (S.scaleA T 0).hom.app V a.toAdd = 0 := by rw [hφ0]; rfl
      rw [ha]; simp
    rw [h1, one_smul]; rfl
  have h1 : ((S.scaleQZeroIso T).hom.app x).hom.toIso.hom.hom.hom.app (op W)
      ((x.obj.torsor.toMap φ).hom.app (op W) p) =
      (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op W)
        ((x.obj.torsor.mapLift (φ := φ) u hu).hom.hom.app (op W)
          ((x.obj.torsor.toMap φ).hom.app (op W) p)) := rfl
  have hu_p : u.hom.app (op W) p = (1 : G.obj.obj (op W)) := rfl
  have h01 : (1 : G.obj.obj (op W)) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd 0) := by simp
  exact h1.trans (congrArg ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op W))
    ((toMap_mapLift_app u hu (op W) p).trans (hu_p.trans h01)))

/-! ### Restriction comparison for scalar pushforward on `S.Q` -/

/-- Restriction comparison `f^* ⋙ S.scaleQ T' (f^* r) ≅ S.scaleQ T r ⋙ f^*` sending
generators `toMap_{r'} y` to `toMap_r y`. -/
def scaleQRestrictIso {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) :
    (S.Q.map f.op.toLoc).toFunctor ⋙ S.scaleQ T' (f.left.appTop r) ≅
      S.scaleQ T r ⋙ (S.Q.map f.op.toLoc).toFunctor := by
  let J := Scheme.fppfTopology.over X
  let pull := QuotientObject.pullbackFunctor J S.A S.B S.δ f
  let r' := f.left.appTop r
  let grpT := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r)
  let grpT' := (abelianSheafToGrpSheaf (J.over T')).map (S.scaleA T' r')
  have hA (W : Over T') : (S.scaleA T' r').hom.app (op W) =
      (S.scaleA T r).hom.app (op ((Over.map f).obj W)) :=
    linearFormsSliceScale_pull_app S.eA S.addA f r W
  have hB (W : Over T') : (S.scaleB T' r').hom.app (op W) =
      (S.scaleB T r).hom.app (op ((Over.map f).obj W)) :=
    linearFormsSliceScale_pull_app S.eB S.addB f r W
  have hu (x : S.Q.obj ⟨op T⟩) :
      let P := (pull.obj x.obj).torsor
      let R := (pull.obj ((S.scalePush T r).obj x.obj)).torsor
      let u : P.sheaf ⟶ R.sheaf := (J.overMapPullback (Type 0) f).map (x.obj.torsor.toMap grpT)
      ∀ (W : (Over T')ᵒᵖ) (a : ((abelianSheafToGrpSheaf (J.over T')).obj (S.A.over T')).obj.obj W)
        (p : P.sheaf.obj.obj W),
        u.hom.app W (a • p) = grpT'.hom.app W a • u.hom.app W p := by
    intro P R u W a p
    obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T') W).surjective a
    change (x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj W.unop))
        (Torsor.pullbackGroupEquiv J S.A f W
          (abelianSheafToGrpSheafObjEquiv (S.A.over T') W m) •
          (show x.obj.torsor.sheaf.obj.obj (op ((Over.map f).obj W.unop)) from p)) =
      Torsor.pullbackGroupEquiv J S.A f W
          (grpT'.hom.app W (abelianSheafToGrpSheafObjEquiv (S.A.over T') W m)) •
        (x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj W.unop))
          (show x.obj.torsor.sheaf.obj.obj (op ((Over.map f).obj W.unop)) from p)
    rw [Torsor.pullbackGroupEquiv_apply, Sheaf.Torsor.toMap_smul,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      Torsor.pullbackGroupEquiv_apply]
    erw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv (S.scaleA T r)
      (op ((Over.map f).obj W.unop)) m]
    rw [← hA W.unop]
    rfl
  let forward (x : S.Q.obj ⟨op T⟩) :
      ((S.scalePush T' r').obj (pull.obj x.obj)).torsor ⟶
        (pull.obj ((S.scalePush T r).obj x.obj)).torsor :=
    Sheaf.Torsor.mapLift (R := (pull.obj ((S.scalePush T r).obj x.obj)).torsor)
      ((J.overMapPullback (Type 0) f).map (x.obj.torsor.toMap grpT))
      (fun W a p => hu x W a p)
  have hsend (x : S.Q.obj ⟨op T⟩) (W : Over T') (p : (pull.obj x.obj).torsor.sheaf.obj.obj (op W)) :
      (forward x).hom.hom.app (op W) (((pull.obj x.obj).torsor.toMap grpT').hom.app (op W) p) =
        (x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj W)) p :=
    congrArg (fun k => k.hom.app (op W) p)
      (Sheaf.Torsor.toMap_mapLift (P := (pull.obj x.obj).torsor) (φ := grpT')
        (R := (pull.obj ((S.scalePush T r).obj x.obj)).torsor)
        ((J.overMapPullback (Type 0) f).map (x.obj.torsor.toMap grpT)) (fun W a q => hu x W a q))
  have hcompat (x : S.Q.obj ⟨op T⟩) (W : Over T')
      (p : ((S.scalePush T' r').obj (pull.obj x.obj)).torsor.sheaf.obj.obj (op W)) :
      (pull.obj ((S.scalePush T r).obj x.obj)).toB W ((forward x).hom.hom.app (op W) p) =
        ((S.scalePush T' r').obj (pull.obj x.obj)).toB W p := by
    let x' := pull.obj x.obj
    have hb : ∀ (Y : Over T') (p' : x'.torsor.sheaf.obj.obj (op Y)),
        (pull.obj ((S.scalePush T r).obj x.obj)).toB Y
            ((x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj Y)) p') =
          (S.scaleB T' r').hom.app (op Y) (x'.toB Y p') := by
      intro Y p'
      have h1 := (Classical.choose_spec (x.obj.exists_unique_pushforward_toB
        (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r) ((Over.map f).obj Y)
        ((x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj Y)) p'))).1
          (𝟙 _) p' 0 (by simp; rfl)
      simp only [op_id, CategoryTheory.Functor.map_id, map_zero, add_zero] at h1
      rw [← hB Y] at h1
      exact (QuotientObject.pushforwardToB_def (S.scaleA T r) (S.scaleB T r)
        (S.scaleComm T r) x.obj ((Over.map f).obj Y) _).trans h1
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def (S.scaleA T' r') (S.scaleB T' r')
      (S.scaleComm T' r') x' W p).symm
    refine (Classical.choose_spec (x'.exists_unique_pushforward_toB
      (S.scaleA T' r') (S.scaleB T' r') (S.scaleComm T' r') W p)).2 _ ?_
    intro Y u p' ν hq
    rw [(pull.obj ((S.scalePush T r).obj x.obj)).toB_natural u ((forward x).hom.hom.app (op W) p)]
    have hn := NatTrans.naturality_apply (forward x).hom.hom u.op p
    erw [← hn, hq, (forward x).map_smul,
      (pull.obj ((S.scalePush T r).obj x.obj)).equivariant Y ν, hsend, hb, add_comm]
  let objIso (x : S.Q.obj ⟨op T⟩) :
      (S.scalePush T' r').obj (pull.obj x.obj) ≅ pull.obj ((S.scalePush T r).obj x.obj) :=
    (Groupoid.isoEquivHom _ _).symm ⟨asIso (forward x), hcompat x⟩
  refine S.liftNatIsoQ T' (NatIso.ofComponents objIso fun {x y} u => ?_)
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  have h1 : ((S.scalePush T' r').map (pull.map u.hom)).toIso.hom.hom.hom.app (op W)
      (((pull.obj x.obj).torsor.toMap grpT').hom.app (op W) p) =
      ((pull.obj y.obj).torsor.toMap grpT').hom.app (op W)
        (u.hom.toIso.hom.hom.hom.app (op ((Over.map f).obj W)) p) :=
    congrArg (fun k => k.hom.app (op W) p)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T' r') (pull.map u.hom))
  have h2 : (pull.map ((S.scalePush T r).map u.hom)).toIso.hom.hom.hom.app (op W)
      ((x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj W)) p) =
      (y.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj W))
        (u.hom.toIso.hom.hom.hom.app (op ((Over.map f).obj W)) p) :=
    congrArg (fun k => k.hom.app (op ((Over.map f).obj W)) p)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T r) u.hom)
  change (forward y).hom.hom.app (op W)
      (((S.scalePush T' r').map (pull.map u.hom)).toIso.hom.hom.hom.app (op W)
        (((pull.obj x.obj).torsor.toMap grpT').hom.app (op W) p)) =
    (pull.map ((S.scalePush T r).map u.hom)).toIso.hom.hom.hom.app (op W)
      ((forward x).hom.hom.app (op W) (((pull.obj x.obj).torsor.toMap grpT').hom.app (op W) p))
  exact ((congrArg ((forward y).hom.hom.app (op W)) h1).trans (hsend y W _)).trans
    ((congrArg _ (hsend x W p)).trans h2).symm

lemma scaleQRestrictIso_hom_gen {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : S.Q.obj ⟨op T⟩) (W : Over T')
    (p : ((QuotientObject.pullbackFunctor (Scheme.fppfTopology.over X) S.A S.B S.δ f).obj
      x.obj).torsor.sheaf.obj.obj (op W)) :
    ((S.scaleQRestrictIso f r).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((((QuotientObject.pullbackFunctor (Scheme.fppfTopology.over X) S.A S.B S.δ f).obj
          x.obj).torsor.toMap
          ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T')).map
            (S.scaleA T' (f.left.appTop r)))).hom.app (op W) p) =
      (x.obj.torsor.toMap
        ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map
          (S.scaleA T r))).hom.app (op ((Over.map f).obj W)) p := by
  let J := Scheme.fppfTopology.over X
  let pull := QuotientObject.pullbackFunctor J S.A S.B S.δ f
  let r' := f.left.appTop r
  let grpT := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r)
  let grpT' := (abelianSheafToGrpSheaf (J.over T')).map (S.scaleA T' r')
  let u : (pull.obj x.obj).torsor.sheaf ⟶ (pull.obj ((S.scalePush T r).obj x.obj)).torsor.sheaf :=
    (J.overMapPullback (Type 0) f).map (x.obj.torsor.toMap grpT)
  have hu : ∀ (V : (Over T')ᵒᵖ) (a : ((abelianSheafToGrpSheaf (J.over T')).obj (S.A.over T')).obj.obj V)
      (q : (pull.obj x.obj).torsor.sheaf.obj.obj V),
      u.hom.app V (a • q) = grpT'.hom.app V a • u.hom.app V q := by
    intro V a q
    obtain ⟨m, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T') V).surjective a
    change (x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj V.unop))
        (Torsor.pullbackGroupEquiv J S.A f V
          (abelianSheafToGrpSheafObjEquiv (S.A.over T') V m) •
          (show x.obj.torsor.sheaf.obj.obj (op ((Over.map f).obj V.unop)) from q)) =
      Torsor.pullbackGroupEquiv J S.A f V
          (grpT'.hom.app V (abelianSheafToGrpSheafObjEquiv (S.A.over T') V m)) •
        (x.obj.torsor.toMap grpT).hom.app (op ((Over.map f).obj V.unop))
          (show x.obj.torsor.sheaf.obj.obj (op ((Over.map f).obj V.unop)) from q)
    rw [Torsor.pullbackGroupEquiv_apply, Sheaf.Torsor.toMap_smul,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      Torsor.pullbackGroupEquiv_apply]
    erw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv (S.scaleA T r)
      (op ((Over.map f).obj V.unop)) m]
    rw [← linearFormsSliceScale_pull_app S.eA S.addA f r V.unop]
    rfl
  exact toMap_mapLift_app (P := (pull.obj x.obj).torsor) (φ := grpT')
    (R := (pull.obj ((S.scalePush T r).obj x.obj)).torsor) u hu (op W) p

/-! ### Slice-level coherence of restriction with `id`, `comp`, `unit`, `zero`, `mul` -/

lemma scaleQRestrictIso_id (T : Over X) (r : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    eqToHom (congrArg (fun c => (S.scaleQ T c).obj ((S.Q.map (𝟙 T).op.toLoc).toFunctor.obj x))
        (by change Scheme.Hom.appTop (𝟙 T.left) r = r; rw [Scheme.Hom.id_appTop]; rfl :
          (Over.Hom.left (𝟙 T)).appTop r = r).symm) ≫
      (S.scaleQRestrictIso (𝟙 T) r).hom.app x ≫
      (S.Q.mapId ⟨op T⟩).hom.toNatTrans.app ((S.scaleQ T r).obj x) =
    (S.scaleQ T r).map ((S.Q.mapId ⟨op T⟩).hom.toNatTrans.app x) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let J := Scheme.fppfTopology.over X
  let grp := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r)
  let x' := (S.Q.map (𝟙 T).op.toLoc).toFunctor.obj x
  have hid : (Over.Hom.left (𝟙 T)).appTop r = r := by
    change Scheme.Hom.appTop (𝟙 T.left) r = r
    rw [Scheme.Hom.id_appTop]; rfl
  have h1 := S.eqToHom_scaleQ_gen T hid.symm x' W p
  have h2 := S.scaleQRestrictIso_hom_gen (𝟙 T) r x W p
  have hR : ((S.scaleQ T r).map ((S.Q.mapId ⟨op T⟩).hom.toNatTrans.app x)).hom.toIso.hom.hom.hom.app (op W)
      ((x'.obj.torsor.toMap grp).hom.app (op W) p) =
      (x.obj.torsor.toMap grp).hom.app (op W)
        (x.obj.torsor.sheaf.obj.map ((Over.mapId T).inv.app W).op p) :=
    congrArg (fun k => k.hom.app (op W) p)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T r)
        ((S.Q.mapId ⟨op T⟩).hom.toNatTrans.app x).hom)
  exact (congrArg (((S.Q.mapId ⟨op T⟩).hom.toNatTrans.app ((S.scaleQ T r).obj x)).hom.toIso.hom.hom.hom.app (op W))
    ((congrArg (((S.scaleQRestrictIso (𝟙 T) r).hom.app x).hom.toIso.hom.hom.hom.app (op W)) h1).trans h2)).trans
    ((NatTrans.naturality_apply (x.obj.torsor.toMap grp).hom ((Over.mapId T).inv.app W).op p).symm.trans hR.symm)

lemma scaleQRestrictIso_comp {T₀ T₁ T₂ : Over X} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (r : Γ(T₀.left, ⊤)) (x : S.Q.obj ⟨op T₀⟩) :
    eqToHom (congrArg (fun c => (S.scaleQ T₂ c).obj ((S.Q.map (g ≫ f).op.toLoc).toFunctor.obj x))
        (by
          change g.left.appTop (f.left.appTop r) = (g.left ≫ f.left).appTop r
          rw [Scheme.Hom.comp_appTop]; rfl)) ≫
      (S.scaleQRestrictIso (g ≫ f) r).hom.app x ≫
      (S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((S.scaleQ T₀ r).obj x) =
    (S.scaleQ T₂ (g.left.appTop (f.left.appTop r))).map
        ((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
      (S.scaleQRestrictIso g (f.left.appTop r)).hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫
      (S.Q.map g.op.toLoc).toFunctor.map ((S.scaleQRestrictIso f r).hom.app x) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T₂⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let J := Scheme.fppfTopology.over X
  let grp0 := (abelianSheafToGrpSheaf (J.over T₀)).map (S.scaleA T₀ r)
  let grp1 := (abelianSheafToGrpSheaf (J.over T₁)).map (S.scaleA T₁ (f.left.appTop r))
  let grp2 := (abelianSheafToGrpSheaf (J.over T₂)).map (S.scaleA T₂ (g.left.appTop (f.left.appTop r)))
  let xgf := (S.Q.map (g ≫ f).op.toLoc).toFunctor.obj x
  let xf := (S.Q.map f.op.toLoc).toFunctor.obj x
  have hcomp : g.left.appTop (f.left.appTop r) = (g ≫ f).left.appTop r := by
    change g.left.appTop (f.left.appTop r) = (g.left ≫ f.left).appTop r
    rw [Scheme.Hom.comp_appTop]; rfl
  have hL1 := S.eqToHom_scaleQ_gen T₂ hcomp xgf W p
  have hL2 := S.scaleQRestrictIso_hom_gen (g ≫ f) r x W p
  have hR1 : ((S.scaleQ T₂ (g.left.appTop (f.left.appTop r))).map
      ((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)).hom.toIso.hom.hom.hom.app (op W)
      ((xgf.obj.torsor.toMap grp2).hom.app (op W) p) =
      (((S.Q.map g.op.toLoc).toFunctor.obj xf).obj.torsor.toMap grp2).hom.app (op W)
        (x.obj.torsor.sheaf.obj.map ((Over.mapComp g f).inv.app W).op p) :=
    congrArg (fun k => k.hom.app (op W) p)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T₂ (g.left.appTop (f.left.appTop r)))
        ((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x).hom)
  have hR2 := S.scaleQRestrictIso_hom_gen g (f.left.appTop r) xf W
    (x.obj.torsor.sheaf.obj.map ((Over.mapComp g f).inv.app W).op p)
  have hR3 := S.scaleQRestrictIso_hom_gen f r x ((Over.map g).obj W)
    (x.obj.torsor.sheaf.obj.map ((Over.mapComp g f).inv.app W).op p)
  have hLHS : ((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((S.scaleQ T₀ r).obj x)).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQRestrictIso (g ≫ f) r).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((eqToHom (congrArg (fun c => (S.scaleQ T₂ c).obj xgf) hcomp)).hom.toIso.hom.hom.hom.app (op W)
          ((xgf.obj.torsor.toMap grp2).hom.app (op W) p))) =
      (x.obj.torsor.toMap grp0).hom.app (op ((Over.map f).obj ((Over.map g).obj W)))
        (x.obj.torsor.sheaf.obj.map ((Over.mapComp g f).inv.app W).op p) :=
    (congrArg _ ((congrArg _ hL1).trans hL2)).trans
      (NatTrans.naturality_apply (x.obj.torsor.toMap grp0).hom ((Over.mapComp g f).inv.app W).op p).symm
  have hRHS : ((S.Q.map g.op.toLoc).toFunctor.map ((S.scaleQRestrictIso f r).hom.app x)).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQRestrictIso g (f.left.appTop r)).hom.app xf).hom.toIso.hom.hom.hom.app (op W)
        (((S.scaleQ T₂ (g.left.appTop (f.left.appTop r))).map
          ((S.Q.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)).hom.toIso.hom.hom.hom.app (op W)
          ((xgf.obj.torsor.toMap grp2).hom.app (op W) p))) =
      (x.obj.torsor.toMap grp0).hom.app (op ((Over.map f).obj ((Over.map g).obj W)))
        (x.obj.torsor.sheaf.obj.map ((Over.mapComp g f).inv.app W).op p) :=
    (congrArg _ ((congrArg _ hR1).trans hR2)).trans hR3
  exact hLHS.trans hRHS.symm

/-- Restriction commutes with `scaleQUnitIso`. -/
lemma scaleQ_unit_restrict {T T' : Over X} (f : T' ⟶ T) (x : S.Q.obj ⟨op T⟩) :
    (S.scaleQUnitIso T').hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫
      eqToHom (congrArg (fun c => (S.scaleQ T' c).obj ((S.Q.map f.op.toLoc).toFunctor.obj x))
        (map_one f.left.appTop.hom).symm) ≫
      (S.scaleQRestrictIso f 1).hom.app x =
    (S.Q.map f.op.toLoc).toFunctor.map ((S.scaleQUnitIso T).hom.app x) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T'⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext
  ext ⟨W⟩ p
  let x' := (S.Q.map f.op.toLoc).toFunctor.obj x
  have h1 := S.scaleQUnitIso_hom_gen T' x' W p
  have h2 := S.eqToHom_scaleQ_gen T' (map_one f.left.appTop.hom).symm x' W p
  have h3 := S.scaleQRestrictIso_hom_gen f 1 x W p
  have h4 := S.scaleQUnitIso_hom_gen T x ((Over.map f).obj W) p
  exact ((congrArg _ ((congrArg _ h1).trans h2)).trans h3).trans h4.symm

/-- Restriction commutes with `scaleQZeroIso`. -/
lemma scaleQ_zero_restrict {T T' : Over X} (f : T' ⟶ T) (x : S.Q.obj ⟨op T⟩) :
    eqToHom (congrArg (fun c => (S.scaleQ T' c).obj ((S.Q.map f.op.toLoc).toFunctor.obj x))
        (map_zero f.left.appTop.hom).symm) ≫
      (S.scaleQRestrictIso f 0).hom.app x ≫
      (S.Q.map f.op.toLoc).toFunctor.map ((S.scaleQZeroIso T).hom.app x) =
    (S.scaleQZeroIso T').hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫
      (S.zeroQuotObjPullIso f).inv := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T'⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let J := Scheme.fppfTopology.over X
  let x' := (S.Q.map f.op.toLoc).toFunctor.obj x
  let grp0' := (abelianSheafToGrpSheaf (J.over T')).map (S.scaleA T' 0)
  have hL1 := S.eqToHom_scaleQ_gen T' (map_zero f.left.appTop.hom).symm x' W p
  have hL2 := S.scaleQRestrictIso_hom_gen f 0 x W p
  have hL3 := S.scaleQZeroIso_hom_gen T x ((Over.map f).obj W) p
  have hR1 := S.scaleQZeroIso_hom_gen T' x' W p
  have h1 : (S.zeroQuotObjPullIso f).hom.hom.toIso.hom.hom.hom.app (op W)
      ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op ((Over.map f).obj W))
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) (Multiplicative.ofAdd 0))) =
      (S.zeroQuotObjTriv T').iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) (Multiplicative.ofAdd 0)) := by
    dsimp only [zeroQuotObjPullIso, zeroQuotObjTriv]
    have h := S.trivialQuotObjPullIso_hom_apply f
      ((Over.mkIdTerminal (X := X)).from T ≫ S.zero) W (Multiplicative.ofAdd 0)
    have htriv_eq : ∀ {c₁ c₂ : T' ⟶ S.H} (hc : c₁ = c₂) (q : _),
        (eqToHom (congrArg (S.trivialQuotObj T') hc)).hom.toIso.hom.hom.hom.app (op W)
          ((S.trivialQuotObjTriv T' c₁).iso.hom.hom.hom.app (op W) q) =
        (S.trivialQuotObjTriv T' c₂).iso.hom.hom.hom.app (op W) q := by
      rintro c₁ _ rfl q; rfl
    have hc : f ≫ (Over.mkIdTerminal (X := X)).from T ≫ S.zero =
        (Over.mkIdTerminal (X := X)).from T' ≫ S.zero := by
      rw [← Category.assoc]; congr 1; exact (Over.mkIdTerminal (X := X)).hom_ext _ _
    exact (congrArg _ h).trans (htriv_eq hc _)
  let q0 := (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op ((Over.map f).obj W))
    (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) (Multiplicative.ofAdd 0))
  have hinv : (S.zeroQuotObjPullIso f).inv.hom.toIso.hom.hom.hom.app (op W)
      ((S.zeroQuotObjPullIso f).hom.hom.toIso.hom.hom.hom.app (op W) q0) = q0 :=
    congrArg (fun k => k.hom.toIso.hom.hom.hom.app (op W) q0) (S.zeroQuotObjPullIso f).hom_inv_id
  have hLHS : ((S.scaleQZeroIso T).hom.app x).hom.toIso.hom.hom.hom.app (op ((Over.map f).obj W))
      (((S.scaleQRestrictIso f 0).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((eqToHom (congrArg (fun c => (S.scaleQ T' c).obj x') (map_zero f.left.appTop.hom).symm)).hom.toIso.hom.hom.hom.app (op W)
          ((x'.obj.torsor.toMap grp0').hom.app (op W) p))) =
      (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op ((Over.map f).obj W))
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) (Multiplicative.ofAdd 0)) :=
    (congrArg _ ((congrArg _ hL1).trans hL2)).trans hL3
  have hRHS : (S.zeroQuotObjPullIso f).inv.hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQZeroIso T').hom.app x').hom.toIso.hom.hom.hom.app (op W)
        ((x'.obj.torsor.toMap grp0').hom.app (op W) p)) =
      (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op ((Over.map f).obj W))
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) (Multiplicative.ofAdd 0)) :=
    ((congrArg ((S.zeroQuotObjPullIso f).inv.hom.toIso.hom.hom.hom.app (op W)) hR1).trans
      (congrArg ((S.zeroQuotObjPullIso f).inv.hom.toIso.hom.hom.hom.app (op W)) h1.symm)).trans hinv
  exact hLHS.trans hRHS.symm

/-- Restriction commutes with `scaleQMulIso`. -/
lemma scaleQ_mul_restrict {T T' : Over X} (f : T' ⟶ T) (r t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    (S.scaleQMulIso T' (f.left.appTop r) (f.left.appTop t)).hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫
      (S.scaleQ T' (f.left.appTop r)).map ((S.scaleQRestrictIso f t).hom.app x) ≫
      (S.scaleQRestrictIso f r).hom.app ((S.scaleQ T t).obj x) =
    eqToHom (congrArg (fun c => (S.scaleQ T' c).obj ((S.Q.map f.op.toLoc).toFunctor.obj x))
        (map_mul f.left.appTop.hom r t).symm) ≫
      (S.scaleQRestrictIso f (r * t)).hom.app x ≫
      (S.Q.map f.op.toLoc).toFunctor.map ((S.scaleQMulIso T r t).hom.app x) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T'⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let J := Scheme.fppfTopology.over X
  let x' := (S.Q.map f.op.toLoc).toFunctor.obj x
  let grp' (φ : S.A.over T' ⟶ S.A.over T') := (abelianSheafToGrpSheaf (J.over T')).map φ
  let qt := (x'.obj.torsor.toMap (grp' (S.scaleA T' (f.left.appTop t)))).hom.app (op W) p
  have hL1 := S.scaleQMulIso_hom_gen T' (f.left.appTop r) (f.left.appTop t) x' W p
  have hpush : ((S.scaleQ T' (f.left.appTop r)).map ((S.scaleQRestrictIso f t).hom.app x)).hom.toIso.hom.hom.hom.app (op W)
      ((((S.scalePush T' (f.left.appTop t)).obj x'.obj).torsor.toMap (grp' (S.scaleA T' (f.left.appTop r)))).hom.app (op W) qt) =
      ((((S.Q.map f.op.toLoc).toFunctor.obj ((S.scaleQ T t).obj x)).obj.torsor.toMap
        (grp' (S.scaleA T' (f.left.appTop r)))).hom.app (op W)
        (((S.scaleQRestrictIso f t).hom.app x).hom.toIso.hom.hom.hom.app (op W) qt)) :=
    congrArg (fun k => k.hom.app (op W) qt)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T' (f.left.appTop r))
        ((S.scaleQRestrictIso f t).hom.app x).hom)
  have hL2 := S.scaleQRestrictIso_hom_gen f t x W p
  have hL3 := S.scaleQRestrictIso_hom_gen f r ((S.scaleQ T t).obj x) W
    ((x.obj.torsor.toMap
      ((abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T t))).hom.app (op ((Over.map f).obj W)) p)
  have hR1 := S.eqToHom_scaleQ_gen T' (map_mul f.left.appTop.hom r t).symm x' W p
  have hR2 := S.scaleQRestrictIso_hom_gen f (r * t) x W p
  have hR3 := S.scaleQMulIso_hom_gen T r t x ((Over.map f).obj W) p
  have hLHS : ((S.scaleQRestrictIso f r).hom.app ((S.scaleQ T t).obj x)).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQ T' (f.left.appTop r)).map ((S.scaleQRestrictIso f t).hom.app x)).hom.toIso.hom.hom.hom.app (op W)
        (((S.scaleQMulIso T' (f.left.appTop r) (f.left.appTop t)).hom.app x').hom.toIso.hom.hom.hom.app (op W)
          ((x'.obj.torsor.toMap (grp' (S.scaleA T' (f.left.appTop r * f.left.appTop t)))).hom.app (op W) p))) =
      (((S.scalePush T t).obj x.obj).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r))).hom.app (op ((Over.map f).obj W))
        ((x.obj.torsor.toMap
          ((abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T t))).hom.app (op ((Over.map f).obj W)) p) :=
    (congrArg _ (((congrArg _ hL1).trans hpush).trans (congrArg _ hL2))).trans hL3
  have hRHS : ((S.scaleQMulIso T r t).hom.app x).hom.toIso.hom.hom.hom.app (op ((Over.map f).obj W))
      (((S.scaleQRestrictIso f (r * t)).hom.app x).hom.toIso.hom.hom.hom.app (op W)
        ((eqToHom (congrArg (fun c => (S.scaleQ T' c).obj x') (map_mul f.left.appTop.hom r t).symm)).hom.toIso.hom.hom.hom.app (op W)
          ((x'.obj.torsor.toMap (grp' (S.scaleA T' (f.left.appTop r * f.left.appTop t)))).hom.app (op W) p))) =
      (((S.scalePush T t).obj x.obj).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r))).hom.app (op ((Over.map f).obj W))
        ((x.obj.torsor.toMap
          ((abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T t))).hom.app (op ((Over.map f).obj W)) p) :=
    (congrArg _ ((congrArg _ hR1).trans hR2)).trans hR3
  exact hLHS.trans hRHS.symm

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
