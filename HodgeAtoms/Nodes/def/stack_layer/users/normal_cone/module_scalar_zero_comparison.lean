module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}
  {A B : Sheaf J AddCommGrpCat.{w}}

/-- Pushforward along the zero chain endomorphism of `d`, as an endofunctor of the fibre
`[B/A](U)`. -/
def zeroPushforward (d : A ⟶ B) (U : C) :
    sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d U :=
  QuotientObject.pushforward (J := J.over U) (0 : A.over U ⟶ A.over U)
    (0 : B.over U ⟶ B.over U) (by simp)

/-- For any morphism `d` of sheaves of abelian groups, the pushforward along its zero chain
endomorphism is uniquely isomorphic to the constant functor at the Picard unit. -/
@[blueprint "module_scalar_zero_comparison"]
theorem moduleScalar_zero_comparison (d : A ⟶ B) (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      sliceContractedMonoidal J _ _ d U
    ∀ (μ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W))
      (e : QuotientObject.Trivialization J A B d U
        (𝟙_ (sliceQuotientObjects J A B d U)) 0)
      (hbal : ∀ (x y : sliceQuotientObjects J A B d U)
        (W : Over U) (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        μ x y W (abelianSheafToGrpSheafObjEquiv (A.over U)
          (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (A.over U)
            (op W) (Multiplicative.ofAdd a) • μ x y W p q)
      (hunit : ∀ (y : sliceQuotientObjects J A B d U)
        (W : Over U) (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (μ _ y W (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U)
              (op W) (Multiplicative.ofAdd 0))) q) = q),
    ∃! z : zeroPushforward d U ≅
        (Functor.const _).obj (𝟙_ (sliceQuotientObjects J A B d U)),
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (μ _ y W ((z.hom.app x).toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (0 : A.over U ⟶ A.over U))).hom.app (op W) p)) q) = q := by
  intro μ e hbal hunit
  letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
    sliceContractedMonoidal J _ _ d U
  let unitObj : sliceQuotientObjects J A B d U := 𝟙_ (sliceQuotientObjects J A B d U)
  let e0 : ∀ W : Over U, unitObj.torsor.sheaf.obj.obj (op W) := fun W =>
    e.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
  have he0_nat : ∀ {W W' : Over U} (g : W' ⟶ W),
      unitObj.torsor.sheaf.obj.map g.op (e0 W) = e0 W' := by
    intro W W' g
    dsimp only [e0]
    have hnat := ConcreteCategory.congr_hom (e.iso.hom.hom.hom.naturality g.op)
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
    change e.iso.hom.hom.hom.app (op W')
        (((Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))).sheaf.obj.map
          g.op) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) =
      unitObj.torsor.sheaf.obj.map g.op
        (e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) at hnat
    rw [← hnat]
    congr 1
    change ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map g.op
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)) = _
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    change abelianSheafToGrpSheafObjEquiv (A.over U) (op W')
        (Multiplicative.ofAdd (((A.over U).obj.map g.op).hom 0)) = _
    rw [map_zero]
  have hmap_zero : ∀ (W : (Over U)ᵒᵖ)
      (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W),
      ((abelianSheafToGrpSheaf (J.over U)).map (0 : A.over U ⟶ A.over U)).hom.app W g =
        1 := by
    intro W g
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) W).surjective g
    have h0 := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv
      (J := J.over U) (0 : A.over U ⟶ A.over U) W a
    rw [h0]
    change abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd 0) = 1
    exact map_one _
  let u : ∀ x : sliceQuotientObjects J A B d U, x.torsor.sheaf ⟶ unitObj.torsor.sheaf := fun x =>
    ⟨{ app := fun W => TypeCat.ofHom (fun _ => e0 W.unop)
       naturality := fun W W' f => by
         ext p
         exact (he0_nat f.unop).symm }⟩
  have hu : ∀ (x : sliceQuotientObjects J A B d U) (W : (Over U)ᵒᵖ)
      (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W)
      (p : x.torsor.sheaf.obj.obj W),
      (u x).hom.app W (g • p) =
        ((abelianSheafToGrpSheaf (J.over U)).map
          (0 : A.over U ⟶ A.over U)).hom.app W g • (u x).hom.app W p := by
    intro x W g p
    rw [hmap_zero W g, one_smul]
    rfl
  let f : ∀ x : sliceQuotientObjects J A B d U,
      x.torsor.map ((abelianSheafToGrpSheaf (J.over U)).map
        (0 : A.over U ⟶ A.over U)) ⟶ unitObj.torsor := fun x =>
    x.torsor.mapLift (u x) (hu x)
  have hf_toMap : ∀ (x : sliceQuotientObjects J A B d U) (W : (Over U)ᵒᵖ)
      (p : x.torsor.sheaf.obj.obj W),
      (f x).hom.hom.app W
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (0 : A.over U ⟶ A.over U))).hom.app W p) = e0 W.unop := by
    intro x W p
    exact congrArg (fun k : x.torsor.sheaf ⟶ unitObj.torsor.sheaf => k.hom.app W p)
      (Sheaf.Torsor.toMap_mapLift (u x) (hu x))
  let fIso : ∀ x : sliceQuotientObjects J A B d U,
      ((zeroPushforward d U).obj x).torsor ≅ unitObj.torsor := fun x =>
    @asIso _ _ _ _ (f x) (IsGroupoid.all_isIso (f x))
  have hcompat : ∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
      (q : ((zeroPushforward d U).obj x).torsor.sheaf.obj.obj (op W)),
      unitObj.toB W ((fIso x).hom.hom.hom.app (op W) q) =
        ((zeroPushforward d U).obj x).toB W q := by
    intro x W q
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def
      (0 : A.over U ⟶ A.over U) (0 : B.over U ⟶ B.over U) (by simp) x W q).symm
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB
      (0 : A.over U ⟶ A.over U) (0 : B.over U ⟶ B.over U) (by simp) W q)).2
    intro Y g p ν hq
    have h1 : (B.over U).obj.map g.op (unitObj.toB W ((f x).hom.hom.app (op W) q)) =
        unitObj.toB Y (unitObj.torsor.sheaf.obj.map g.op ((f x).hom.hom.app (op W) q)) :=
      unitObj.toB_natural g _
    have h2 : unitObj.torsor.sheaf.obj.map g.op ((f x).hom.hom.app (op W) q) =
        (f x).hom.hom.app (op Y) (((zeroPushforward d U).obj x).torsor.sheaf.obj.map g.op q) :=
      (ConcreteCategory.congr_hom ((f x).hom.hom.naturality g.op) q).symm
    change (B.over U).obj.map g.op (unitObj.toB W ((f x).hom.hom.app (op W) q)) = _
    rw [h1, h2]
    change unitObj.toB Y ((f x).hom.hom.app (op Y)
        ((x.torsor.map ((abelianSheafToGrpSheaf (J.over U)).map
          (0 : A.over U ⟶ A.over U))).sheaf.obj.map g.op q)) = _
    rw [hq, (f x).map_smul, hf_toMap x (op Y) p, unitObj.equivariant]
    have he0B : unitObj.toB Y (e0 Y) = 0 := by
      dsimp only [e0]
      rw [e.toB_eq Y 0, map_zero, map_zero, add_zero]
    have hsmulN : (0 : B.over U ⟶ B.over U).hom.app (op Y) (x.toB Y p) = 0 := rfl
    rw [he0B, add_zero, hsmulN, zero_add]
  let zApp : ∀ x : sliceQuotientObjects J A B d U,
      (zeroPushforward d U).obj x ⟶ unitObj := fun x =>
    ⟨fIso x, hcompat x⟩
  let z : zeroPushforward d U ≅ (Functor.const _).obj unitObj :=
    NatIso.ofComponents (fun x => asIso (zApp x)) (by
      intro x y α
      apply QuotientIso.ext
      apply Iso.ext
      apply Sheaf.Torsor.map_hom_ext
      ext W p
      change (f y).hom.hom.app W
          ((α.pushforwardCarrierMap (0 : A.over U ⟶ A.over U)).hom.hom.app W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (0 : A.over U ⟶ A.over U))).hom.app W p)) =
        (f x).hom.hom.app W
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (0 : A.over U ⟶ A.over U))).hom.app W p)
      have hmap : (α.pushforwardCarrierMap (0 : A.over U ⟶ A.over U)).hom.hom.app W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (0 : A.over U ⟶ A.over U))).hom.app W p) =
          (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (0 : A.over U ⟶ A.over U))).hom.app W (α.toIso.hom.hom.hom.app W p) :=
        congrArg (fun k => k.hom.app W p)
          (Sheaf.Torsor.toMap_mapLift _ _ :
            x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (0 : A.over U ⟶ A.over U)) ≫
              (α.pushforwardCarrierMap (0 : A.over U ⟶ A.over U)).hom = _)
      rw [hmap]
      exact (hf_toMap y W _).trans (hf_toMap x W p).symm)
  have hz : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (λ_ y).hom.toIso.hom.hom.hom.app (op W)
        (μ _ y W ((z.hom.app x).toIso.hom.hom.hom.app (op W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (0 : A.over U ⟶ A.over U))).hom.app (op W) p)) q) = q := by
    intro x y W p q
    change (λ_ y).hom.toIso.hom.hom.hom.app (op W)
      (μ _ y W ((f x).hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (0 : A.over U ⟶ A.over U))).hom.app (op W) p)) q) = q
    rw [hf_toMap x (op W) p]
    exact hunit y W q
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  apply Iso.ext
  ext x
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext W p
  let W0 : Over U := W.unop
  let e1 : unitObj.torsor.sheaf.obj.obj (op W0) :=
    (z'.hom.app x).toIso.hom.hom.hom.app (op W0)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (0 : A.over U ⟶ A.over U))).hom.app (op W0) p)
  let e2 : unitObj.torsor.sheaf.obj.obj (op W0) :=
    (z.hom.app x).toIso.hom.hom.hom.app (op W0)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (0 : A.over U ⟶ A.over U))).hom.app (op W0) p)
  change e1 = e2
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W0)) e2 e1
  obtain ⟨a, ha⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op W0)).surjective g
  have h1 : (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W0) (μ _ unitObj W0 e1 e1) = e1 :=
    hz' x unitObj W0 p e1
  have h2 : (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W0) (μ _ unitObj W0 e2 e1) = e1 :=
    hz x unitObj W0 p e1
  have hμ : μ _ unitObj W0 (g • e2) e1 = g • μ _ unitObj W0 e2 e1 := by
    rw [← ha]
    exact hbal unitObj unitObj W0 (Multiplicative.toAdd a) e2 e1
  have hge1 : g • e1 =
      (1 : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W0)) • e1 := by
    calc
      g • e1 = g • (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W0) (μ _ unitObj W0 e2 e1) := by
        rw [h2]
      _ = (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W0) (g • μ _ unitObj W0 e2 e1) :=
        ((λ_ unitObj).hom.toIso.hom.map_smul (op W0) g _).symm
      _ = (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W0) (μ _ unitObj W0 (g • e2) e1) := by
        rw [hμ]
      _ = (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W0) (μ _ unitObj W0 e1 e1) := by
        rw [hg]
      _ = e1 := h1
      _ = (1 : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W0)) • e1 :=
        (one_smul _ _).symm
  have hg1 : g = 1 := unitObj.torsor.smul_left_injective e1 hge1
  rw [← hg, hg1, one_smul]

/-- The unique zero comparison `h(0) ≅` the constant functor at the unit, for the given
contracted-product representative `μ` with unit trivialization `e` and laws `hbal`, `hunit`. -/
@[no_expose] def moduleScalarZero (δ : M ⟶ N) (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    ∀ (μ : ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W))
      (e : QuotientObject.Trivialization J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U
        (𝟙_ (sliceQuotientObjects J ((SheafOfModules.toSheaf O).obj M)
          ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U)) 0)
      (hbal : ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
        (W : Over U) (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        μ x y W (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • μ x y W p q)
      (hunit : ∀ (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
        (W : Over U) (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (μ _ y W (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) q) = q),
    moduleScalar δ U (0 : O.obj.obj (op U)) ≅
      (Functor.const _).obj (𝟙_ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)) :=
  fun μ e hbal hunit => eqToIso (QuotientObject.pushforward_congr
    (sliceSMul_zero M U) (sliceSMul_zero N U) _ _) ≪≫
    Classical.choose (moduleScalar_zero_comparison
      ((SheafOfModules.toSheaf O).map δ) U μ e hbal hunit)

/-- The zero comparison sends the generator at the zero scalar to the zero section of the
trivialization `e`. -/
theorem moduleScalarZero_hom_gen (δ : M ⟶ N) (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
    ∀ (μ : ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W))
      (e : QuotientObject.Trivialization J ((SheafOfModules.toSheaf O).obj M)
        ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U
        (𝟙_ (sliceQuotientObjects J ((SheafOfModules.toSheaf O).obj M)
          ((SheafOfModules.toSheaf O).obj N) ((SheafOfModules.toSheaf O).map δ) U)) 0)
      (hbal : ∀ (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
        (W : Over U) (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        μ x y W (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
          (op W) (Multiplicative.ofAdd a) • p) q =
          abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd a) • μ x y W p q)
      (hunit : ∀ (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U)
        (W : Over U) (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (μ _ y W (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
              (op W) (Multiplicative.ofAdd 0))) q) = q)
      (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      ((moduleScalarZero δ U μ e hbal hunit).hom.app x).toIso.hom.hom.hom.app (op W)
          (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p) =
        e.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
            (op W) (Multiplicative.ofAdd 0)) := by
  intro μ e hbal hunit x W p
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  let d := (SheafOfModules.toSheaf O).map δ
  let unitObj : sliceQuotientObjects J _ _ d U := 𝟙_ (sliceQuotientObjects J _ _ d U)
  let e0 : unitObj.torsor.sheaf.obj.obj (op W) :=
    e.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
        (op W) (Multiplicative.ofAdd 0))
  let z : zeroPushforward d U ≅ (Functor.const _).obj unitObj :=
    Classical.choose (moduleScalar_zero_comparison d U μ e hbal hunit)
  let a : unitObj.torsor.sheaf.obj.obj (op W) :=
    (z.hom.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (0 : (((SheafOfModules.toSheaf O).obj M).over U) ⟶
          (((SheafOfModules.toSheaf O).obj M).over U)))).hom.app (op W) p)
  have h2 : (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W) (μ _ unitObj W a e0) = e0 :=
    (Classical.choose_spec (moduleScalar_zero_comparison d U μ e hbal hunit)).1
      x unitObj W p e0
  have h1 : (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W) (μ _ unitObj W e0 e0) = e0 :=
    hunit unitObj W e0
  let G := ((abelianSheafToGrpSheaf (J.over U)).obj
    (((SheafOfModules.toSheaf O).obj M).over U)).obj.obj (op W)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a e0
  obtain ⟨α, hα⟩ := (abelianSheafToGrpSheafObjEquiv
    (((SheafOfModules.toSheaf O).obj M).over U) (op W)).surjective g
  have hμ : μ unitObj unitObj W (g • a) e0 = g • μ unitObj unitObj W a e0 := by
    rw [← hα]
    exact hbal unitObj unitObj W (Multiplicative.toAdd α) a e0
  have hge0 : g • e0 = (1 : G) • e0 := by
    calc
      g • e0 = g • (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W)
          (μ _ unitObj W a e0) := by rw [h2]
      _ = (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W)
            (g • μ _ unitObj W a e0) :=
        ((λ_ unitObj).hom.toIso.hom.map_smul (op W) g _).symm
      _ = (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W)
            (μ _ unitObj W (g • a) e0) := by rw [hμ]
      _ = (λ_ unitObj).hom.toIso.hom.hom.hom.app (op W)
            (μ _ unitObj W e0 e0) := by rw [hg]
      _ = e0 := h1
      _ = (1 : G) • e0 := (one_smul _ _).symm
  have hg1 : g = 1 := unitObj.torsor.smul_left_injective e0 hge0
  have hae : a = e0 := by
    rw [← hg, hg1, one_smul]
  have hEq : ∀ {A B A' B' : Sheaf (J.over U) AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {φ₀ φ₀' : A ⟶ A'} {φ₁ φ₁' : B ⟶ B'}
      (h₀ : φ₀ = φ₀') (h₁ : φ₁ = φ₁')
      (c : d ≫ φ₁ = φ₀ ≫ d') (c' : d ≫ φ₁' = φ₀' ≫ d')
      (y : QuotientObject (J.over U) A B d) (X : Over U)
      (q : y.torsor.sheaf.obj.obj (op X)),
      (((eqToIso (QuotientObject.pushforward_congr h₀ h₁ c c')).hom.app y).toIso.hom.hom.hom.app
          (op X)
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op X) q)) =
        (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀')).hom.app (op X) q := by
    intro A B A' B' d d' φ₀ φ₀' φ₁ φ₁' h₀ h₁ c c' y X q
    subst h₀
    subst h₁
    rfl
  let dU := ((J.overPullback AddCommGrpCat U).map d)
  have hconv := hEq (d := dU) (d' := dU) (sliceSMul_zero M U) (sliceSMul_zero N U)
    (sliceSMul_comm δ U 0) (by simp) x W p
  simp only [moduleScalarZero, Iso.trans_hom]
  change (z.hom.app x).toIso.hom.hom.hom.app (op W)
      (((eqToIso (QuotientObject.pushforward_congr (sliceSMul_zero M U) (sliceSMul_zero N U)
        _ _)).hom.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U (0 : O.obj.obj (op U)) x W p)) = e0
  simp only [moduleScalarGen]
  rw [hconv]
  exact hae

end HodgeAtoms.Stack



