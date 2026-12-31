module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_section

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

universe u₁ v₁ u₂ v₂

/-- Oplax unit compatibility for a monoidal functor between quotient fibres on possibly
different sites, when sections are transported along a functor `i` on the slice categories. -/
theorem sliceQuotient_monoidal_eta_section_transport
    {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [∀ U : C₁, HasWeakSheafify (J₁.over U) (Type w)]
    [∀ U : C₁, (J₁.over U).WEqualsLocallyBijective (Type w)]
    [∀ U : C₂, HasWeakSheafify (J₂.over U) (Type w)]
    [∀ U : C₂, (J₂.over U).WEqualsLocallyBijective (Type w)]
    {A B : Sheaf J₁ AddCommGrpCat.{w}} {d : A ⟶ B}
    {A' B' : Sheaf J₂ AddCommGrpCat.{w}} {d' : A' ⟶ B'}
    {U₁ : C₁} {U₂ : C₂} (i : Over U₂ ⥤ Over U₁)
    (F : sliceQuotientObjects J₁ A B d U₁ ⥤ sliceQuotientObjects J₂ A' B' d' U₂) :
    letI : MonoidalCategory (sliceQuotientObjects J₁ A B d U₁) :=
      quotientPicardMonoidal J₁ (Arrow.mk d) ⟨op U₁⟩
    letI : MonoidalCategory (sliceQuotientObjects J₂ A' B' d' U₂) :=
      quotientPicardMonoidal J₂ (Arrow.mk d') ⟨op U₂⟩
    ∀ [F.Monoidal]
      (Fsec : ∀ (x : sliceQuotientObjects J₁ A B d U₁) (W : Over U₂),
        x.torsor.sheaf.obj.obj (op (i.obj W)) →
        (F.obj x).torsor.sheaf.obj.obj (op W))
      (hmap : ∀ {x y : sliceQuotientObjects J₁ A B d U₁} (f : x ⟶ y) (W : Over U₂)
          (p : x.torsor.sheaf.obj.obj (op (i.obj W))),
        (F.map f).toIso.hom.hom.hom.app (op W) (Fsec x W p) =
          Fsec y W (f.toIso.hom.hom.hom.app (op (i.obj W)) p))
      (hten : ∀ (x y : sliceQuotientObjects J₁ A B d U₁) (W : Over U₂)
          (p : x.torsor.sheaf.obj.obj (op (i.obj W)))
          (q : y.torsor.sheaf.obj.obj (op (i.obj W))),
        (Functor.LaxMonoidal.μ F x y).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J₂ A' B' d' U₂ (F.obj x) (F.obj y) W
              (Fsec x W p) (Fsec y W q)) =
          Fsec (x ⊗ y) W
            (quotientPicardSection J₁ A B d U₁ x y (i.obj W) p q))
      (W : Over U₂)
      (e : (𝟙_ (sliceQuotientObjects J₁ A B d U₁)).torsor.sheaf.obj.obj (op (i.obj W)))
      (he : ∀ (y : sliceQuotientObjects J₁ A B d U₁)
          (q : y.torsor.sheaf.obj.obj (op (i.obj W))),
        (λ_ y).hom.toIso.hom.hom.hom.app (op (i.obj W))
          (quotientPicardSection J₁ A B d U₁ _ y (i.obj W) e q) = q)
      (e' : (𝟙_ (sliceQuotientObjects J₂ A' B' d' U₂)).torsor.sheaf.obj.obj (op W))
      (he' : ∀ (y : sliceQuotientObjects J₂ A' B' d' U₂)
          (q : y.torsor.sheaf.obj.obj (op W)),
        (λ_ y).hom.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J₂ A' B' d' U₂ _ y W e' q) = q),
      (Functor.OplaxMonoidal.η F).toIso.hom.hom.hom.app (op W) (Fsec _ W e) = e' := by
  letI : MonoidalCategory (sliceQuotientObjects J₁ A B d U₁) :=
    quotientPicardMonoidal J₁ (Arrow.mk d) ⟨op U₁⟩
  letI : MonoidalCategory (sliceQuotientObjects J₂ A' B' d' U₂) :=
    quotientPicardMonoidal J₂ (Arrow.mk d') ⟨op U₂⟩
  intro hF Fsec hmap hten W e he e' he'
  let X : sliceQuotientObjects J₁ A B d U₁ := 𝟙_ (sliceQuotientObjects J₁ A B d U₁)
  let ε : 𝟙_ (sliceQuotientObjects J₂ A' B' d' U₂) ⟶ F.obj X :=
    Functor.LaxMonoidal.ε F
  have hspec' := (quotientPicardSection_spec J₂ A' B' d').1 U₂
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J₂.over U₂)).obj (A'.over U₂)).obj.obj (op W))
    (Fsec X W e) (ε.toIso.hom.hom.hom.app (op W) e')
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U₂) (op W)).surjective g
  have hu : (λ_ (F.obj X)).hom =
      (ε ▷ F.obj X) ≫ Functor.LaxMonoidal.μ F X X ≫ F.map (λ_ X).hom :=
    Functor.LaxMonoidal.left_unitality F X
  have hw : ε ▷ F.obj X = ε ⊗ₘ 𝟙 (F.obj X) :=
    (MonoidalCategory.tensorHom_id ε (F.obj X)).symm
  have h₁ : (ε ▷ F.obj X).toIso.hom.hom.hom.app (op W)
      (quotientPicardSection J₂ A' B' d' U₂ _ (F.obj X) W e' (Fsec X W e)) =
      quotientPicardSection J₂ A' B' d' U₂ (F.obj X) (F.obj X) W
        (ε.toIso.hom.hom.hom.app (op W) e') (Fsec X W e) := by
    rw [hw]
    exact hspec'.2.2.2.2.2.2.2.2 ε (𝟙 (F.obj X)) W e' (Fsec X W e)
  have h₂ : Fsec X W e =
      (F.map (λ_ X).hom).toIso.hom.hom.hom.app (op W)
        ((Functor.LaxMonoidal.μ F X X).toIso.hom.hom.hom.app (op W)
          ((ε ▷ F.obj X).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J₂ A' B' d' U₂ _ (F.obj X) W e' (Fsec X W e)))) :=
    (he' (F.obj X) (Fsec X W e)).symm.trans
      (congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J₂ A' B' d' U₂ _ (F.obj X) W e' (Fsec X W e))) hu)
  have h₃ : Fsec X W e = abelianSheafToGrpSheafObjEquiv (A'.over U₂) (op W) a •
      Fsec X W e := by
    refine h₂.trans ?_
    rw [h₁, ← hg]
    have hbal := (hspec'.2.1 (F.obj X) (F.obj X) W a.toAdd
      (Fsec X W e) (Fsec X W e)).1
    have ha : Multiplicative.ofAdd a.toAdd = a := rfl
    rw [ha] at hbal
    rw [hbal, (Functor.LaxMonoidal.μ F X X).toIso.hom.map_smul,
      (F.map (λ_ X).hom).toIso.hom.map_smul, hten X X W e e,
      hmap (λ_ X).hom W _, he X e]
  have hε : ε.toIso.hom.hom.hom.app (op W) e' = Fsec X W e :=
    hg.symm.trans h₃.symm
  rw [← hε]
  exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W) e')
    (Functor.Monoidal.ε_η F)

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Sl(" O ", " U ", " d ")" => (SheafOfModules.overFunctor (ringCatSheaf O) U).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (U : C)
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  (d : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (R : StructureSheafLinearPicardStack (J.over U) (O.over U)
    Quot(J.over U, O.over U, Sl(O, U, d)))
  (l : QuotientScalarWitness O d.hom L)
  (r : QuotientScalarWitness (O.over U) (Sl(O, U, d)).hom R)
  (g : ((PicardStackDiagram.ofArrow J Arr(O, d)).reindex (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (J.over U) Arr(O.over U, Sl(O, U, d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (J.over U) _))
  (D : SliceTransportData (d := d)
    (Y := Arr(O.over U, Sl(O, U, d)))
    (fun V s => moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U) (Sl(O, U, d)).hom V s)
    (fun V s x W p => moduleScalarGen (J := J.over U) (O := (ringCatSheaf O).over U)
      (Sl(O, U, d)).hom V s x W p) g)

local notation "G(" V ")" => (g.toStrongTrans.app ⟨op V⟩).toFunctor
local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)

local notation "Src(" V ")" =>
  sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom (Over.left V)
local notation "Tgt(" V ")" =>
  sliceQuotientObjects (J.over U) (Arr(O.over U, Sl(O, U, d))).left
    (Arr(O.over U, Sl(O, U, d))).right (Arr(O.over U, Sl(O, U, d))).hom V
local notation "sc(" V ", " s ")" => (sliceTransport_scalarIso O U d L R l r g D V s).choose
local notation "genL(" V ", " s ", " x ", " W ", " p ")" =>
  Sec((l.chi (Over.left V) s).inv.app x, (Over.iteratedSliceForward V).obj W)
    (moduleScalarGen d.hom (Over.left V) s x ((Over.iteratedSliceForward V).obj W) p)

/-- The oplax unit of the slice transport carries the transported source unit section to the
transported target unit section. -/
theorem sliceTransport_eta_transportedQuotientUnitSection
    (V : Over U) (W : Over V)
    (monL : MonoidalCategory (Src(V)))
    (monR : MonoidalCategory (Tgt(V)))
    (hmonL : monL = quotientPicardMonoidal J (Arr(O, d)) ⟨op V.left⟩)
    (hmonR : monR = quotientPicardMonoidal (J.over U)
      (Arr(O.over U, Sl(O, U, d))) ⟨op V⟩)
    (monG : @Functor.Monoidal _ _ monL _ _ monR G(V))
    (hmonG : HEq monG (g.braided ⟨op V⟩).toMonoidal) :
    (@Functor.OplaxMonoidal.η _ _ monL _ _ monR G(V) monG.toOplaxMonoidal).toIso.hom.hom.hom.app
        (op W)
      (D.sections.sec V
        (@MonoidalCategoryStruct.tensorUnit _ _ monL.toMonoidalCategoryStruct) W
        (transportedQuotientUnitSection (Arr(O, d)).hom V.left monL hmonL
          (V.iteratedSliceForward.obj W))) =
    transportedQuotientUnitSection (Arr(O.over U, Sl(O, U, d))).hom V monR hmonR W := by
  subst hmonL
  subst hmonR
  obtain rfl := eq_of_heq hmonG
  letI : MonoidalCategory (Src(V)) :=
    quotientPicardMonoidal J (Arr(O, d)) ⟨op V.left⟩
  letI : MonoidalCategory (Tgt(V)) :=
    quotientPicardMonoidal (J.over U) (Arr(O.over U, Sl(O, U, d))) ⟨op V⟩
  let F : Src(V) ⥤ Tgt(V) := G(V)
  letI : F.Monoidal := (g.braided ⟨op V⟩).toMonoidal
  let unitSpec_d :=
    ((abelianQuotientStack_picardStructure J (Arr(O, d)).left (Arr(O, d)).right
      (Arr(O, d)).hom).choose_spec.choose_spec.choose_spec.1 (Over.left V)).2.2.2.1
  let unitSpec_e :=
    ((abelianQuotientStack_picardStructure (J.over U)
      (Arr(O.over U, Sl(O, U, d))).left
      (Arr(O.over U, Sl(O, U, d))).right
      (Arr(O.over U, Sl(O, U, d))).hom).choose_spec.choose_spec.choose_spec.1 V).2.2.2.1
  refine sliceQuotient_monoidal_eta_section_transport
    (J₁ := J) (J₂ := J.over U)
    (A := (Arr(O, d)).left) (B := (Arr(O, d)).right) (d := (Arr(O, d)).hom)
    (A' := (Arr(O.over U, Sl(O, U, d))).left)
    (B' := (Arr(O.over U, Sl(O, U, d))).right)
    (d' := (Arr(O.over U, Sl(O, U, d))).hom)
    (U₁ := V.left) (U₂ := V)
    (i := V.iteratedSliceForward) (F := F)
    (Fsec := fun x W p => D.sections.sec V x W p)
    (hmap := fun f W p => D.sections.sec_map V f W p)
    (hten := fun x y W p q => D.tensor V x y W p q)
    W _ ?_ _ ?_
  · intro y q
    rw [transportedQuotientUnitSection_def, quotientPicardSection_eq_choose]
    exact (unitSpec_d.choose_spec y ((V.iteratedSliceForward).obj W) q).1
  · intro y q
    rw [transportedQuotientUnitSection_def, quotientPicardSection_eq_choose]
    exact (unitSpec_e.choose_spec y W q).1

variable (hl : QuotientScalarLaws O d.hom L l)
  (hr : QuotientScalarLaws (O.over U) (Sl(O, U, d)).hom R r)

include hl hr in
/-- The scalar comparison on the slice preserves zero and the specified comparison of the monoidal units. -/
theorem sliceTransport_scalarZero :
    ∀ (V : Over U) (x : Src(V))
        (monG : @Functor.Monoidal _ _ (L.monoidal V.left) _ _ (R.monoidal V)
          G(V)),
      HEq monG (g.braided ⟨op V⟩).toMonoidal →
      (sc(V, 0)).hom.app x ≫
          (R.scalarZero V).hom.app (G(V).obj x) =
        G(V).map ((L.scalarZero V.left).hom.app x) ≫
          @Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (R.monoidal V)
            G(V) monG.toOplaxMonoidal := by
  intro V x monG hmonG
  refine sliceTransport_ext O U d g D V x
    (fun W p => D.sections.sec V ((L.scalar V.left 0).obj x) W
      (genL(V, 0, x, W, p))) ?_
  intro W p
  let x0 := (L.scalar V.left 0).obj x
  let q := genL(V, 0, x, W, p)
  let tgtUnit := transportedQuotientUnitSection (Arr(O.over U, Sl(O, U, d))).hom V
    (R.monoidal V) (r.mon V) W
  have hR : Sec((R.scalarZero V).hom.app (G(V).obj x), W)
      (Sec((r.chi V 0).inv.app (G(V).obj x), W)
        (moduleScalarGen (Sl(O, U, d)).hom V 0 (G(V).obj x) W
          (D.sections.sec V x W p))) = tgtUnit :=
    scalarPushforwardInterchange_zero_section (J := J.over U) (O := O.over U)
      (f := (Sl(O, U, d)).hom) R r hr V (G(V).obj x) W (D.sections.sec V x W p)
  have hL : Sec((L.scalarZero V.left).hom.app x, (V.iteratedSliceForward).obj W) q =
      transportedQuotientUnitSection (Arr(O, d)).hom V.left
        (L.monoidal V.left) (l.mon V.left) ((V.iteratedSliceForward).obj W) :=
    scalarPushforwardInterchange_zero_section (J := J) (O := O)
      (f := d.hom) L l hl V.left x ((V.iteratedSliceForward).obj W) p
  have hleft :
      Sec((sc(V, 0)).hom.app x ≫ (R.scalarZero V).hom.app (G(V).obj x), W)
        (D.sections.sec V x0 W q) = tgtUnit :=
    (congrArg (Sec((R.scalarZero V).hom.app (G(V).obj x), W))
      ((sliceTransport_scalarIso O U d L R l r g D V 0).choose_spec x W p)).trans hR
  have hsec := D.sections.sec_map V ((L.scalarZero V.left).hom.app x) W q
  have hη := sliceTransport_eta_transportedQuotientUnitSection O U d g D V W
    (L.monoidal V.left) (R.monoidal V) (l.mon V.left) (r.mon V) monG hmonG
  have hright :
      Sec(G(V).map ((L.scalarZero V.left).hom.app x) ≫
          @Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (R.monoidal V)
            G(V) monG.toOplaxMonoidal, W)
        (D.sections.sec V x0 W q) = tgtUnit :=
    (congrArg (Sec(@Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (R.monoidal V)
      G(V) monG.toOplaxMonoidal, W))
      (hsec.trans (congrArg (D.sections.sec V _ W) hL))).trans hη
  exact hleft.trans hright.symm

end HodgeAtoms.Stack
