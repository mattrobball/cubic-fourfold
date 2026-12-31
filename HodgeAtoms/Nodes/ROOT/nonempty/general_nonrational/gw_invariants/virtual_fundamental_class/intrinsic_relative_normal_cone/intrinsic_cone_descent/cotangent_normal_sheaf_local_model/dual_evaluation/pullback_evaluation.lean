module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_summands
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]


/-- Rewriting a composite along two commuting pieces. -/
private theorem glue_summand {A : Type*} [Category* A] {X Y Z W U V T M : A} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : Z ⟶ W} {d : W ⟶ U} {e : U ⟶ T} {m : X ⟶ M} {n : M ⟶ Z} {k : W ⟶ V} {l : V ⟶ T}
    (h₁ : a ≫ b = m ≫ n) (h₂ : d ≫ e = k ≫ l) :
    a ≫ b ≫ c ≫ d ≫ e = m ≫ n ≫ c ≫ k ≫ l := by
  rw [reassoc_of% h₁, h₂]

/-- A pairing of a complex with its signed dual given by signed evaluation, composed with maps into
the two factors, on one summand. -/
private theorem signed_evaluation_summand {C : Type w} [SmallCategory.{w} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {P P₀ D₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (p : P₀ ⟶ P)
    (d : D₀ ⟶ (sheafCochainDual R).obj (op P))
    (ev : HomologicalComplex.tensorObj P ((sheafCochainDual R).obj (op P)) ⟶
      tensorUnit (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) (i : ℤ)
    {m : P.X i ⊗ ((sheafCochainDual R).obj (op P)).X (-i) ⟶ 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))}
    (hev : ιTensorObj P ((sheafCochainDual R).obj (op P)) i (-i) 0 (add_neg_cancel i) ≫ ev.f 0 ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).hom = m) :
    ιTensorObj P₀ D₀ i (-i) 0 (add_neg_cancel i) ≫ (HomologicalComplex.tensorHom p d ≫ ev).f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).hom =
      (p.f i ⊗ₘ d.f (-i)) ≫ m := by
  subst hev
  rw [HomologicalComplex.comp_f, Category.assoc, ← Category.assoc, HomologicalComplex.ι_tensorHom,
    Category.assoc]

/-- The pullback of a pairing of flat-term K-flat complexes with values in the unit complex, on one
summand. -/
private theorem pullback_pairing_summand [hadd : (modulePullback R S g).Additive] :
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let AS := SheafOfModules.{w} (ringCatSheaf S)
    let PcR := (SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (SchemeFlatCochain.sourceData S).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : (flatKFlatCochainPullback R S g).Monoidal := flatKFlatCochainPullbackMonoidal R S g
    letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
    let F := flatKFlatCochainPullback R S g
    let G := modulePullback R S g
    ∀ (x y : PcR.FullSubcategory)
      (φ : HomologicalComplex.tensorObj x.obj y.obj ⟶ tensorUnit AR (ComplexShape.up ℤ)) (i : ℤ),
      ιTensorObj (F.obj x).obj (F.obj y).obj i (-i) 0 (add_neg_cancel i) ≫
          (Functor.LaxMonoidal.μ F x y).hom.f 0 ≫ G.map (φ.f 0) ≫
          (Functor.OplaxMonoidal.η F).hom.f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AS)).hom =
        Functor.LaxMonoidal.μ G (x.obj.X i) (y.obj.X (-i)) ≫
          G.map (ιTensorObj x.obj y.obj i (-i) 0 (add_neg_cancel i) ≫ φ.f 0 ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AR)).hom) ≫
          Functor.OplaxMonoidal.η G := by
  intro AR AS PcR PcS F G x y φ i
  have h1 := flatKFlatCochainPullback_ι_μ R S g x y i (-i) 0 (add_neg_cancel i)
  have h2 := flatKFlatCochainPullback_η_f R S g
  rw [G.map_comp, G.map_comp]
  simp only [Category.assoc]
  exact glue_summand h1 h2

/-- The pullback of the signed evaluation of a complex on its dual, restricted to flat-term K-flat
complexes over the two factors, is the signed evaluation of the pulled-back complex. -/
theorem flatKFlatCochainPullback_evaluation [hadd : (modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    {P₀ D₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (p : P₀ ⟶ P)
    (d : D₀ ⟶ (sheafCochainDual R).obj (op P))
    (hp : P₀.IsKFlat ∧ ∀ i, _root_.Flat R (P₀.X i)) (hd : D₀.IsKFlat ∧ ∀ i, _root_.Flat R (D₀.X i)) :
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let AS := SheafOfModules.{w} (ringCatSheaf S)
    let PcR := (SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (SchemeFlatCochain.sourceData S).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : (flatKFlatCochainPullback R S g).Monoidal := flatKFlatCochainPullbackMonoidal R S g
    let F := flatKFlatCochainPullback R S g
    let Fc := (modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)
    let D := (sheafCochainDual R).obj (op P)
    let D' := (sheafCochainDual S).obj (op (Fc.obj P))
    let x : PcR.FullSubcategory := ⟨P₀, hp⟩
    let y : PcR.FullSubcategory := ⟨D₀, hd⟩
    ∀ (ev : HomologicalComplex.tensorObj P D ⟶ tensorUnit AR (ComplexShape.up ℤ))
      (_ : ∀ i : ℤ,
        let e : P.X i ⟶ P.X (-(-i)) := eqToHom (congrArg P.X (neg_neg i).symm)
        let dualTerm : D.X (-i) ≅ (ihom (P.X (-(-i)))).obj (𝟙_ AR) :=
          CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)
        ιTensorObj P D i (-i) 0 (add_neg_cancel i) ≫ ev.f 0 ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AR)).hom =
          (((-1 : ℤ) ^ i.natAbs) • ((e ⊗ₘ dualTerm.hom) ≫ (ihom.ev (P.X (-(-i)))).app (𝟙_ AR))))
      (ev' : HomologicalComplex.tensorObj (Fc.obj P) D' ⟶ tensorUnit AS (ComplexShape.up ℤ))
      (_ : ∀ i : ℤ,
        let e : (Fc.obj P).X i ⟶ (Fc.obj P).X (-(-i)) :=
          eqToHom (congrArg (Fc.obj P).X (neg_neg i).symm)
        let dualTerm : D'.X (-i) ≅ (ihom ((Fc.obj P).X (-(-i)))).obj (𝟙_ AS) :=
          CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)
        ιTensorObj (Fc.obj P) D' i (-i) 0 (add_neg_cancel i) ≫ ev'.f 0 ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AS)).hom =
          (((-1 : ℤ) ^ i.natAbs) • ((e ⊗ₘ dualTerm.hom) ≫
            (ihom.ev ((Fc.obj P).X (-(-i)))).app (𝟙_ AS)))),
      Functor.LaxMonoidal.μ F x y ≫
          F.map (PcR.homMk (HomologicalComplex.tensorHom p d ≫ ev) : x ⊗ y ⟶ 𝟙_ PcR.FullSubcategory) ≫
          Functor.OplaxMonoidal.η F =
        (PcS.homMk (HomologicalComplex.tensorHom (Fc.map p) (Fc.map d ≫ pullbackCochainDualComparison R S g P) ≫ ev') :
          F.obj x ⊗ F.obj y ⟶ 𝟙_ PcS.FullSubcategory) := by
  intro AR AS PcR PcS F Fc D D' x y ev hev ev' hev'
  letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
  let G := modulePullback R S g
  let γ := pullbackCochainDualComparison R S g P
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.to_single_hom_ext
  rw [← cancel_mono (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AS)).hom]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i + j = 0 at hij
  obtain rfl : j = -i := by omega
  have hR := signed_evaluation_summand R p d ev i (hev i)
  have hS := signed_evaluation_summand S (Fc.map p) (Fc.map d ≫ γ) ev' i (hev' i)
  have he : (eqToHom (congrArg (Fc.obj P).X (neg_neg i).symm) :
      G.obj (P.X i) ⟶ G.obj (P.X (-(-i)))) =
      G.map (eqToHom (congrArg P.X (neg_neg i).symm)) := (eqToHom_map G _).symm
  have hL := pullback_pairing_summand R S g x y (HomologicalComplex.tensorHom p d ≫ ev) i
  have hfin := map_signed_evaluation G (p.f i) (eqToHom (congrArg P.X (neg_neg i).symm))
    (d.f (-i)) (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)).hom
    (γ.f (-i)) (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)).hom
    (pullbackCochainDualComparison_f R S g P (-i)) ((-1 : ℤ) ^ i.natAbs)
  rw [← hR, ← he] at hfin
  refine Eq.trans ?_ ((hL.trans hfin).trans hS.symm)
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, Category.assoc]
  rfl

end HodgeAtoms.Stack
