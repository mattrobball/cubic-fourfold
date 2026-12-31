module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_component
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
public section
set_option autoImplicit false
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (f : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S f).Additive]


  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

open CategoryTheory.Sheaf

private theorem dual_square {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalClosed A] [MonoidalClosed B]
    (F : A ⥤ B) [F.Monoidal] {X M : A} {N : B} (j : X ⟶ M) (e : F.obj M ≅ N)
    (k : F.obj X ⟶ N) (h : k = F.map j ≫ e.hom) :
    (monoidalInternalDualComparison F M ≫ (pre e.inv).app (𝟙_ B)) ≫
      (pre k).app (𝟙_ B) =
      F.map ((pre j).app (𝟙_ A)) ≫ monoidalInternalDualComparison F X := by
  rw [h, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    Category.assoc, e.hom_inv_id, Category.comp_id]
  exact monoidalInternalDualComparison_naturality F j

set_option backward.isDefEq.respectTransparency true in
/-- The sign on degree one cancels on the two charts, leaving just the
monoidal comparison on the dual of the identified conormal modules. -/
theorem markedSignedReindex
    {C₁ C₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {T : Sheaf J₁ CommRingCat.{w}} {T' : Sheaf J₂ CommRingCat.{w}}
    {v : RingedToposMorphism T R} {v' : RingedToposMorphism T' S}
    [(modulePullback T R v).Additive] [(modulePullback T' S v').Additive]
    {M P : SheafOfModules.{w} (ringCatSheaf R)} {N P' : SheafOfModules.{w} (ringCatSheaf S)}
    {d : M ⟶ P} {d' : N ⟶ P'}
    (Ξ : TwoTermDualData T R v d) (Ξ' : TwoTermDualData T' S v' d')
    (e : (modulePullback R S f).obj M ≅ N) :
    letI : (modulePullback R S f).Monoidal := modulePullbackMonoidal R S f
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    let X := (cochainDoubleFunctor A (-1)).obj (Arrow.mk d)
    let Z := (cochainDoubleFunctor B (-1)).obj (Arrow.mk d')
    let u := Arrow.mk ((internalHom.flip.obj (𝟙_ A)).map d.op)
    let u' := Arrow.mk ((internalHom.flip.obj (𝟙_ B)).map d'.op)
    let F := modulePullback R S f
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∀ (q : Fc.obj X ≅ Z),
      q.hom.f (-1) ≫ (HomologicalComplex.doubleXIso₀ d' h).hom =
        F.map (HomologicalComplex.doubleXIso₀ d h).hom ≫ e.hom →
    let r : ((sheafCochainDual R).obj (op X)).X 1 ≅ (ihom (X.X (-1))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let t : ((sheafCochainDual S).obj (op (Fc.obj X))).X 1 ≅
        (ihom (F.obj (X.X (-1)))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let m := monoidalInternalDualComparison F M ≫ (pre e.inv).app (𝟙_ B)
    ∃ (j : SheafOfModules.dual M ⟶ (ihom (X.X (-1))).obj (𝟙_ A))
      (k : SheafOfModules.dual N ⟶ (ihom (F.obj (X.X (-1)))).obj (𝟙_ B)),
      doubleInclusion u ≫ Ξ.dualIso.inv.f 1 ≫ r.hom = -j ∧
      doubleInclusion u' ≫ Ξ'.dualIso.inv.f 1 ≫ ((sheafCochainDual S).map q.hom.op).f 1 ≫ t.hom = -k ∧
      m ≫ k = F.map j ≫ monoidalInternalDualComparison F (X.X (-1)) := by
  intro A B X Z u u' F Fc h q hq r t m
  letI : F.Monoidal := modulePullbackMonoidal R S f
  let j := (HomologicalComplex.doubleXIso₀ d h).hom
  let k := q.hom.f (-1) ≫ (HomologicalComplex.doubleXIso₀ d' h).hom
  exact ⟨(pre j).app (𝟙_ A), (pre k).app (𝟙_ B), markedSignedComponent Ξ,
    Ξ'.comp_dual_map_one q.hom, dual_square F j e k hq⟩

end HodgeAtoms.Stack
