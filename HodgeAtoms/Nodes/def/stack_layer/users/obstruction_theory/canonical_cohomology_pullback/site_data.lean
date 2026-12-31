module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.ran
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.cofiltered
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact_unit_section
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact_transpose_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.cover_dense_preconnected_whisker
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_fst_cover_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_locally_small
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactnessFlat
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The site-theoretic construction and constant-sheaf comparison needed for the étale
cohomology pullback theorem. -/
@[blueprint "canonical_cohomology_pullback.site_data"]
theorem etaleCohomologyPullbackSiteData (X1 X2 : AlgSpace.{u}) (c : X1 ⟶ X2) :
    let B := inverseImageSquareCategory X1 X2 c
    let Sq := B.1
    let p1 := B.2.1
    let p2 := B.2.2
    let S1 := (ofAlgSpace X1).toSchPseudofunctor
    let S2 := (ofAlgSpace X2).toSchPseudofunctor
    let C1 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S1)
      (fun A : SchemeChartEtaleObjectData S1 => A.object)
    let C2 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S2)
      (fun A : SchemeChartEtaleObjectData S2 => A.object)
    let J1 := schemeObjectSite S1
    let J2 := schemeObjectSite S2
    ∃ (hRan : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p2.op.HasRightKanExtension F)
      (hLan : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p1.op.HasLeftKanExtension F)
      (hSheafify1 : HasSheafify J1 AddCommGrpCat.{u + 1})
      (hSheafify2 : HasSheafify J2 AddCommGrpCat.{u + 1}),
      letI : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p2.op.HasRightKanExtension F := hRan
      letI : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p1.op.HasLeftKanExtension F := hLan
      letI : HasSheafify J1 AddCommGrpCat.{u + 1} := hSheafify1
      letI : HasSheafify J2 AddCommGrpCat.{u + 1} := hSheafify2
      let P1 := (Functor.whiskeringLeft Sqᵒᵖ C1ᵒᵖ AddCommGrpCat.{u + 1}).obj p1.op
      let P2 := (Functor.whiskeringLeft Sqᵒᵖ C2ᵒᵖ AddCommGrpCat.{u + 1}).obj p2.op
      let G1 := Functor.const C1ᵒᵖ
      let G2 := Functor.const C2ᵒᵖ
      let Z1 := (constantSheaf J1 AddCommGrpCat.{u + 1}).obj ↧(ULift.{u + 1} ℤ)
      let Z2 := (constantSheaf J2 AddCommGrpCat.{u + 1}).obj ↧(ULift.{u + 1} ℤ)
      let L' : (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
        P2 ⋙ p1.op.lan ⋙ presheafToSheaf J1 AddCommGrpCat.{u + 1}
      let R' : Sheaf J1 AddCommGrpCat.{u + 1} ⥤ (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
        sheafToPresheaf J1 AddCommGrpCat.{u + 1} ⋙ P1 ⋙ p2.op.ran
      let cInv : Sheaf J2 AddCommGrpCat.{u + 1} ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
        sheafToPresheaf J2 AddCommGrpCat.{u + 1} ⋙ L'
      let adjPre : L' ⊣ R' :=
        (p2.op.ranAdjunction AddCommGrpCat.{u + 1}).comp
          ((p1.op.lanAdjunction AddCommGrpCat.{u + 1}).comp
            (sheafificationAdjunction J1 AddCommGrpCat.{u + 1}))
      ∃ (cStar : Sheaf J1 AddCommGrpCat.{u + 1} ⥤ Sheaf J2 AddCommGrpCat.{u + 1})
        (iStar : cStar ⋙ sheafToPresheaf J2 AddCommGrpCat.{u + 1} ≅ R'),
      let adj : cInv ⊣ cStar :=
        Adjunction.restrictFullyFaithful adjPre
          (fullyFaithfulSheafToPresheaf J2 AddCommGrpCat.{u + 1})
          (Functor.FullyFaithful.id (Sheaf J1 AddCommGrpCat.{u + 1}))
          (Functor.rightUnitor cInv).symm
          (Functor.leftUnitor R' ≪≫ iStar.symm)
      ∃ (hzero : cInv.PreservesZeroMorphisms),
      letI : cInv.PreservesZeroMorphisms := hzero
      ∃ (hPreservesFiniteLimits : PreservesFiniteLimits cInv)
        (hPreservesFiniteColimits : PreservesFiniteColimits cInv)
        (hAdditive : cInv.Additive),
      letI : PreservesFiniteLimits cInv := hPreservesFiniteLimits
      letI : PreservesFiniteColimits cInv := hPreservesFiniteColimits
      letI : cInv.Additive := hAdditive
      ∃ (η : Z2 ⟶ cStar.obj Z1),
        (toSheafify J2 (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
            (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map η ≫ (iStar.app Z1).hom =
              ((p2.op.ranAdjunction AddCommGrpCat.{u + 1}).homEquiv
                (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
                (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj Z1)))
                (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
                    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom ≫
                  ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
                    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
                  P1.map (toSheafify J1 (G1.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))))) ∧
        IsIso ((adj.homEquiv Z2 Z1).symm η) ∧
        ∃ (κ : cInv.obj Z2 ≅ Z1),
          κ.hom = (adj.homEquiv Z2 Z1).symm η := by
  classical
  let B := inverseImageSquareCategory X1 X2 c
  let Sq := B.1
  let p1 := B.2.1
  let p2 := B.2.2
  let S1 := (ofAlgSpace X1).toSchPseudofunctor
  let S2 := (ofAlgSpace X2).toSchPseudofunctor
  let C1 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S1)
    (fun A : SchemeChartEtaleObjectData S1 => A.object)
  let C2 : Type (u + 1) := CategoryTheory.InducedCategory (AlgebraicSpaceEtaleObject S2)
    (fun A : SchemeChartEtaleObjectData S2 => A.object)
  let J1 := schemeObjectSite S1
  let J2 := schemeObjectSite S2
  -- Kan extensions of all diagrams exist by size in `AddCommGrpCat.{u + 1}`.
  have hLanPW : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p1.op.HasPointwiseLeftKanExtension F :=
    fun F => inferInstance
  have hLan : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p1.op.HasLeftKanExtension F :=
    fun F => inferInstance
  have hRanPW : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p2.op.HasPointwiseRightKanExtension F :=
    fun F => inferInstance
  have hRan : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}, p2.op.HasRightKanExtension F :=
    fun F => inferInstance
  have hSheafify1 : HasSheafify J1 AddCommGrpCat.{u + 1} := inferInstance
  have hSheafify2 : HasSheafify J2 AddCommGrpCat.{u + 1} := inferInstance
  haveI := hLanPW
  haveI := hLan
  haveI := hRanPW
  haveI := hRan
  haveI := hSheafify1
  haveI := hSheafify2
  let P1 := (Functor.whiskeringLeft Sqᵒᵖ C1ᵒᵖ AddCommGrpCat.{u + 1}).obj p1.op
  let P2 := (Functor.whiskeringLeft Sqᵒᵖ C2ᵒᵖ AddCommGrpCat.{u + 1}).obj p2.op
  let G1 : AddCommGrpCat.{u + 1} ⥤ (C1ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) := Functor.const C1ᵒᵖ
  let G2 : AddCommGrpCat.{u + 1} ⥤ (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) := Functor.const C2ᵒᵖ
  let Z1 := (constantSheaf J1 AddCommGrpCat.{u + 1}).obj ↧(ULift.{u + 1} ℤ)
  let Z2 := (constantSheaf J2 AddCommGrpCat.{u + 1}).obj ↧(ULift.{u + 1} ℤ)
  let L' : (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
    P2 ⋙ p1.op.lan ⋙ presheafToSheaf J1 AddCommGrpCat.{u + 1}
  let R' : Sheaf J1 AddCommGrpCat.{u + 1} ⥤ (C2ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
    sheafToPresheaf J1 AddCommGrpCat.{u + 1} ⋙ P1 ⋙ p2.op.ran
  let cInv : Sheaf J2 AddCommGrpCat.{u + 1} ⥤ Sheaf J1 AddCommGrpCat.{u + 1} :=
    sheafToPresheaf J2 AddCommGrpCat.{u + 1} ⋙ L'
  -- `p₁.op.lan` preserves finite limits: the costructured indices are filtered or empty.
  have hFiltOrEmpty : ∀ V : C1, IsCofilteredOrEmpty (StructuredArrow V p1) :=
    fun V => inverseImageStructuredArrow_isCofilteredOrEmpty c
  haveI := hFiltOrEmpty
  have hLanFin : PreservesFiniteLimits
      (p1.op.lan : (Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ (C1ᵒᵖ ⥤ AddCommGrpCat.{u + 1})) :=
    Stacks.Sites.LowerShriek.preservesFiniteLimits_lan_ab_of_cofilteredOrEmpty p1
  -- The right Kan extension presheaf is a sheaf on `J2`.
  have hiso : ∀ G : Sheaf J1 AddCommGrpCat.{u + 1},
      (p2.op.pointwiseRightKanExtension
        (p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G)) ≅
      p2.op.ran.obj (p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G) :=
    fun G => CategoryTheory.Functor.rightKanExtensionUniqueOfIso
      (p2.op.pointwiseRightKanExtension
        (p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G))
      (p2.op.pointwiseRightKanExtensionCounit _)
      (Iso.refl _)
      (p2.op.ran.obj (p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G))
      (p2.op.ranCounit.app _)
  haveI : ∀ G : Sheaf J1 AddCommGrpCat.{u + 1},
      p2.op.HasPointwiseRightKanExtension
        (p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G) :=
    fun G => inferInstance
  have hRanSheafPW : ∀ G : Sheaf J1 AddCommGrpCat.{u + 1},
      Presheaf.IsSheaf J2
        (p2.op.pointwiseRightKanExtension
          (p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G)) :=
    fun G => inverseImageExactRan_sheaf_uplift X1 X2 c G
  have hRanSheaf : ∀ G : Sheaf J1 AddCommGrpCat.{u + 1}, Presheaf.IsSheaf J2 (R'.obj G) :=
    fun G => (Presheaf.isSheaf_of_iso_iff (hiso G)).1 (hRanSheafPW G)
  -- The direct image `cStar`, assembled through the sheaf subcategory from `R'`.
  let cStar : Sheaf J1 AddCommGrpCat.{u + 1} ⥤ Sheaf J2 AddCommGrpCat.{u + 1} :=
    { obj := fun G => ⟨R'.obj G, hRanSheaf G⟩
      map := fun f => ObjectProperty.homMk (R'.map f)
      map_id := fun G => by
        apply Sheaf.hom_ext
        simp
      map_comp := fun f g => by
        apply Sheaf.hom_ext
        simp }
  have iStar : cStar ⋙ sheafToPresheaf J2 AddCommGrpCat.{u + 1} ≅ R' := Iso.refl _
  set αStar : ∀ G : Sheaf J1 AddCommGrpCat.{u + 1},
      p2.op ⋙ (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).obj (cStar.obj G) ⟶
        p1.op ⋙ (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G := fun G =>
    Functor.whiskerLeft p2.op (iStar.app G).hom ≫
      p2.op.ranCounit.app (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G)) with hαStarDef
  haveI : ∀ G : Sheaf J1 AddCommGrpCat.{u + 1},
      ((sheafToPresheaf J2 AddCommGrpCat.{u + 1}).obj (cStar.obj G)).IsRightKanExtension
        (αStar G) := by
    intro G
    haveI : (R'.obj G).IsRightKanExtension
        (p2.op.ranCounit.app (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G))) :=
      inferInstanceAs ((p2.op.ran.obj
        (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G))).IsRightKanExtension
        (p2.op.ranCounit.app (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G))))
    refine Functor.isRightKanExtension_of_iso (iStar.app G).symm
      (p2.op.ranCounit.app (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G)))
      (αStar G) ?_
    simp only [hαStarDef, ← CategoryTheory.Category.assoc, ← Functor.whiskerLeft_comp,
      Iso.symm_hom, Iso.inv_hom_id, Functor.whiskerLeft_id, CategoryTheory.Category.id_comp]
    simp
  have hcounit : ∀ F : Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (p2.op.ranAdjunction AddCommGrpCat.{u + 1}).counit.app F = p2.op.ranCounit.app F :=
    fun F => by simp
  have hP1map : ∀ {X Y : C1ᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (θ : X ⟶ Y),
      P1.map θ = Functor.whiskerLeft p1.op θ := fun θ => rfl
  have hαnat : ∀ {G G' : Sheaf J1 AddCommGrpCat.{u + 1}} (f : G ⟶ G'),
      Functor.whiskerLeft p2.op
          ((sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map (cStar.map f)) ≫ αStar G' =
        αStar G ≫ Functor.whiskerLeft p1.op
          ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).map f) := by
    intro G G' f
    have hnat' : (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map (cStar.map f) ≫
        (iStar.app G').hom = (iStar.app G).hom ≫ R'.map f :=
      iStar.hom.naturality f
    have hR'map : R'.map f =
        p2.op.ran.map (P1.map ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).map f)) := rfl
    have hrc : Functor.whiskerLeft p2.op
          (p2.op.ran.map (P1.map ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).map f))) ≫
          p2.op.ranCounit.app (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G')) =
        p2.op.ranCounit.app (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G)) ≫
          P1.map ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).map f) := by
      have h := p2.op.ranCounit.naturality
        (P1.map ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).map f))
      exact h
    calc Functor.whiskerLeft p2.op
            ((sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map (cStar.map f)) ≫ αStar G'
        = Functor.whiskerLeft p2.op
            (((sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map (cStar.map f)) ≫
              (iStar.app G').hom) ≫
            p2.op.ranCounit.app
              (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G')) := by
          simp only [hαStarDef, ← CategoryTheory.Category.assoc, ← Functor.whiskerLeft_comp]
      _ = Functor.whiskerLeft p2.op ((iStar.app G).hom ≫ R'.map f) ≫
            p2.op.ranCounit.app
              (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G')) := by
          rw [hnat']
      _ = Functor.whiskerLeft p2.op (iStar.app G).hom ≫
            p2.op.ranCounit.app
              (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G)) ≫
            Functor.whiskerLeft p1.op
              ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).map f) := by
          rw [Functor.whiskerLeft_comp, hR'map, CategoryTheory.Category.assoc, hrc, hP1map,
            ← CategoryTheory.Category.assoc]
      _ = αStar G ≫ Functor.whiskerLeft p1.op
            ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).map f) := by
          simp only [hαStarDef, CategoryTheory.Category.assoc]
  -- Preservation properties of the inverse image `cInv`.
  have hzero : cInv.PreservesZeroMorphisms := inferInstance
  have hFinLim : PreservesFiniteLimits cInv := by
    haveI := hLanFin
    infer_instance
  let adjPre : L' ⊣ R' :=
    (p2.op.ranAdjunction AddCommGrpCat.{u + 1}).comp
      ((p1.op.lanAdjunction AddCommGrpCat.{u + 1}).comp
        (sheafificationAdjunction J1 AddCommGrpCat.{u + 1}))
  let adjOur : cInv ⊣ cStar :=
    Adjunction.restrictFullyFaithful adjPre
      (fullyFaithfulSheafToPresheaf J2 AddCommGrpCat.{u + 1})
      (Functor.FullyFaithful.id (Sheaf J1 AddCommGrpCat.{u + 1}))
      (Functor.rightUnitor cInv).symm
      (Functor.leftUnitor R' ≪≫ iStar.symm)
  have hFinColim : PreservesFiniteColimits cInv := by
    haveI := adjOur.leftAdjoint_preservesColimits
    infer_instance
  have hAdd : cInv.Additive := by
    haveI : (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).Additive := inferInstance
    haveI : P2.Additive := inferInstance
    haveI : (p1.op.lan : (Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤
      (C1ᵒᵖ ⥤ AddCommGrpCat.{u + 1})).Additive := by
      haveI := hLanFin
      haveI : (p1.op.lan : (Sqᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤
        (C1ᵒᵖ ⥤ AddCommGrpCat.{u + 1})).PreservesZeroMorphisms := inferInstance
      exact Functor.additive_of_preserves_binary_products _
    haveI : (presheafToSheaf J1 AddCommGrpCat.{u + 1}).Additive := inferInstance
    infer_instance
  -- The unit-section map `η` and its characterization.
  obtain ⟨η, hηw, -⟩ := inverse_image_exact_unit_section
    (p1 := p1) (p2 := p2) (J1 := J1) (J2 := J2) (cStar := cStar) (αStar := αStar)
  have hηeq : (toSheafify J2 (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map η ≫ (iStar.app Z1).hom =
      ((p2.op.ranAdjunction AddCommGrpCat.{u + 1}).homEquiv
        (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
        (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj Z1)))
        (((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom ≫
          ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
          P1.map (toSheafify J1 (G1.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))))) := by
    have hθ : Functor.whiskerLeft p2.op
          (toSheafify J2 (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
            (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map η ≫ (iStar.app Z1).hom) ≫
          (p2.op.ranAdjunction AddCommGrpCat.{u + 1}).counit.app
            (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj Z1)) =
        ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom ≫
          ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
          P1.map (toSheafify J1 (G1.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) := by
      rw [hcounit]
      calc Functor.whiskerLeft p2.op
              (toSheafify J2 (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
                (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map η ≫ (iStar.app Z1).hom) ≫
              p2.op.ranCounit.app
                (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj Z1))
          = Functor.whiskerLeft p2.op
              (toSheafify J2 (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
                (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map η) ≫ αStar Z1 := by
            simp only [hαStarDef, Functor.whiskerLeft_comp, CategoryTheory.Category.assoc]
        _ = ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p2.op).app
                (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom ≫
              ((Functor.constCompWhiskeringLeftIso Sqᵒᵖ p1.op).app
                (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
              P1.map (toSheafify J1 (G1.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) := hηw
    have hc := (p2.op.ranAdjunction AddCommGrpCat.{u + 1}).homEquiv_counit
      (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
      (P1.obj ((sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj Z1))
      (toSheafify J2 (G2.obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (sheafToPresheaf J2 AddCommGrpCat.{u + 1}).map η ≫ (iStar.app Z1).hom)
    rw [← Equiv.symm_apply_eq, hc, Functor.whiskeringLeft_obj_map]
    exact hθ
  -- Whiskering along `p₁.op` is bijective on maps from the constant presheaf.
  have hres : ∀ G : Sheaf J1 AddCommGrpCat.{u + 1},
      Function.Bijective
        (fun φ : (Functor.const C1ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
            (sheafToPresheaf J1 AddCommGrpCat.{u + 1}).obj G =>
          Functor.whiskerLeft p1.op φ) := by
    intro G
    haveI : p1.IsCoverDense J1 := inverseImageSquareFst_isCoverDense X1 X2 c
    exact coverDensePreconnectedWhiskerBijective J1 p1
      (fun U => inverseImageStructuredArrow_isPreconnected c) _ G
  have hIso : IsIso ((adjOur.homEquiv Z2 Z1).symm η) :=
    inverse_image_exact_transpose_iso (p1 := p1) (p2 := p2) (J1 := J1) (J2 := J2)
      (cStar := cStar) (cInv := cInv) adjOur (αStar := αStar) hαnat η hηw hres
  haveI := hIso
  refine ⟨hRan, hLan, hSheafify1, hSheafify2, cStar, iStar, hzero,
    hFinLim, hFinColim, hAdd, η, hηeq, hIso, asIso _, asIso_hom _⟩

end HodgeAtoms.Stack
