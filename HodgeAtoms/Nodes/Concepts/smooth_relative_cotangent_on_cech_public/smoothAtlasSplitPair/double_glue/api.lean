module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.semi_simplex_double
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- T-points of a represented smooth Čech level joined by an isomorphism of their images
in the source relative Čech level are equal. -/
theorem representedSmoothCech_eq_of_iso_inv {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (aX : SmoothAtlas X.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ)
    {x y : ((representedSmoothCech X hX aX).obj n).obj.obj T}
    (e : ((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) aX n).1.2.inv.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)) ≅
      ((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) aX n).1.2.inv.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk y))) : x = y := by
  let rep := (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) aX n).1.2
  have iso' := (rep.hom.app ⟨T⟩).toFunctor.mapIso e
  let cx : (rep.hom.app ⟨T⟩).toFunctor.obj ((rep.inv.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))) ≅ ULift.up (Discrete.mk x) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rep.counit ⟨T⟩)).app _
  let cy : (rep.hom.app ⟨T⟩).toFunctor.obj ((rep.inv.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk y))) ≅ ULift.up (Discrete.mk y) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rep.counit ⟨T⟩)).app _
  have iso'' := cx.symm ≪≫ iso' ≪≫ cy
  exact hom_eq ((representedSmoothCech X hX aX).obj n).obj iso''.hom

set_option backward.isDefEq.respectTransparency false in
/-- The inverse first-factor component of `smoothAtlasReindexComparison` agrees with that
of `smoothAtlasSourceUnitIso`. -/
private theorem smoothAtlasReindexComparison_inv_fst {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : ofPresheafHom (yoneda.map k) ≫ aS.map ≅ aB.map ≫ h)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (T : Scheme.{u}ᵒᵖ)
    (x : ((representedSmoothCech B hB aB).obj i).obj.obj T) :
    (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))).fst =
    (((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))).fst := by
  have hhom : (((smoothAtlasReindexComparison h hB aS aB k comm r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst =
      (((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst :=
    smoothAtlasReindexComparison_app_fst h hB aS aB k comm r T x
  have h2 : (((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      (((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst = 𝟙 _ :=
    congrArg (·.fst) (congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
      (smoothAtlasSourceUnitIso hB aB r).inv_hom_id)
  have h3 : (((smoothAtlasReindexComparison h hB aS aB k comm r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst = 𝟙 _ :=
    congrArg (·.fst) (congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
      (smoothAtlasReindexComparison h hB aS aB k comm r).hom_inv_id)
  have h3q : (((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst = 𝟙 _ := hhom ▸ h3
  have e1 : (((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst =
      (((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      ((((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst) := by erw [h3q, Category.comp_id]
  have e2 : (((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      ((((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst) =
      ((((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      (((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst) ≫
      (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst := (Category.assoc _ _ _).symm
  have e3 : ((((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst ≫
      (((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst) ≫
      (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst =
      (((smoothAtlasReindexComparison h hB aS aB k comm r).inv.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x))).fst := by erw [h2, Category.id_comp]
  exact (e1.trans (e2.trans e3)).symm

/-- Rewrite one relation between composites: first identity used for the face relation. -/
private theorem face_comp_chain {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ : C}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {c' : X₃ ⟶ X₂} {p : X₃ ⟶ X₄} {q : X₄ ⟶ X₅}
    {r : X₂ ⟶ X₅} (h₁ : c' ≫ r = p ≫ q) (h : c ≫ c' = 𝟙 _) :
    (a ≫ b ≫ c) ≫ p ≫ q = a ≫ b ≫ r := by
  rw [← h₁, Category.assoc, Category.assoc, reassoc_of% h]

/-- Two maps agree if their restrictions along an isomorphism are related by given maps. -/
private theorem face_unique_chain {C : Type*} [Category C] {X X' Q Q' P P' : C} {ti : X' ⟶ X}
    {th : X ⟶ X'} {p : X ⟶ P} {p' : X ⟶ P'} {q : X' ⟶ Q} {q' : X' ⟶ Q'} {t : Q ⟶ P} {s : P ⟶ Q}
    {t' : Q' ⟶ P'} {m : Q ⟶ Q'} (hth : th ≫ ti = 𝟙 X) (h₁ : q ≫ t = ti ≫ p)
    (h₂ : q' ≫ t' = ti ≫ p') (h₀ : q ≫ m = q') (ht : t ≫ s = 𝟙 Q) :
    p ≫ s ≫ m ≫ t' = p' := by
  have hp : p = th ≫ q ≫ t := by rw [h₁, reassoc_of% hth]
  rw [hp]
  simp only [Category.assoc]
  rw [reassoc_of% ht, reassoc_of% h₀, h₂, reassoc_of% hth]

/-- Compatibility of a composite with two functors to a third category. -/
private theorem face_functor_chain {𝓐 𝓑 𝓢 : Type*} [Category 𝓐] [Category 𝓑] [Category 𝓢]
    (H : 𝓑 ⥤ 𝓢) (A : 𝓐 ⥤ 𝓢) {b₀ b₁ b₂ b₃ b₄ b₅ : 𝓑} {a₀ a₁ a₂ : 𝓐} {t : b₀ ⟶ b₁} {f : b₁ ⟶ b₂}
    {y : b₂ ⟶ b₃} {x : b₁ ⟶ b₄} {z : b₀ ⟶ b₅} {c₀ : H.obj b₅ ⟶ A.obj a₀}
    {c₁ : H.obj b₄ ⟶ A.obj a₁} {c₂ : H.obj b₃ ⟶ A.obj a₂} {k₁ : a₀ ⟶ a₁} {k₂ : a₁ ⟶ a₂}
    (h₁ : H.map t ≫ H.map x ≫ c₁ = (H.map z ≫ c₀) ≫ A.map k₁)
    (h₂ : H.map f ≫ H.map y ≫ c₂ = (H.map x ≫ c₁) ≫ A.map k₂) :
    H.map (t ≫ f ≫ y) ≫ c₂ = (H.map z ≫ c₀) ≫ A.map (k₁ ≫ k₂) := by
  simp only [Functor.map_comp, Category.assoc] at h₁ h₂ ⊢
  rw [h₂, reassoc_of% h₁]

/-- Compose three relations between maps into the values of a functor. -/
private theorem face_exists_chain {𝓐 𝓑 : Type*} [Category 𝓐] [Category 𝓑] (P : 𝓐 ⥤ 𝓑)
    {X X' Y Y' Z : 𝓑} {a₀ a₁ a₂ a₃ : 𝓐} {f : X' ⟶ Y'} {p : Y' ⟶ P.obj a₀} {t : a₀ ⟶ a₁}
    {ti : X' ⟶ X} {th : X ⟶ X'} {g : X ⟶ Y} {q : Y ⟶ P.obj a₁} {m₀ : a₁ ⟶ a₂} {b : X ⟶ P.obj a₂}
    {m : a₂ ⟶ a₃} {g' : X' ⟶ Z} {q' : Z ⟶ P.obj a₃} (h₁ : f ≫ p ≫ P.map t = ti ≫ g ≫ q)
    (h₂ : g ≫ q ≫ P.map m₀ = b) (h₃ : b ≫ P.map m = th ≫ g' ≫ q') (h : ti ≫ th = 𝟙 X') :
    f ≫ p ≫ P.map (t ≫ m₀ ≫ m) = g' ≫ q' := by
  rw [P.map_comp, P.map_comp, reassoc_of% h₁, reassoc_of% h₂, h₃, reassoc_of% h]

variable {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (j : aB.U ⟶ aS.U) (c : ofPresheafHom (yoneda.map j) ≫ aS.map ≅ aB.map ≫ h)
    (T : Scheme.{u}ᵒᵖ)

/-- The object of the source Čech level over `T` given by a point of the represented level. -/
private noncomputable abbrev levelPt (n : SemiSimplexCategoryᵒᵖ)
    (x : ((representedSmoothCech B hB aB).obj n).obj.obj T) :
    (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
      (𝟙 B.toSchPseudofunctor) aB.map).obj ⟨T⟩ :=
  ((relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.2.inv.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))

/-- The object of the target Čech level over `T` given by a point of the represented level. -/
private noncomputable abbrev levelImage (n : SemiSimplexCategoryᵒᵖ)
    (x : ((representedSmoothCech B hB aB).obj n).obj.obj T) :
    (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) h aS.map).obj ⟨T⟩ :=
  ((smoothAtlasCechQ h hB aS aB j c n).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))

/-- The point of the atlas relation given by two points and an isomorphism of their images. -/
private noncomputable abbrev relationPt (n : SemiSimplexCategoryᵒᵖ)
    (x y : ((representedSmoothCech B hB aB).obj n).obj.obj T)
    (φ : levelImage h hB aS aB j c T n x ≅ levelImage h hB aS aB j c T n y) :
    ((smoothAtlasSplitPair h hB hS aS aB j c).W.obj n).obj.obj T :=
  { fst := Discrete.mk x, snd := Discrete.mk y, iso := φ }

/-- The comparison of the face of a point with the reindexed object. -/
private noncomputable def faceIso {i k : SemiSimplexCategoryᵒᵖ} (r : i ⟶ k)
    (x : ((representedSmoothCech B hB aB).obj i).obj.obj T) :
    ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r)
        (𝟙 B.toSchPseudofunctor) aB.map).app ⟨T⟩).toFunctor.obj (levelPt hB aB T i x) ≅
      levelPt hB aB T k (((representedSmoothCech B hB aB).map r).hom.app T x) :=
  { hom := ((smoothAtlasSourceUnitIso hB aB r).hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))
    inv := ((smoothAtlasSourceUnitIso hB aB r).inv.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))
    hom_inv_id := congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
      (smoothAtlasSourceUnitIso hB aB r).hom_inv_id
    inv_hom_id := congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
      (smoothAtlasSourceUnitIso hB aB r).inv_hom_id }

set_option backward.isDefEq.respectTransparency false in
/-- The face of a point of the relation, with its isomorphism read at each vertex. -/
private theorem relationPt_map {i k : SemiSimplexCategoryᵒᵖ} (r : i ⟶ k)
    (x y : ((representedSmoothCech B hB aB).obj i).obj.obj T)
    (φ : levelImage h hB aS aB j c T i x ≅ levelImage h hB aS aB j c T i y) :
    ∃ φ' : levelImage h hB aS aB j c T k (((representedSmoothCech B hB aB).map r).hom.app T x) ≅
        levelImage h hB aS aB j c T k (((representedSmoothCech B hB aB).map r).hom.app T y),
      ((smoothAtlasSplitPair h hB hS aS aB j c).W.map r).hom.app T
          (relationPt h hB hS aS aB j c T i x y φ) = relationPt h hB hS aS aB j c T k _ _ φ' ∧
      ∀ v : Fin (k.unop.len + 1), φ'.hom.fst ≫
          (levelPt hB aB T k (((representedSmoothCech B hB aB).map r).hom.app T y)).iso.hom v ≫
            (aB.map.app ⟨T⟩).toFunctor.map ((faceIso hB aB T r y).inv.snd v) =
        (faceIso hB aB T r x).inv.fst ≫ φ.hom.fst ≫
          (levelPt hB aB T i y).iso.hom (semiSimplexFinMap r v) := by
  let αT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (smoothAtlasReindexComparison h hB aS aB j c r) ⟨T⟩)
  refine ⟨(αT.app (ULift.up (Discrete.mk x))).symm ≪≫
    ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).app
      ⟨T⟩).toFunctor.mapIso φ ≪≫ αT.app (ULift.up (Discrete.mk y)), rfl, fun v => ?_⟩
  have hx : (αT.app (ULift.up (Discrete.mk x))).inv.fst = (faceIso hB aB T r x).inv.fst :=
    (congrArg (fun m => (m.toNatTrans.app (ULift.up (Discrete.mk x))).fst)
      (Pseudofunctor.StrongTrans.isoApp_inv (smoothAtlasReindexComparison h hB aS aB j c r)
        ⟨T⟩)).trans (smoothAtlasReindexComparison_inv_fst h hB aS aB j c r T x)
  have hy : (αT.app (ULift.up (Discrete.mk y))).hom.fst = (faceIso hB aB T r y).hom.fst :=
    (congrArg (fun m => (m.toNatTrans.app (ULift.up (Discrete.mk y))).fst)
      (Pseudofunctor.StrongTrans.isoApp_hom (smoothAtlasReindexComparison h hB aS aB j c r)
        ⟨T⟩)).trans (smoothAtlasReindexComparison_app_fst h hB aS aB j c r T y)
  have hw : (faceIso hB aB T r y).inv.fst ≫
      (levelPt hB aB T i y).iso.hom (semiSimplexFinMap r v) =
      (levelPt hB aB T k (((representedSmoothCech B hB aB).map r).hom.app T y)).iso.hom v ≫
        (aB.map.app ⟨T⟩).toFunctor.map ((faceIso hB aB T r y).inv.snd v) :=
    congrFun (faceIso hB aB T r y).inv.w v
  have hi : (faceIso hB aB T r y).hom.fst ≫ (faceIso hB aB T r y).inv.fst = 𝟙 _ :=
    congrArg (·.fst) (faceIso hB aB T r y).hom_inv_id
  have hf : ((αT.app (ULift.up (Discrete.mk x))).symm ≪≫
      ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexFinMap r) h aS.map).app
        ⟨T⟩).toFunctor.mapIso φ ≪≫ αT.app (ULift.up (Discrete.mk y))).hom.fst =
      (faceIso hB aB T r x).inv.fst ≫ φ.hom.fst ≫ (faceIso hB aB T r y).hom.fst :=
    congrArg₂ (fun a b => a ≫ φ.hom.fst ≫ b) hx hy
  exact (congrArg (· ≫ _) hf).trans (face_comp_chain hw hi)

set_option backward.isDefEq.respectTransparency false in
/-- Two points of the relation with the same source are equal if their isomorphisms agree at
each vertex. -/
private theorem relationPt_ext {n : SemiSimplexCategoryᵒᵖ}
    {x y y' : ((representedSmoothCech B hB aB).obj n).obj.obj T}
    {φ : levelImage h hB aS aB j c T n x ≅ levelImage h hB aS aB j c T n y}
    {φ' : levelImage h hB aS aB j c T n x ≅ levelImage h hB aS aB j c T n y'}
    (H : ∀ v : Fin (n.unop.len + 1), ∃ m : (levelPt hB aB T n y).snd v ⟶ (levelPt hB aB T n y').snd v,
      φ.hom.fst ≫ (levelPt hB aB T n y).iso.hom v ≫ (aB.map.app ⟨T⟩).toFunctor.map m =
        φ'.hom.fst ≫ (levelPt hB aB T n y').iso.hom v) :
    relationPt h hB hS aS aB j c T n x y φ = relationPt h hB hS aS aB j c T n x y' φ' := by
  choose m hm using H
  have hφ : φ.inv.fst ≫ φ.hom.fst = 𝟙 _ := congrArg (·.fst) φ.inv_hom_id
  have hφ' : φ.hom.fst ≫ φ.inv.fst = 𝟙 _ := congrArg (·.fst) φ.hom_inv_id
  let e : levelPt hB aB T n y ⟶ levelPt hB aB T n y' :=
    { fst := φ.inv.fst ≫ φ'.hom.fst
      snd := m
      w := funext fun v => by
        change (φ.inv.fst ≫ φ'.hom.fst) ≫ (levelPt hB aB T n y').iso.hom v =
          (levelPt hB aB T n y).iso.hom v ≫ (aB.map.app ⟨T⟩).toFunctor.map (m v)
        refine (Category.assoc _ _ _).trans ((congrArg (φ.inv.fst ≫ ·) (hm v).symm).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hφ).trans (Category.id_comp _)) }
  have he : IsIso e := (relativeCechLevel_isGroupoidValued (𝟙 B.toSchPseudofunctor) aB _
    T.unop).all_isIso e
  obtain rfl : y = y' := representedSmoothCech_eq_of_iso_inv hB aB n T (asIso e)
  have hthin := sourceCechLevel_isThin hB aB n T
  have he₁ : e = 𝟙 _ := @Subsingleton.elim _ (hthin _ _) _ _
  have he₂ : φ.inv.fst ≫ φ'.hom.fst = 𝟙 _ := congrArg (·.fst) he₁
  have hfst : φ.hom.fst = φ'.hom.fst := by
    have h₁ := congrArg (φ.hom.fst ≫ ·) he₂
    exact ((Category.comp_id _).symm.trans h₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ'.hom.fst) hφ').trans (Category.id_comp _)))
  have hSubA : ∀ {a b : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aS.U)).obj ⟨T⟩},
      Subsingleton (a ⟶ b) := fun {_ _} => inferInstance
  have : φ = φ' := by
    apply Iso.ext
    apply Limits.CategoricalPullback.hom_ext
    · exact hfst
    · funext i
      exact @Subsingleton.elim _ hSubA _ _
  rw [this]

/-- Equal points of the relation have equal isomorphisms at each vertex. -/
private theorem relationPt_vertex_of_eq {n : SemiSimplexCategoryᵒᵖ}
    {x y y' : ((representedSmoothCech B hB aB).obj n).obj.obj T}
    {φ : levelImage h hB aS aB j c T n x ≅ levelImage h hB aS aB j c T n y}
    {φ' : levelImage h hB aS aB j c T n x ≅ levelImage h hB aS aB j c T n y'}
    (H : relationPt h hB hS aS aB j c T n x y φ = relationPt h hB hS aS aB j c T n x y' φ')
    (v : Fin (n.unop.len + 1)) :
    ∃ m : (levelPt hB aB T n y).snd v ⟶ (levelPt hB aB T n y').snd v,
      φ.hom.fst ≫ (levelPt hB aB T n y).iso.hom v ≫ (aB.map.app ⟨T⟩).toFunctor.map m =
        φ'.hom.fst ≫ (levelPt hB aB T n y').iso.hom v := by
  cases H
  exact ⟨𝟙 _, congrArg (φ.hom.fst ≫ ·) ((congrArg (_ ≫ ·)
    (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))⟩

set_option backward.isDefEq.respectTransparency false in
/-- A point of the relation with given source from lifts of the vertices to the atlas of `B`. -/
private theorem relationPt_exists {n : SemiSimplexCategoryᵒᵖ}
    (z : ((representedSmoothCech B hB aB).obj n).obj.obj T)
    (s : Fin (n.unop.len + 1) → (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aB.U)).obj ⟨T⟩)
    (b : ∀ v, (levelPt hB aB T n z).fst ⟶ (aB.map.app ⟨T⟩).toFunctor.obj (s v))
    (κ : ∀ v, ((ofPresheafHom (yoneda.map j)).app ⟨T⟩).toFunctor.obj ((levelPt hB aB T n z).snd v) ⟶
      ((ofPresheafHom (yoneda.map j)).app ⟨T⟩).toFunctor.obj (s v))
    (hκ : ∀ v, (h.app ⟨T⟩).toFunctor.map (b v) ≫ (c.inv.as.app ⟨T⟩).toNatTrans.app (s v) =
      ((h.app ⟨T⟩).toFunctor.map ((levelPt hB aB T n z).iso.hom v) ≫
        (c.inv.as.app ⟨T⟩).toNatTrans.app ((levelPt hB aB T n z).snd v)) ≫
          (aS.map.app ⟨T⟩).toFunctor.map (κ v)) :
    ∃ (y : ((representedSmoothCech B hB aB).obj n).obj.obj T)
      (φ : levelImage h hB aS aB j c T n z ≅ levelImage h hB aS aB j c T n y),
      ∀ v, ∃ m : (levelPt hB aB T n y).snd v ⟶ s v,
        φ.hom.fst ≫ (levelPt hB aB T n y).iso.hom v ≫ (aB.map.app ⟨T⟩).toFunctor.map m = b v := by
  let rep := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.2
  have hinv : ∀ v, IsIso (b v) := fun v => (B.isGroupoid T.unop).all_isIso (b v)
  let ξ : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
      (𝟙 B.toSchPseudofunctor) aB.map).obj ⟨T⟩ :=
    { fst := (levelPt hB aB T n z).fst
      snd := s
      iso := { hom := b
               inv := fun v => inv (b v)
               hom_inv_id := funext fun v => IsIso.hom_inv_id (b v)
               inv_hom_id := funext fun v => IsIso.inv_hom_id (b v) } }
  let unit := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rep.unit ⟨T⟩)).app ξ
  let l := smoothAtlasLevelMap h aS aB j c (Fin (n.unop.len + 1))
  let ψ : (l.app ⟨T⟩).toFunctor.obj (levelPt hB aB T n z) ⟶ (l.app ⟨T⟩).toFunctor.obj ξ :=
    { fst := 𝟙 _
      snd := κ
      w := funext fun v => by
        refine Eq.trans ?_ (hκ v)
        exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _) }
  have hψ : IsIso ψ := (relativeCechLevel_isGroupoidValued h aS _ T.unop).all_isIso ψ
  refine ⟨((rep.hom.app ⟨T⟩).toFunctor.obj ξ).down.as,
    asIso ψ ≪≫ (l.app ⟨T⟩).toFunctor.mapIso unit, fun v => ⟨unit.inv.snd v, ?_⟩⟩
  have hu : unit.inv.fst ≫ b v = (levelPt hB aB T n ((rep.hom.app ⟨T⟩).toFunctor.obj
      ξ).down.as).iso.hom v ≫ (aB.map.app ⟨T⟩).toFunctor.map (unit.inv.snd v) :=
    congrFun unit.inv.w v
  have hi : unit.hom.fst ≫ unit.inv.fst = 𝟙 _ := congrArg (·.fst) unit.hom_inv_id
  change (𝟙 _ ≫ unit.hom.fst) ≫ _ = _
  refine (congrArg₂ (· ≫ ·) (Category.id_comp _) hu.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b v) hi).trans (Category.id_comp _))

/-- Every point of the relation is given by two points and an isomorphism. -/
private theorem exists_eq_relationPt {n : SemiSimplexCategoryᵒᵖ}
    (w : ((smoothAtlasSplitPair h hB hS aS aB j c).W.obj n).obj.obj T)
    {x : ((representedSmoothCech B hB aB).obj n).obj.obj T}
    (hx : ((smoothAtlasSplitPair h hB hS aS aB j c).p₁.app n).hom.app T w = x) :
    ∃ y φ, w = relationPt h hB hS aS aB j c T n x y φ := by
  subst hx
  exact ⟨w.snd.as, w.iso, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- If faces cover the vertices, a point of the relation is determined by its source and faces. -/
private theorem smoothAtlasW_eq_of_faces
    {i k : SemiSimplexCategoryᵒᵖ} {ι : Type} (r : ι → (i ⟶ k))
    (hr : Function.Bijective (fun p : Fin (k.unop.len + 1) × ι => semiSimplexFinMap (r p.2) p.1))
    (w w' : ((smoothAtlasSplitPair h hB hS aS aB j c).W.obj i).obj.obj T)
    (h₁ : ((smoothAtlasSplitPair h hB hS aS aB j c).p₁.app i).hom.app T w =
      ((smoothAtlasSplitPair h hB hS aS aB j c).p₁.app i).hom.app T w')
    (h₂ : ∀ e, ((smoothAtlasSplitPair h hB hS aS aB j c).W.map (r e)).hom.app T w =
      ((smoothAtlasSplitPair h hB hS aS aB j c).W.map (r e)).hom.app T w') : w = w' := by
  obtain ⟨y, φ, rfl⟩ := exists_eq_relationPt h hB hS aS aB j c T w h₁
  obtain ⟨y', φ', hw'⟩ := exists_eq_relationPt h hB hS aS aB j c T w' rfl
  generalize ((smoothAtlasSplitPair h hB hS aS aB j c).p₁.app i).hom.app T w' = x at *
  subst hw'
  refine relationPt_ext h hB hS aS aB j c T fun v => ?_
  obtain ⟨⟨a, e⟩, rfl⟩ := hr.2 v
  obtain ⟨φ₁, g₁, c₁⟩ := relationPt_map h hB hS aS aB j c T (r e) x y φ
  obtain ⟨φ₂, g₂, c₂⟩ := relationPt_map h hB hS aS aB j c T (r e) x y' φ'
  obtain ⟨m, hm⟩ := relationPt_vertex_of_eq h hB hS aS aB j c T
    (g₁.symm.trans ((h₂ e).trans g₂)) a
  let P := (aB.map.app ⟨T⟩).toFunctor
  have hth : (faceIso hB aB T (r e) x).hom.fst ≫ (faceIso hB aB T (r e) x).inv.fst = 𝟙 _ :=
    congrArg (·.fst) (faceIso hB aB T (r e) x).hom_inv_id
  have ht : P.map ((faceIso hB aB T (r e) y).inv.snd a) ≫
      P.map ((faceIso hB aB T (r e) y).hom.snd a) = 𝟙 _ :=
    (P.map_comp _ _).symm.trans ((congrArg P.map
      (congrFun (congrArg (·.snd) (faceIso hB aB T (r e) y).inv_hom_id) a)).trans (P.map_id _))
  refine ⟨(faceIso hB aB T (r e) y).hom.snd a ≫ m ≫ (faceIso hB aB T (r e) y').inv.snd a, ?_⟩
  have key := face_unique_chain hth ((Category.assoc _ _ _).trans (c₁ a))
    ((Category.assoc _ _ _).trans (c₂ a)) ((Category.assoc _ _ _).trans hm) ht
  refine Eq.trans ?_ key
  refine (Category.assoc _ _ _).symm.trans (congrArg ((φ.hom.fst ≫
    (levelPt hB aB T i y).iso.hom (semiSimplexFinMap (r e) a)) ≫ ·) ?_)
  exact (P.map_comp _ _).trans (congrArg (P.map ((faceIso hB aB T (r e) y).hom.snd a) ≫ ·)
    (P.map_comp _ _))

set_option backward.isDefEq.respectTransparency false in
/-- If faces cover the vertices bijectively, faces with matching sources come from a point. -/
private theorem smoothAtlasW_exists_of_faces
    {i k : SemiSimplexCategoryᵒᵖ} {ι : Type} (r : ι → (i ⟶ k))
    (hr : Function.Bijective (fun p : Fin (k.unop.len + 1) × ι => semiSimplexFinMap (r p.2) p.1))
    (z : ((representedSmoothCech B hB aB).obj i).obj.obj T)
    (w : ι → ((smoothAtlasSplitPair h hB hS aS aB j c).W.obj k).obj.obj T)
    (hw : ∀ e, ((smoothAtlasSplitPair h hB hS aS aB j c).p₁.app k).hom.app T (w e) =
      ((representedSmoothCech B hB aB).map (r e)).hom.app T z) :
    ∃ w₀ : ((smoothAtlasSplitPair h hB hS aS aB j c).W.obj i).obj.obj T,
      ((smoothAtlasSplitPair h hB hS aS aB j c).p₁.app i).hom.app T w₀ = z ∧
      ∀ e, ((smoothAtlasSplitPair h hB hS aS aB j c).W.map (r e)).hom.app T w₀ = w e := by
  choose y φ hφ using fun e => exists_eq_relationPt h hB hS aS aB j c T (w e) (hw e)
  let P := (aB.map.app ⟨T⟩).toFunctor
  let J := ((ofPresheafHom (yoneda.map j)).app ⟨T⟩).toFunctor
  have key : ∀ v : Fin (i.unop.len + 1),
      ∃ (s : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj aB.U)).obj ⟨T⟩)
        (b : (levelPt hB aB T i z).fst ⟶ P.obj s)
        (κ : J.obj ((levelPt hB aB T i z).snd v) ⟶ J.obj s),
        ((h.app ⟨T⟩).toFunctor.map b ≫ (c.inv.as.app ⟨T⟩).toNatTrans.app s =
          ((h.app ⟨T⟩).toFunctor.map ((levelPt hB aB T i z).iso.hom v) ≫
            (c.inv.as.app ⟨T⟩).toNatTrans.app ((levelPt hB aB T i z).snd v)) ≫
              (aS.map.app ⟨T⟩).toFunctor.map κ) ∧
        ∀ e a, semiSimplexFinMap (r e) a = v →
          ∃ m : s ⟶ (levelPt hB aB T k (y e)).snd a, b ≫ P.map m =
            (faceIso hB aB T (r e) z).hom.fst ≫ (φ e).hom.fst ≫
              (levelPt hB aB T k (y e)).iso.hom a := by
    intro v
    obtain ⟨⟨a, e⟩, rfl⟩ := hr.2 v
    have h₁ := congrFun (((smoothAtlasLevelMap h aS aB j c (Fin (k.unop.len + 1))).app
      ⟨T⟩).toFunctor.map (faceIso hB aB T (r e) z).hom).w a
    have h₂ := congrFun (φ e).hom.w a
    refine ⟨(levelPt hB aB T k (y e)).snd a, (faceIso hB aB T (r e) z).hom.fst ≫ (φ e).hom.fst ≫
        (levelPt hB aB T k (y e)).iso.hom a,
      J.map ((faceIso hB aB T (r e) z).hom.snd a) ≫ (φ e).hom.snd a,
      face_functor_chain (h.app ⟨T⟩).toFunctor (aS.map.app ⟨T⟩).toFunctor h₁ h₂, ?_⟩
    intro e' a' hv
    have hp : (a', e') = (a, e) := hr.1 hv
    cases hp
    exact ⟨𝟙 _, (congrArg (_ ≫ ·) (P.map_id _)).trans (Category.comp_id _)⟩
  choose s b κ hκ hm using key
  obtain ⟨y₀, φ₀, h₀⟩ := relationPt_exists h hB aS aB j c T z s b κ hκ
  refine ⟨relationPt h hB hS aS aB j c T i z y₀ φ₀, rfl, fun e => ?_⟩
  obtain ⟨φ₁, g₁, c₁⟩ := relationPt_map h hB hS aS aB j c T (r e) z y₀ φ₀
  refine g₁.trans (Eq.trans ?_ (hφ e).symm)
  refine relationPt_ext h hB hS aS aB j c T fun a => ?_
  obtain ⟨m₀, hm₀⟩ := h₀ (semiSimplexFinMap (r e) a)
  obtain ⟨m, hm'⟩ := hm (semiSimplexFinMap (r e) a) e a rfl
  have hth : (faceIso hB aB T (r e) z).inv.fst ≫ (faceIso hB aB T (r e) z).hom.fst = 𝟙 _ :=
    congrArg (·.fst) (faceIso hB aB T (r e) z).inv_hom_id
  refine ⟨(faceIso hB aB T (r e) y₀).inv.snd a ≫ m₀ ≫ m, ?_⟩
  exact face_exists_chain P (c₁ a) hm₀ hm' hth

/-- A point of the atlas relation over a point of the doubled Čech level is the same as two
points of the relation, one over each family of doubled vertices. -/
theorem smoothAtlasSplitPair_double_existsUnique {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (j : aB.U ⟶ aS.U) (c : ofPresheafHom (yoneda.map j) ≫ aS.map ≅ aB.map ≫ h)
    (n : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ) :
    let U := representedSmoothCech B hB aB
    let D := smoothAtlasSplitPair h hB hS aS aB j c
    let n₂ := semiSimplexDoubleFunctor.op.obj n
    ∀ (z : (U.obj n₂).obj.obj T) (w₁ w₂ : (D.W.obj n).obj.obj T),
      (D.p₁.app n).hom.app T w₁ = ((semiSimplexDoubleMap₁ U).app n).hom.app T z →
      (D.p₁.app n).hom.app T w₂ = ((semiSimplexDoubleMap₂ U).app n).hom.app T z →
      ∃! w : (D.W.obj n₂).obj.obj T,
        (D.p₁.app n₂).hom.app T w = z ∧
        ((semiSimplexDoubleMap₁ D.W).app n).hom.app T w = w₁ ∧
        ((semiSimplexDoubleMap₂ D.W).app n).hom.app T w = w₂ := by
  intro U D n₂ z w₁ w₂ h₁ h₂
  let r : Bool → (n₂ ⟶ n) := fun e => cond e (Quiver.Hom.op (semiSimplexDoubleTheta₂.app n.unop))
    (Quiver.Hom.op (semiSimplexDoubleTheta₁.app n.unop))
  have hr : Function.Bijective
      (fun p : Fin (n.unop.len + 1) × Bool => semiSimplexFinMap (r p.2) p.1) := by
    have hp : (fun p : Fin (n.unop.len + 1) × Bool => semiSimplexFinMap (r p.2) p.1) =
        semiSimplexDoubleIdx n.unop := by
      funext ⟨i, e⟩
      cases e with
      | false =>
        exact (Equiv.symm_apply_eq _).mp (congrFun (semiSimplexDoubleIdx_symm_theta₁ n.unop) i)
      | true =>
        exact (Equiv.symm_apply_eq _).mp (congrFun (semiSimplexDoubleIdx_symm_theta₂ n.unop) i)
    rw [hp]
    exact (semiSimplexDoubleIdx n.unop).bijective
  rw [semiSimplexDoubleMap₁_app] at h₁
  rw [semiSimplexDoubleMap₂_app] at h₂
  simp only [semiSimplexDoubleMap₁_app, semiSimplexDoubleMap₂_app]
  obtain ⟨w, hw, hwr⟩ := smoothAtlasW_exists_of_faces h hB hS aS aB j c T r hr z
    (fun e => cond e w₂ w₁) (fun e => by cases e with | false => exact h₁ | true => exact h₂)
  refine ⟨w, ⟨hw, hwr false, hwr true⟩, fun w' hw' => ?_⟩
  refine smoothAtlasW_eq_of_faces h hB hS aS aB j c T r hr w' w (hw'.1.trans hw.symm) fun e => ?_
  cases e with
  | false => exact hw'.2.1.trans (hwr false).symm
  | true => exact hw'.2.2.trans (hwr true).symm

end HodgeAtoms.Stack
