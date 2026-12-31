module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.presentation_generators
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Scalar functors on the source and target of a morphism correspond when they correspond after a
fully faithful functor. -/
private theorem exists_scalar_iso {X Y Z Z' : Type*} [Category* X] [Category* Y] [Category* Z]
    [Category* Z'] {A : X ⥤ X} {A' : Y ⥤ Y} {t : X ⥤ Y} {p : X ⥤ Z} {p' : Y ⥤ Z'} {G : Z ⥤ Z'}
    {S : Z ⥤ Z} {S' : Z' ⥤ Z'} (E : t ⋙ p' ≅ p ⋙ G) (a : A ⋙ p ≅ p ⋙ S) (a' : A' ⋙ p' ≅ p' ⋙ S')
    (ρ : S ⋙ G ≅ G ⋙ S') (hf : p'.Full) (hf' : p'.Faithful) :
    ∃ τ : A ⋙ t ≅ t ⋙ A', ∀ x, p'.map (τ.hom.app x) =
      E.hom.app (A.obj x) ≫ G.map (a.hom.app x) ≫ ρ.hom.app (p.obj x) ≫ S'.map (E.inv.app x) ≫
        a'.inv.app (t.obj x) := by
  refine ⟨NatIso.ofComponents (fun x => p'.preimageIso
    (E.app (A.obj x) ≪≫ G.mapIso (a.app x) ≪≫ ρ.app (p.obj x) ≪≫ S'.mapIso (E.app x).symm ≪≫
      (a'.app (t.obj x)).symm)) (fun {x y} f => p'.map_injective ?_), fun x => ?_⟩
  · have h₁ := E.hom.naturality (A.map f)
    have h₂ := a.hom.naturality f
    have h₃ := ρ.hom.naturality (p.map f)
    have h₄ := E.inv.naturality f
    have h₅ := a'.inv.naturality (t.map f)
    simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃ h₄ h₅
    simp only [Functor.comp_map, Functor.comp_obj, Functor.map_comp, Functor.preimageIso_hom,
      Functor.map_preimage, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv, Category.assoc]
    rw [reassoc_of% h₁, ← G.map_comp_assoc, h₂, G.map_comp_assoc, reassoc_of% h₃,
      ← S'.map_comp_assoc, h₄, S'.map_comp_assoc, h₅]
  · simp

/-- The tensor law of a monoidal transformation between composites, with the tensorators of the
composites written out. -/
private theorem isMonoidal_comp_tensor {M N N' K : Type*} [Category* M] [Category* N]
    [Category* N'] [Category* K] [MonoidalCategory M] [MonoidalCategory N] [MonoidalCategory N']
    [MonoidalCategory K] {F : M ⥤ N} {G : N ⥤ K} {F' : M ⥤ N'} {G' : N' ⥤ K} [F.LaxMonoidal]
    [G.LaxMonoidal] [F'.LaxMonoidal] [G'.LaxMonoidal] (E : F ⋙ G ⟶ F' ⋙ G')
    (h : NatTrans.IsMonoidal E) (x y : M) :
    (Functor.LaxMonoidal.μ G (F.obj x) (F.obj y) ≫ G.map (Functor.LaxMonoidal.μ F x y)) ≫
        E.app (x ⊗ y) =
      (show G.obj (F.obj x) ⊗ G.obj (F.obj y) ⟶ G'.obj (F'.obj x) ⊗ G'.obj (F'.obj y) from
        E.app x ⊗ₘ E.app y) ≫
        Functor.LaxMonoidal.μ G' (F'.obj x) (F'.obj y) ≫ G'.map (Functor.LaxMonoidal.μ F' x y) := by
  have ht := h.tensor x y
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at ht
  exact ht

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The action of a morphism of quotient objects over an object of the site on the sections of the
torsors. -/
abbrev sliceQuotientSectionMap {A B : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ B} {U : C}
    {x y : sliceQuotientObjects J A B δ U} (f : x ⟶ y) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) : y.torsor.sheaf.obj.obj (op W) :=
  f.toIso.hom.hom.hom.app (op W) p

theorem sliceQuotientSectionMap_hom_inv {A B : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ B} {U : C}
    {x y : sliceQuotientObjects J A B δ U} (f : x ≅ y) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) :
    sliceQuotientSectionMap f.inv W (sliceQuotientSectionMap f.hom W p) = p :=
  congrArg (fun k => sliceQuotientSectionMap k W p) f.hom_inv_id

theorem sliceQuotientSectionMap_inv_hom {A B : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ B} {U : C}
    {x y : sliceQuotientObjects J A B δ U} (f : x ≅ y) (W : Over U)
    (p : y.torsor.sheaf.obj.obj (op W)) :
    sliceQuotientSectionMap f.hom W (sliceQuotientSectionMap f.inv W p) = p :=
  congrArg (fun k => sliceQuotientSectionMap k W p) f.inv_hom_id

local notation "act" => sliceQuotientSectionMap

variable {O : Sheaf J RingCat.{w}} {d e : Arrow (SheafOfModules.{w} O)} {m : d ⟶ e}
  {H K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))}
  {h : H.Transition} {k : K.Transition}
  {η : (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
    (PicardStackDiagram.reindexTransition
      (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
    (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))}
  {κ : (K.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e))
    (PicardStackDiagram.reindexTransition
      (multiplicativeScalarRestrictionSection O.obj).toFunctor k)
    (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj e))}
  {g : (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e))
    (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
  (hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g)
  {θ : (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
    (K.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor)
    (PicardStackDiagram.reindexTransition
      (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
    (PicardStackDiagram.reindexTransition
      (multiplicativeScalarRestrictionSection O.obj).toFunctor k)}
  (ε : Pseudofunctor.StrongTrans.Modification (θ.comp κ).toStrongTrans (η.comp g).toStrongTrans)
  (hε : ∀ X, IsIso (ε.app X))

/-- The fibre isomorphism of an invertible modification from `θ` followed by the presentation of
the target to the presentation of the source followed by the pushforward. -/
noncomputable abbrev presentationSquareIso (b : Cᵒᵖ) :
    (θ.toStrongTrans.app ⟨b⟩).toFunctor ⋙ (κ.toStrongTrans.app ⟨b⟩).toFunctor ≅
      (η.toStrongTrans.app ⟨b⟩).toFunctor ⋙ (g.toStrongTrans.app ⟨b⟩).toFunctor :=
  Cat.Hom.toNatIso (@asIso _ _ _ _ (ε.app ⟨b⟩) (hε ⟨b⟩))

/-- The map on sections of the presenting torsors given by such a modification: a section goes to
its image in the pushforward, transported to the torsor of the image object. -/
noncomputable abbrev presentationSectionMap {b : Cᵒᵖ} {W : Over b.unop}
    (x : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩)
    (p : ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W)) :
    ((κ.toStrongTrans.app ⟨b⟩).toFunctor.obj
      ((θ.toStrongTrans.app ⟨b⟩).toFunctor.obj x)).torsor.sheaf.obj.obj (op W) :=
  ((presentationSquareIso ε hε b).inv.app x).toIso.hom.hom.hom.app (op W)
    (hg.sectionMap (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p)

private theorem square_res {b c : Cᵒᵖ} (r : b ⟶ c)
    (x : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩) :
    (presentationSquareIso ε hε c).hom.app
        ((H.diagram.map ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map
          r).toLoc).toFunctor.obj x) ≫
      (g.toStrongTrans.app ⟨c⟩).toFunctor.map
        ((η.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app x) ≫
      (g.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app
        ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) =
    (κ.toStrongTrans.app ⟨c⟩).toFunctor.map
        ((θ.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app x) ≫
      (κ.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app
        ((θ.toStrongTrans.app ⟨b⟩).toFunctor.obj x) ≫
      (((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).diagram.map
        r.toLoc).toFunctor.map ((presentationSquareIso ε hε b).hom.app x)) := by
  exact (congrArg (fun t => _ ≫ t)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app η.toStrongTrans g.toStrongTrans r.toLoc x)).symm.trans
    ((modification_naturality_app ε r.toLoc x).trans
      ((congrArg (fun t => t ≫ _)
        (Pseudofunctor.StrongTrans.comp_naturality_hom_app θ.toStrongTrans κ.toStrongTrans r.toLoc x)).trans
        (Category.assoc _ _ _)))

/-- The section map of the square is compatible with restriction. -/
theorem presentationSectionMap_res {b c : Cᵒᵖ} (r : b ⟶ c) {W : Over c.unop}
    (x : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩)
    (p : ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x).torsor.sheaf.obj.obj
      (op ((Over.map r.unop).obj W))) :
    act ((κ.toStrongTrans.app ⟨c⟩).toFunctor.map
        ((θ.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app x)) W
      (presentationSectionMap hg ε hε _
        (act ((η.toStrongTrans.naturality r.toLoc).inv.toNatTrans.app x) W p)) =
      act ((κ.toStrongTrans.naturality r.toLoc).inv.toNatTrans.app
        ((θ.toStrongTrans.app ⟨b⟩).toFunctor.obj x)) W
        (presentationSectionMap (W := (Over.map r.unop).obj W) hg ε hε x p) := by
  let q := presentationSectionMap hg ε hε _
    (act ((η.toStrongTrans.naturality r.toLoc).inv.toNatTrans.app x) W p)
  let z := act ((κ.toStrongTrans.app ⟨c⟩).toFunctor.map
    ((θ.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app x)) W q
  have h := congrArg (fun t => act t W q) (square_res (g := g) ε hε r x)
  have hl : act ((g.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app
      ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)) W
      (act ((g.toStrongTrans.app ⟨c⟩).toFunctor.map
        ((η.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app x)) W
        (act ((presentationSquareIso ε hε c).hom.app _) W q)) =
      hg.sectionMap (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
        ((Over.map r.unop).obj W) p :=
    (congrArg (act _ W) ((congrArg (act _ W)
      (sliceQuotientSectionMap_inv_hom ((presentationSquareIso ε hε c).app _) W _)).trans
      ((hg.sectionMap_map ((η.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app x) W _).trans
        (congrArg (hg.sectionMap _ W)
          (sliceQuotientSectionMap_inv_hom ((Cat.Hom.toNatIso (η.toStrongTrans.naturality r.toLoc)).app x) W p))))).trans
      (hg.sectionMap_res r.unop ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p)
  have hz : act ((presentationSquareIso ε hε b).hom.app x) ((Over.map r.unop).obj W)
      (act ((κ.toStrongTrans.naturality r.toLoc).hom.toNatTrans.app
        ((θ.toStrongTrans.app ⟨b⟩).toFunctor.obj x)) W z) =
      hg.sectionMap (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
        ((Over.map r.unop).obj W) p := h.symm.trans hl
  have hz' := (sliceQuotientSectionMap_hom_inv ((presentationSquareIso ε hε b).app x) ((Over.map r.unop).obj W) _).symm.trans
    (congrArg (act ((presentationSquareIso ε hε b).inv.app x) ((Over.map r.unop).obj W)) hz)
  exact (sliceQuotientSectionMap_hom_inv ((Cat.Hom.toNatIso (κ.toStrongTrans.naturality r.toLoc)).app
    ((θ.toStrongTrans.app ⟨b⟩).toFunctor.obj x)) W z).symm.trans
    (congrArg (act ((κ.toStrongTrans.naturality r.toLoc).inv.toNatTrans.app _) W) hz')

/-- The section map of the square is natural. -/
theorem presentationSectionMap_map {b : Cᵒᵖ} {W : Over b.unop}
    {x y : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩}
    (f : x ⟶ y) (p : ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W)) :
    sliceQuotientSectionMap ((κ.toStrongTrans.app ⟨b⟩).toFunctor.map
        ((θ.toStrongTrans.app ⟨b⟩).toFunctor.map f)) W (presentationSectionMap hg ε hε x p) =
      presentationSectionMap hg ε hε y
        (sliceQuotientSectionMap ((η.toStrongTrans.app ⟨b⟩).toFunctor.map f) W p) := by
  have hn := congrArg (fun t => act t W (hg.sectionMap (U := b.unop)
    ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p))
    ((presentationSquareIso ε hε b).inv.naturality f)
  exact hn.symm.trans (congrArg (act ((presentationSquareIso ε hε b).inv.app y) W)
    (hg.sectionMap_map ((η.toStrongTrans.app ⟨b⟩).toFunctor.map f) W p))

/-- The section map of the square is compatible with contracted sections. -/
theorem presentationSectionMap_ten (b : Cᵒᵖ) (W : Over b.unop) :
    letI := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal ⟨b⟩
    letI := (K.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal ⟨b⟩
    ∀ (x y : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩)
      (p : ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W))
      (q : ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj y).torsor.sheaf.obj.obj (op W))
      (_ : ∀ X, letI := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal X
        letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).monoidal X
        letI := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).symmetric X
        letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).symmetric X
        letI := (θ.comp κ).braided X
        letI := (η.comp g).braided X
        NatTrans.IsMonoidal (ε.app X).toNatTrans),
      act ((κ.toStrongTrans.app ⟨b⟩).toFunctor.map
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (θ.toStrongTrans.app ⟨b⟩).toFunctor
            (θ.braided ⟨b⟩).toMonoidal.toLaxMonoidal x y)) W
        (act (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (κ.toStrongTrans.app ⟨b⟩).toFunctor
            (κ.braided ⟨b⟩).toMonoidal.toLaxMonoidal _ _) W
          (quotientPicardSection J _ _ _ b.unop _ _ W (presentationSectionMap hg ε hε x p)
            (presentationSectionMap hg ε hε y q))) =
        presentationSectionMap hg ε hε (MonoidalCategoryStruct.tensorObj
          (C := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).diagram.obj ⟨b⟩) x y)
          (act (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (η.toStrongTrans.app ⟨b⟩).toFunctor
            (η.braided ⟨b⟩).toMonoidal.toLaxMonoidal x y) W
            (quotientPicardSection J _ _ _ b.unop _ _ W p q)) := by
  intro x y p q hmon
  letI := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal ⟨b⟩
  letI := (K.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal ⟨b⟩
  letI := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).symmetric ⟨b⟩
  letI := (K.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).symmetric ⟨b⟩
  letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).monoidal ⟨b⟩
  letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).monoidal ⟨b⟩
  letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).symmetric ⟨b⟩
  letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).symmetric ⟨b⟩
  letI := θ.braided ⟨b⟩
  letI := κ.braided ⟨b⟩
  letI := η.braided ⟨b⟩
  letI := g.braided ⟨b⟩
  have ht := isMonoidal_comp_tensor (M := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).diagram.obj ⟨b⟩)
    (N := (K.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).diagram.obj ⟨b⟩)
    (F := (θ.toStrongTrans.app ⟨b⟩).toFunctor)
    (G := (κ.toStrongTrans.app ⟨b⟩).toFunctor) (F' := (η.toStrongTrans.app ⟨b⟩).toFunctor)
    (G' := (g.toStrongTrans.app ⟨b⟩).toFunctor) (ε.app ⟨b⟩).toNatTrans (hmon ⟨b⟩) x y
  have h := congrArg (fun t => act t W (quotientPicardSection J _ _ _ b.unop _ _ W
    (presentationSectionMap hg ε hε x p) (presentationSectionMap hg ε hε y q))) ht
  have hr := (congrArg (fun t => act ((g.toStrongTrans.app ⟨b⟩).toFunctor.map
      (Functor.LaxMonoidal.μ (η.toStrongTrans.app ⟨b⟩).toFunctor x y)) W
      (act (Functor.LaxMonoidal.μ (g.toStrongTrans.app ⟨b⟩).toFunctor _ _) W t))
    ((quotientPicardSection_tensorHom _ _ _ b.unop ((presentationSquareIso ε hε b).hom.app x)
      ((presentationSquareIso ε hε b).hom.app y) W (presentationSectionMap hg ε hε x p)
      (presentationSectionMap hg ε hε y q)).trans
      (congrArg₂ (quotientPicardSection J _ _ _ b.unop _ _ W)
        (sliceQuotientSectionMap_inv_hom ((presentationSquareIso ε hε b).app x) W _)
        (sliceQuotientSectionMap_inv_hom ((presentationSquareIso ε hε b).app y) W _)))).trans
    ((congrArg (act _ W) (hg.sectionMap_ten b.unop ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
      ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj y) W p q)).trans
      (hg.sectionMap_map (Functor.LaxMonoidal.μ (η.toStrongTrans.app ⟨b⟩).toFunctor x y) W _))
  exact (sliceQuotientSectionMap_hom_inv ((presentationSquareIso ε hε b).app _) W _).symm.trans
    (congrArg (act ((presentationSquareIso ε hε b).inv.app _) W) (h.trans hr))

variable {σ : ∀ (U : C) (s : O.obj.obj (op U)),
      (H.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from
          s)).toLoc).toFunctor ⋙ (η.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (η.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar d.hom U s}
  {σ' : ∀ (U : C) (s : O.obj.obj (op U)),
      (K.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from
          s)).toLoc).toFunctor ⋙ (κ.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (κ.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar e.hom U s}

private theorem exists_scalar_iso_section (hκ : PicardStackDiagram.IsEquivalence κ)
    (hσ : ScalarPresentationLaws d H h η σ) (hσ' : ScalarPresentationLaws e K k κ σ')
    (b : Cᵒᵖ) (s : O.obj.obj b) :
    ∃ τ : (H.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) b).map
          (show SingleObj.star (O.obj.obj b) ⟶ SingleObj.star (O.obj.obj b) from
            s)).toLoc).toFunctor ⋙ scalarPureApp O.obj H K h k θ b ≅
        scalarPureApp O.obj H K h k θ b ⋙
          (K.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) b).map
            (show SingleObj.star (O.obj.obj b) ⟶ SingleObj.star (O.obj.obj b) from
              s)).toLoc).toFunctor,
      ∀ {W : Over b.unop}
        (x : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩)
        (p : (presentationGenerators d H h η σ hσ).sec b W x),
        (presentationGenerators e K k κ σ' hσ').map (τ.hom.app x)
            (presentationSectionMap hg ε hε _
              ((presentationGenerators d H h η σ hσ).gen b s x p)) =
          (presentationGenerators e K k κ σ' hσ').gen b s _
            (presentationSectionMap hg ε hε x p) := by
  have hE : (κ.toStrongTrans.app ⟨b⟩).toFunctor.IsEquivalence := hκ.app_isEquivalence ⟨b⟩
  obtain ⟨ρ, hρ⟩ := hg.exists_scalar_comparison m b.unop s
  obtain ⟨τ, hτ⟩ := exists_scalar_iso (presentationSquareIso ε hε b) (σ b.unop s) (σ' b.unop s) ρ
    inferInstance inferInstance
  refine ⟨τ, fun {W} x p => ?_⟩
  refine (congrArg (fun f => act f W _) (hτ x)).trans ?_
  change act _ W (act _ W (act _ W (act _ W (act _ W _)))) = act _ W _
  refine congrArg (act ((σ' b.unop s).inv.app _) W) ?_
  refine Eq.trans ?_ (moduleScalar_map_gen e.hom b.unop s
    ((presentationSquareIso ε hε b).inv.app x) W _)
  refine congrArg (act ((moduleScalar e.hom b.unop s).map
    ((presentationSquareIso ε hε b).inv.app x)) W) ?_
  refine Eq.trans ?_ (hρ _ W p)
  refine congrArg (act (ρ.hom.app _) W) ?_
  refine (congrArg (act _ W) (sliceQuotientSectionMap_inv_hom ((presentationSquareIso ε hε b).app _) W _)).trans ?_
  refine (hg.sectionMap_map ((σ b.unop s).hom.app x) W _).trans ?_
  exact congrArg (hg.sectionMap _ W) (sliceQuotientSectionMap_inv_hom ((σ b.unop s).app x) W _)

/-- A morphism between the restrictions of two scalar presentations which is compatible, through
the presentations, with the pushforward along a map of arrows of modules has scalar compatibility
isomorphisms, and these carry the generators of the source to the generators of the target. -/
@[blueprint "scalar_compatibility_of_presentations"]
theorem exists_scalarCompatibility_of_presentations (hκ : PicardStackDiagram.IsEquivalence κ)
    (hσ : ScalarPresentationLaws d H h η σ) (hσ' : ScalarPresentationLaws e K k κ σ')
    (hmon : ∀ X, letI := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).monoidal X
      letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).monoidal X
      letI := (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).symmetric X
      letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).symmetric X
      letI := (θ.comp κ).braided X
      letI := (η.comp g).braided X
      NatTrans.IsMonoidal (ε.app X).toNatTrans) :
    ∃ τ : ScalarCompatibility O.obj H K h k θ, ∀ (b : Cᵒᵖ) (s : O.obj.obj b) {W : Over b.unop}
      (x : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩)
      (p : (presentationGenerators d H h η σ hσ).sec b W x),
      (presentationGenerators e K k κ σ' hσ').map ((τ.iso b s).hom.app x)
          (presentationSectionMap hg ε hε _ ((presentationGenerators d H h η σ hσ).gen b s x p)) =
        (presentationGenerators e K k κ σ' hσ').gen b s _
          (presentationSectionMap hg ε hε x p) := by
  choose τ hτ using exists_scalar_iso_section hg ε hε hκ hσ hσ'
  refine Exists.elim (exists_scalarCompatibility_of_generators
    (presentationGenerators d H h η σ hσ) (presentationGenerators e K k κ σ' hσ') θ
    (fun {b W} x p => presentationSectionMap hg ε hε x p) ?_ ?_ ?_ ?_ ?_ ?_ τ
    (fun b s {W} x p => hτ b s x p))
    (fun τ' hτ' => ⟨τ', fun b s {W} x p => by rw [hτ']; exact hτ b s x p⟩)
  · intro b W x y f p
    exact presentationSectionMap_map hg ε hε f p
  · intro b c r W x p
    exact presentationSectionMap_res hg ε hε r x p
  · intro b W x y p q
    exact presentationSectionMap_ten hg ε hε b W x y p q hmon
  · intro b c r W x
    exact presentationGenerators_res_surjective hσ r W x
  · intro b s x y f f' hff
    exact presentationGenerators_hom_ext hσ' hκ
      (fun W => (presentationGenerators d H h η σ hσ).sec b W x)
      (sliceQuotient_sections_local J _ _ _ b.unop _) _ f f' hff
  · intro b s x y z f f' hff
    exact presentationGenerators_tensor_ext hσ' hκ
      (fun W => (presentationGenerators d H h η σ hσ).sec b W x)
      (fun W => (presentationGenerators d H h η σ hσ).sec b W y)
      (sliceQuotient_sections_local J _ _ _ b.unop _)
      (sliceQuotient_sections_local J _ _ _ b.unop _) _ _ f f' hff

end HodgeAtoms.Stack
