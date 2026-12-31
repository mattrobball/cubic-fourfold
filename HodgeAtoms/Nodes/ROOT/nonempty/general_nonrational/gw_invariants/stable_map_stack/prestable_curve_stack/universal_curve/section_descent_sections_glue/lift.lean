module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_hom_amalgamation_unique
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false in
private lemma sectionDescentSectionsLift_mapHom (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData p)
    (X : MarkedCurveSections.Family n S)
    (φ : ∀ i, (D.obj i).obj ≅ ((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj X)
    (s : SplitEpi (MarkedCurveSections.familyOf X).space.hom)
    (hsec : ∀ i, (MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val =
      ((((markedCurveSectionData.{u} n).curve.toDescentData p).obj ⟨s⟩).obj i).val)
    {T : Scheme.{u}} {i : ι} (f : T ⟶ U i) :
    (((markedCurveSectionData.{u} n).curve.map f.op.toLoc).toFunctor.map
      (Functor.Elements.isoMk (φ i) (hsec i) :
        D.obj i ≅ ((((markedCurveSectionData.{u} n).curve.toDescentData p).obj ⟨s⟩).obj i)).hom).hom =
      ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom := by
  show (((MarkedCurveSections.restrictCurve f.op n).map
    (Functor.Elements.isoMk (φ i) (hsec i) :
      D.obj i ≅ ((((markedCurveSectionData.{u} n).curve.toDescentData p).obj ⟨s⟩).obj i)).hom)).hom =
    ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma sectionDescentSectionsLift_localSectionEq (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData p)
    (X : MarkedCurveSections.Family n S)
    (φ : ∀ i, (D.obj i).obj ≅ ((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj X)
    (s : SplitEpi (MarkedCurveSections.familyOf X).space.hom)
    (hs : ∀ i, yoneda.map (p i) ≫ s.section_.hom =
      ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val).section_.hom ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i)))
    (i : ι) :
    (MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val =
      ((((markedCurveSectionData.{u} n).curve.toDescentData p).obj ⟨s⟩).obj i).val := by
  apply SplitEpi.ext
  apply InducedCategory.hom_ext
  apply Limits.pullback.hom_ext
  · exact (hs i).symm.trans
      (SplitEpi.pullback_section_fst
        (⟨s.section_.hom, congrArg (·.hom) s.id⟩ :
          SplitEpi (MarkedCurveSections.familyOf X).space.hom.hom)
        (yoneda.map (p i))).symm
  · exact (congrArg InducedCategory.Hom.hom
      ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val).id).trans
      (congrArg InducedCategory.Hom.hom
        ((((markedCurveSectionData n).curve.toDescentData p).obj ⟨s⟩).obj i).val.id).symm

set_option backward.isDefEq.respectTransparency false in
private lemma sectionDescentSectionsLift_mapPullHomComp (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (X : MarkedCurveSections.Family n S)
    (s : SplitEpi (MarkedCurveSections.familyOf X).space.hom)
    {T : Scheme.{u}} {i j : ι} (f : T ⟶ U i) (g : T ⟶ U j)
    (hg : g ≫ p j = f ≫ p i) :
    ((Pseudofunctor.StrongTrans.mapPullHom (markedCurveSectionData n).projection) (f₁ := f)
        (M₁ := ((markedCurveSectionData n).curve.map (p i).op.toLoc).toFunctor.obj ⟨s⟩)
        (f₂ := f ≫ p i) (M₂ := ⟨s⟩)
        (((markedCurveSectionData n).curve.mapComp' (p i).op.toLoc f.op.toLoc
          (f ≫ p i).op.toLoc rfl).inv.toNatTrans.app ⟨s⟩) =
      ((((markedCurveSectionData n).curve.mapComp' (p i).op.toLoc f.op.toLoc
        (f ≫ p i).op.toLoc rfl).inv.toNatTrans.app ⟨s⟩).hom)) ∧
    ((Pseudofunctor.StrongTrans.mapPullHom (markedCurveSectionData n).projection) (f₁ := f ≫ p i)
        (M₁ := ⟨s⟩)
        (f₂ := g) (M₂ := ((markedCurveSectionData n).curve.map (p j).op.toLoc).toFunctor.obj ⟨s⟩)
        (((markedCurveSectionData n).curve.mapComp' (p j).op.toLoc g.op.toLoc
          (f ≫ p i).op.toLoc (congrArg (fun k : T ⟶ S => k.op.toLoc) hg)).hom.toNatTrans.app ⟨s⟩) =
      ((((markedCurveSectionData n).curve.mapComp' (p j).op.toLoc g.op.toLoc
        (f ≫ p i).op.toLoc (congrArg (fun k : T ⟶ S => k.op.toLoc) hg)).hom.toNatTrans.app ⟨s⟩).hom)) := by
  have hnatHom : ∀ {A B : LocallyDiscrete Schemeᵒᵖ} (α : A ⟶ B)
      (M : (markedCurveSectionData n).curve.obj A),
      (((markedCurveSectionData n).projection.naturality α).hom.toNatTrans.app M) = 𝟙 _ := by
    intro A B α M
    rfl
  have hnatInv : ∀ {A B : LocallyDiscrete Schemeᵒᵖ} (α : A ⟶ B)
      (M : (markedCurveSectionData n).curve.obj A),
      (((markedCurveSectionData n).projection.naturality α).inv.toNatTrans.app M) = 𝟙 _ := by
    intro A B α M
    rfl
  have happ : ∀ {Y : Scheme.{u}}
      {M₁ M₂ : (markedCurveSectionData n).curve.obj (LocallyDiscrete.mk (op Y))}
      (φ : M₁ ⟶ M₂),
      (((markedCurveSectionData n).projection.app (LocallyDiscrete.mk (op Y))).toFunctor.map φ) =
        φ.hom := by
    intro Y M₁ M₂ φ
    exact Functor.Elements.π_map (MarkedCurveSections.sections n Y) φ
  constructor
  · rw [Pseudofunctor.StrongTrans.mapPullHom_def, hnatInv, hnatHom, Category.id_comp, happ]
    erw [Category.comp_id]
  · rw [Pseudofunctor.StrongTrans.mapPullHom_def, hnatInv, hnatHom, Category.id_comp, happ]
    erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Forward `mapComp'` comparison for marked curve families with a section, at an arbitrary
composite identified by an equality hypothesis: after substituting the composite variable,
both comparison equalities are `rfl` and the projection identity applies. -/
private lemma sectionDescentSectionsLift_hkey2 (n : ℕ) {S V T : Scheme.{u}}
    (u : V ⟶ S) (v : T ⟶ V) (E : MarkedCurveSections.Curve n S) :
    ∀ (q : T ⟶ S) (hq : v ≫ u = q),
      ((((markedCurveSectionData n).curve.mapComp' u.op.toLoc v.op.toLoc
          q.op.toLoc (congrArg (fun k : T ⟶ S => k.op.toLoc) hq)).hom.toNatTrans.app E).hom) =
        (((markedCurveStack n).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc
          (congrArg (fun k : T ⟶ S => k.op.toLoc) hq)).hom.toNatTrans.app E.obj) := by
  intro q hq
  subst q
  exact curvePseudofunctor_mapComp'_hom_hom n u v _ rfl rfl E

/-- For a strong transformation `η`, the image of the transition of a canonical descent datum,
conjugated by the naturality isomorphisms, is the transition of the canonical descent datum of
the image object. -/
private lemma sectionDescentSectionsLift_natTrans {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    {F G : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}} (η : F.StrongTrans G)
    (M : F.obj ⟨op S⟩)
    {T : Scheme.{u}} {i j : ι} (q : T ⟶ S) (f : T ⟶ U i) (g : T ⟶ U j)
    (hf : f ≫ p i = q) (hg : g ≫ p j = q) :
    (G.map f.op.toLoc).toFunctor.map ((η.naturality (p i).op.toLoc).hom.toNatTrans.app M) ≫
      ((G.toDescentData p).obj ((η.app ⟨op S⟩).toFunctor.obj M)).hom q f g hf hg =
    (Pseudofunctor.StrongTrans.mapPullHom η) (((F.toDescentData p).obj M).hom q f g hf hg) ≫
      (G.map g.op.toLoc).toFunctor.map ((η.naturality (p j).op.toLoc).hom.toNatTrans.app M) :=
  ((η.toDescentDataCompMapDescentDataIso p).hom.app M).comm q f g hf hg

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the section, as a strong transformation, sends the transition of the canonical
descent datum of a pair to that of the underlying marked family. -/
private lemma sectionDescentSectionsLift_projTrans (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (M : (markedCurveSectionData.{u} n).curve.obj ⟨op S⟩)
    {T : Scheme.{u}} {i j : ι} (q : T ⟶ S) (f : T ⟶ U i) (g : T ⟶ U j)
    (hf : f ≫ p i = q) (hg : g ≫ p j = q) :
    (Pseudofunctor.StrongTrans.mapPullHom (markedCurveSectionData n).projection)
        ((((markedCurveSectionData n).curve.toDescentData p).obj M).hom q f g hf hg) =
      (((markedCurveStack n).toDescentData p).obj
        (((markedCurveSectionData n).projection.app ⟨op S⟩).toFunctor.obj M)).hom q f g hf hg := by
  have h := sectionDescentSectionsLift_natTrans p (markedCurveSectionData n).projection M q f g hf hg
  have hn : ∀ {A B : LocallyDiscrete Scheme.{u}ᵒᵖ} (α : A ⟶ B)
      (M : (markedCurveSectionData n).curve.obj A),
      ((markedCurveSectionData n).projection.naturality α).hom.toNatTrans.app M = 𝟙 _ :=
    fun _ _ => rfl
  rw [hn, hn] at h
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have h2 := h.symm
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h2
  exact h2

set_option backward.isDefEq.respectTransparency false in
/-- For the forgetful transformation, whose naturality isomorphisms are identities, the image
of a morphism between pullbacks is its image under the component functor. -/
private lemma sectionDescentSectionsLift_mapPullHomProj (n : ℕ) {X₁ X₂ Y : Scheme.{u}}
    {M₁ : (markedCurveSectionData.{u} n).curve.obj ⟨op X₁⟩}
    {M₂ : (markedCurveSectionData.{u} n).curve.obj ⟨op X₂⟩} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((markedCurveSectionData n).curve.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((markedCurveSectionData n).curve.map f₂.op.toLoc).toFunctor.obj M₂) :
    (Pseudofunctor.StrongTrans.mapPullHom (markedCurveSectionData n).projection) φ =
      ((markedCurveSectionData n).projection.app ⟨op Y⟩).toFunctor.map φ := by
  have hn : ∀ {A B : LocallyDiscrete Scheme.{u}ᵒᵖ} (α : A ⟶ B)
      (M : (markedCurveSectionData n).curve.obj A),
      ((markedCurveSectionData n).projection.naturality α).hom.toNatTrans.app M = 𝟙 _ :=
    fun _ _ => rfl
  have hni : ∀ {A B : LocallyDiscrete Scheme.{u}ᵒᵖ} (α : A ⟶ B)
      (M : (markedCurveSectionData n).curve.obj A),
      ((markedCurveSectionData n).projection.naturality α).inv.toNatTrans.app M = 𝟙 _ :=
    fun _ _ => rfl
  rw [Pseudofunctor.StrongTrans.mapPullHom_def, hni, hn]
  erw [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the section sends the transition of the canonical descent datum of any pair to
that of its underlying marked family. -/
private lemma sectionDescentSectionsLift_objHomProj (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (M : (markedCurveSectionData.{u} n).curve.obj ⟨op S⟩)
    {T : Scheme.{u}} {i j : ι} (q : T ⟶ S) (f : T ⟶ U i) (g : T ⟶ U j)
    (hf : f ≫ p i = q) (hg : g ≫ p j = q) :
    ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor.map
        ((((markedCurveSectionData n).curve.toDescentData p).obj M).hom q f g hf hg) =
      (((markedCurveStack n).toDescentData p).obj
        (((markedCurveSectionData n).projection.app ⟨op S⟩).toFunctor.obj M)).hom q f g hf hg :=
  (sectionDescentSectionsLift_mapPullHomProj n _).symm.trans (sectionDescentSectionsLift_projTrans n p M q f g hf hg)

set_option backward.isDefEq.respectTransparency false in
/-- The lifting statement for the canonical descent datum of an arbitrary pair `M` (in place of
the pair given by a global section), once the transported local sections are the sections of the
restrictions of `M`. Stated for an arbitrary `M` so that Lean's kernel never unfolds a concrete
pair. -/
private lemma sectionDescentSectionsLift_general (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData p)
    (M : (markedCurveSectionData.{u} n).curve.obj ⟨op S⟩)
    (φ : ∀ i, (D.obj i).obj ≅ ((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj
      (((markedCurveSectionData n).projection.app ⟨op S⟩).toFunctor.obj M))
    (hφ : ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : ι⦄
      (f : T ⟶ U i) (g : T ⟶ U j) (hf : f ≫ p i = q) (hg : g ≫ p j = q),
      ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom ≫
          (((markedCurveStack n).toDescentData p).obj (((markedCurveSectionData n).projection.app ⟨op S⟩).toFunctor.obj M)).hom q f g hf hg =
        ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor.map (D.hom q f g hf hg) ≫
          ((markedCurveStack n).map g.op.toLoc).toFunctor.map (φ j).hom)
    (hsec : ∀ i, (MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val =
      ((((markedCurveSectionData.{u} n).curve.toDescentData p).obj M).obj i).val) :
    ∃ ψ : D ≅ ((markedCurveSectionData n).curve.toDescentData p).obj M,
      ∀ i, ((markedCurveSectionData n).projection.app ⟨op (U i)⟩).toFunctor.map
        (ψ.hom.hom i) = (φ i).hom := by
  let B : (markedCurveSectionData n).curve.DescentData p :=
    ((markedCurveSectionData n).curve.toDescentData p).obj M
  have localComponents :
      ∃ e : ∀ i, D.obj i ≅ B.obj i,
        (∀ i, (e i).hom.hom = (φ i).hom) ∧
        ∀ {T : Scheme.{u}} {i : ι} (f : T ⟶ U i),
          (((markedCurveSectionData n).curve.map f.op.toLoc).toFunctor.map (e i).hom).hom =
            ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom := by
    let e (i : ι) : D.obj i ≅ B.obj i := Functor.Elements.isoMk (φ i) (hsec i)
    refine ⟨e, ?_, ?_⟩
    · intro i
      exact congrArg (fun m => m.hom)
        (Functor.Elements.isoMk_hom (F := MarkedCurveSections.sections n (U i))
          (x := D.obj i) (y := B.obj i) (φ i) (hsec i))
    · intro T i f
      show ((MarkedCurveSections.restrictCurve f.op n).map (e i).hom).hom =
        ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom
      rfl
  obtain ⟨e, he, hmap⟩ := localComponents
  have comm ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : ι⦄
      (f : T ⟶ U i) (g : T ⟶ U j) (hf : f ≫ p i = q) (hg : g ≫ p j = q) :
      ((markedCurveSectionData n).curve.map f.op.toLoc).toFunctor.map (e i).hom ≫
          B.hom q f g hf hg =
        D.hom q f g hf hg ≫
          ((markedCurveSectionData n).curve.map g.op.toLoc).toFunctor.map (e j).hom := by
    let l := ((markedCurveSectionData n).curve.map f.op.toLoc).toFunctor.map (e i).hom
    let r := ((markedCurveSectionData n).curve.map g.op.toLoc).toFunctor.map (e j).hom
    let t := D.hom q f g hf hg
    let b := B.hom q f g hf hg
    let P := ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor
    have happ : ∀ {M₁ M₂ : (markedCurveSectionData n).curve.obj ⟨op T⟩} (φ : M₁ ⟶ M₂),
        P.map φ = φ.hom :=
      fun φ => Functor.Elements.π_map (MarkedCurveSections.sections n T) φ
    have hb : P.map b = (((markedCurveStack n).toDescentData p).obj
        (((markedCurveSectionData n).projection.app ⟨op S⟩).toFunctor.obj M)).hom q f g hf hg :=
      sectionDescentSectionsLift_objHomProj n p M q f g hf hg
    have hl : P.map l = ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom :=
      (happ l).trans (hmap f)
    have hr : P.map r = ((markedCurveStack n).map g.op.toLoc).toFunctor.map (φ j).hom :=
      (happ r).trans (hmap g)
    have key : P.map (l ≫ b) = P.map (t ≫ r) :=
      (P.map_comp l b).trans ((congrArg₂ (fun x y => x ≫ y) hl hb).trans
        ((hφ q f g hf hg).trans ((congrArg (fun y => P.map t ≫ y) hr.symm).trans
          (P.map_comp t r).symm)))
    exact Functor.Elements.hom_ext ((happ (l ≫ b)).symm.trans (key.trans (happ (t ≫ r))))
  have assemble {F : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
      {A B : F.DescentData p} (a : ∀ i, A.obj i ≅ B.obj i)
      (P : ∀ i, (A.obj i ⟶ B.obj i) → Prop) (ha : ∀ i, P i (a i).hom)
      (c : ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : ι⦄
        (f : T ⟶ U i) (g : T ⟶ U j) (hf : f ≫ p i = q) (hg : g ≫ p j = q),
        (F.map f.op.toLoc).toFunctor.map (a i).hom ≫ B.hom q f g hf hg =
          A.hom q f g hf hg ≫ (F.map g.op.toLoc).toFunctor.map (a j).hom) :
      ∃ ψ : A ≅ B, ∀ i, P i (ψ.hom.hom i) :=
    ⟨Pseudofunctor.DescentData.isoMk a c, fun i =>
      (Pseudofunctor.DescentData.isoMk_hom_hom a c i).symm ▸ ha i⟩
  obtain ⟨ψ, hψ⟩ := assemble (F := (markedCurveSectionData n).curve) (A := D) (B := B) e
    (fun i f => f.hom = (φ i).hom) he comm
  exact ⟨ψ, fun i => (Functor.Elements.π_map (MarkedCurveSections.sections n (U i))
    (ψ.hom.hom i)).trans (hψ i)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Bridge from an abstract pair `M` with underlying family `X` equal to the projection of `M`:
local-section and conclusion comparisons are heterogeneous equalities so the statement
typechecks before substituting `X`. -/
private lemma sectionDescentSectionsLift_bridge (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData p)
    (M : (markedCurveSectionData.{u} n).curve.obj ⟨op S⟩)
    (X : MarkedCurveSections.Family n S)
    (hX : ((markedCurveSectionData n).projection.app ⟨op S⟩).toFunctor.obj M = X)
    (φ : ∀ i, (D.obj i).obj ≅ ((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj X)
    (hφ : ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : ι⦄
      (f : T ⟶ U i) (g : T ⟶ U j) (hf : f ≫ p i = q) (hg : g ≫ p j = q),
      ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom ≫
          (((markedCurveStack n).toDescentData p).obj X).hom q f g hf hg =
        ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor.map (D.hom q f g hf hg) ≫
          ((markedCurveStack n).map g.op.toLoc).toFunctor.map (φ j).hom)
    (hsec : ∀ i, HEq ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val)
      ((((markedCurveSectionData.{u} n).curve.toDescentData p).obj M).obj i).val) :
    ∃ ψ : D ≅ ((markedCurveSectionData n).curve.toDescentData p).obj M,
      ∀ i, HEq
        (((markedCurveSectionData n).projection.app ⟨op (U i)⟩).toFunctor.map (ψ.hom.hom i))
        (φ i).hom := by
  subst hX
  have hsec' (i : ι) :
      (MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val =
        ((((markedCurveSectionData.{u} n).curve.toDescentData p).obj M).obj i).val :=
    eq_of_heq (hsec i)
  obtain ⟨ψ, hψ⟩ := sectionDescentSectionsLift_general n p D M φ hφ hsec'
  exact ⟨ψ, fun i => heq_of_eq (hψ i)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compatible identifications of the local marked families lift to an isomorphism of
descent data when a specified global section induces the transported local sections. -/
@[blueprint "section_descent_sections_lift"]
theorem sectionDescentSections_lift (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData p)
    (X : MarkedCurveSections.Family n S)
    (φ : ∀ i, (D.obj i).obj ≅ ((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj X)
    (hφ : ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : ι⦄
      (f : T ⟶ U i) (g : T ⟶ U j) (hf : f ≫ p i = q) (hg : g ≫ p j = q),
      ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom ≫
          (((markedCurveStack n).toDescentData p).obj X).hom q f g hf hg =
        ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor.map (D.hom q f g hf hg) ≫
          ((markedCurveStack n).map g.op.toLoc).toFunctor.map (φ j).hom)
    (s : SplitEpi (MarkedCurveSections.familyOf X).space.hom)
    (hs : ∀ i, yoneda.map (p i) ≫ s.section_.hom =
      ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val).section_.hom ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i))) :
    ∃ ψ : D ≅ ((markedCurveSectionData n).curve.toDescentData p).obj ⟨s⟩,
      ∀ i, ((markedCurveSectionData n).projection.app ⟨op (U i)⟩).toFunctor.map
        (ψ.hom.hom i) = (φ i).hom := by
  obtain ⟨ψ, hψ⟩ := sectionDescentSectionsLift_bridge n p D ⟨s⟩ X rfl φ hφ
    (fun i => heq_of_eq (sectionDescentSectionsLift_localSectionEq n p D X φ s hs i))
  exact ⟨ψ, fun i => eq_of_heq (hψ i)⟩

end HodgeAtoms.Stack
