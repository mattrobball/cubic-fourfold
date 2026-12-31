module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.torsor_equivariant_iso
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_evaluation_translation
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
lemma equivariantRankLocus_rankPred_iso {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    {U : Over B} {x x' : F.stack.val.obj ⟨op U⟩} (e : x ≅ x') :
    (∀ t : U.left, ((stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
        ⟨U.left, SliceExtension.mk U.hom x⟩).rank t = s) ↔
    (∀ t : U.left, ((stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
        ⟨U.left, SliceExtension.mk U.hom x'⟩).rank t = s) := by
  let NF := stackFiniteLocallyFree_pullback
    (stackActionQuotientAtlasMap G.val F.stack F.action).left N
  let φ : (⟨U.left, SliceExtension.mk U.hom x⟩ : Pseudofunctor.CoGrothendieck
      F.toStackOver.X.toSchPseudofunctor) ⟶ ⟨U.left, SliceExtension.mk U.hom x'⟩ :=
    by
      refine ⟨𝟙 U.left, ⟨?_, ?_⟩⟩
      · refine ⟨𝟙 U, ?_⟩
        exact e.hom ≫ (Cat.Hom.toNatIso (F.stack.val.mapId ⟨op U⟩)).inv.app x' ≫
          (F.stack.val.map (𝟙 U).op.toLoc).toFunctor.map
            ((Cat.Hom.toNatIso (F.stack.val.mapId ⟨op U⟩)).inv.app x')
      · refine @IsHomLift.of_fac _ _ _ _ (totalProj F.stack.val) _ _ _ _ _ _ (rfl) (rfl) ?_
        with_unfolding_all rfl
  constructor <;> intro h t
  · rw [← h t]
    exact (stackFiniteLocallyFree_rank_hom NF φ t).symm
  · rw [← h t]
    exact stackFiniteLocallyFree_rank_hom NF φ t


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
lemma equivariantRankLocus_rankPred_pull {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    {U V : Over B} (f : V ⟶ U) (x : F.stack.val.obj ⟨op U⟩)
    (hx : ∀ t : U.left, ((stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
        ⟨U.left, SliceExtension.mk U.hom x⟩).rank t = s) :
    ∀ t : V.left, ((stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
        ⟨V.left, SliceExtension.mk V.hom ((F.stack.val.map ⟨f.op⟩).toFunctor.obj x)⟩).rank t = s := by
  rcases U with ⟨Ul, ⟨⟩, Uh⟩
  rcases V with ⟨Vl, ⟨⟩, Vh⟩
  rcases f with ⟨fl, fr, fw⟩
  dsimp only at fl fw
  obtain rfl : Vh = fl ≫ Uh := by simpa using fw.symm
  intro t
  let NF := stackFiniteLocallyFree_pullback
    (stackActionQuotientAtlasMap G.val F.stack F.action).left N
  let φ :=
    Pseudofunctor.CoGrothendieck.cartesianLift (F := F.toStackOver.X.toSchPseudofunctor)
      (SliceExtension.mk Uh x) fl
  exact (stackFiniteLocallyFree_rank_hom NF φ t).trans (hx (fl t))


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
lemma equivariantRankLocus_rankPred_act {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) (g : (yonedaGrp.obj G.val).obj (op U))
    (x : F.stack.val.obj ⟨op U⟩) :
      let a : Grothendieck (deloopedPresheaf (yonedaGrp.obj G.val)) :=
        (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op U)
      let eqU : F.action.action.obj ⟨a⟩ = F.stack.val.obj ⟨op U⟩ :=
        congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩)
          F.action.restrict
      let gx : F.stack.val.obj ⟨op U⟩ :=
        let k := (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op U)
        let a : k ⟶ k := ⟨𝟙 (op U), g⟩
        (eqToHom eqU).toFunctor.obj ((F.action.action.map a.toLoc).toFunctor.obj
          ((eqToHom eqU.symm).toFunctor.obj x))
    let atlasF := (stackActionQuotientAtlasMap G.val F.stack F.action).left
    let NF := stackFiniteLocallyFree_pullback atlasF N
    (∀ t : U.left, (NF.pullback ⟨U.left, SliceExtension.mk U.hom x⟩).rank t = s) →
    (∀ t : U.left, (NF.pullback ⟨U.left, SliceExtension.mk U.hom gx⟩).rank t = s) := by
    intro a eqU gx atlasF NF hx t
    -- Both x and gx map to isomorphic objects in [F/G](U) via the same torsor shifted by g
    let P_F := stackActionQuotientSlicePresentation G.val F.stack F.action
    let j_F := (stackActionQuotient_unit_marked_exists G.val F.stack F.action).choose
    have hj_F := (stackActionQuotient_unit_marked_exists G.val F.stack F.action).choose_spec.1
    obtain ⟨s₁, hs₁, ⟨he₁⟩⟩ := hj_F U x
    obtain ⟨s₂, hs₂, ⟨he₂⟩⟩ := hj_F U gx
    let y₁ := P_F.2.val.functor.obj ⟨U, (j_F.app ⟨op U⟩).toFunctor.obj x⟩
    let y₂ := P_F.2.val.functor.obj ⟨U, (j_F.app ⟨op U⟩).toFunctor.obj gx⟩
    have hU₁ : y₁.base.base = U := CategoryTheory.Functor.congr_obj P_F.2.property _
    have hU₂ : y₂.base.base = U := CategoryTheory.Functor.congr_obj P_F.2.property _
    let s₁g : y₁.base.base ⟶ y₁.base.fiber.E :=
      letI := y₁.base.fiber.act
      CartesianMonoidalCategory.lift (eqToHom hU₁ ≫ g) s₁ ≫ γ[G.val.X, y₁.base.fiber.E]
    have hs₁g : s₁g ≫ y₁.base.fiber.π = 𝟙 y₁.base.base := by
      letI := y₁.base.fiber.act
      letI := y₁.base.fiber.isTorsor
      rw [Category.assoc, IsFppfGTorsor.actOver, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, hs₁]
    have he₁g : (eqToHom (congrArg (fun V => F.stack.val.obj ⟨op V⟩) hU₁)).toFunctor.obj
        (coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y₁.base)
          y₁.base.base s₁g y₁.fiber) ≅ gx := by
      have hGen : ∀ (V : Over B) (hV : V = U)
          (f : (quotientSlice G.val.X (Over.mk (𝟙 B))).obj ⟨op V⟩)
          (o : CoherentEquivariantMaps G.val F.action
            ((torsorTotalSpace G.val).obj (⟨V, f⟩ :
              Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B))))))
          (s0 : V ⟶ f.E)
          (he0 : (eqToHom (congrArg (fun W => F.stack.val.obj ⟨op W⟩) hV)).toFunctor.obj
            (coherentEquivariantMap_at G.val F.action
              ((torsorTotalSpace G.val).obj (⟨V, f⟩ :
                Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B)))))
              V s0 o) ≅ x),
          letI := f.act
          let s0g : V ⟶ f.E := CartesianMonoidalCategory.lift (eqToHom hV ≫ g) s0 ≫ γ[G.val.X, f.E]
          (eqToHom (congrArg (fun W => F.stack.val.obj ⟨op W⟩) hV)).toFunctor.obj
            (coherentEquivariantMap_at G.val F.action
              ((torsorTotalSpace G.val).obj (⟨V, f⟩ :
                Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B)))))
              V s0g o) ≅ gx := by
        rintro V rfl f o s0 he0
        letI := f.act
        let g' : V ⟶ G.val.X := g
        let s0g : V ⟶ f.E := CartesianMonoidalCategory.lift (𝟙 V ≫ g') s0 ≫ γ[G.val.X, f.E]
        have hs0g : s0g = g' • s0 := by
          change CartesianMonoidalCategory.lift (𝟙 V ≫ g') s0 ≫ γ[G.val.X, f.E] =
            CartesianMonoidalCategory.lift g' s0 ≫ γ[G.val.X, f.E]
          rw [Category.id_comp]
        let tr := coherentEquivariantEvaluationTranslation G.val F.action
          ((torsorTotalSpace G.val).obj (⟨V, f⟩ :
            Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B))))) V g' s0 o
        let k := (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op V)
        let ag : k ⟶ k := ⟨𝟙 (op V), g⟩
        let actF := (eqToHom eqU.symm).toFunctor ⋙
          (F.action.action.map ag.toLoc).toFunctor ⋙ (eqToHom eqU).toFunctor
        exact eqToIso (congrArg (fun s' => coherentEquivariantMap_at G.val F.action
          ((torsorTotalSpace G.val).obj (⟨V, f⟩ :
            Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B))))) V s' o) hs0g) ≪≫
          tr.symm ≪≫ actF.mapIso he0
      exact hGen y₁.base.base hU₁ y₁.base.fiber y₁.fiber s₁ he₁
    have hIsoTot : Nonempty (y₁ ≅ y₂) :=
      equivariantRankLocus_rankPred_act_isoTot F U gx y₁.base.base y₂.base.base y₁.base.fiber
        y₂.base.fiber y₁.fiber y₂.fiber hU₁ hU₂ s₁g hs₁g s₂ hs₂ he₁g he₂
    obtain ⟨eTot⟩ := hIsoTot
    have hP_F := stackActionQuotient_isStack G.val F.stack F.action P_F.1 P_F.2.val P_F.2.property
    obtain ⟨eAtlas, _⟩ := (StackOver.ofSlice_map_exists F.stack.property.1 hP_F.1 F.stack.property.2
      hP_F.2 j_F).choose_spec
    let eSlice : (sliceExtensionTotalComparison P_F.1).obj
        ((Pseudofunctor.CoGrothendieck.map atlasF).obj ⟨U.left, SliceExtension.mk U.hom x⟩) ≅
        (sliceExtensionTotalComparison P_F.1).obj
        ((Pseudofunctor.CoGrothendieck.map atlasF).obj ⟨U.left, SliceExtension.mk U.hom gx⟩) :=
      eAtlas.app ⟨U.left, SliceExtension.mk U.hom x⟩ ≪≫
      P_F.2.val.unitIso.app _ ≪≫
      P_F.2.val.inverse.mapIso eTot ≪≫
      (P_F.2.val.unitIso.app _).symm ≪≫
      (eAtlas.app ⟨U.left, SliceExtension.mk U.hom gx⟩).symm
    haveI := sliceExtensionTotalComparison_isEquivalence P_F.1
    let eObj := (Functor.FullyFaithful.ofFullyFaithful
      (sliceExtensionTotalComparison P_F.1)).preimageIso eSlice
    exact (stackFiniteLocallyFree_rank_hom N eObj.inv t).trans (hx (eObj.inv.base t))

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
/-- The rank predicate `rank = s` on objects of `F.stack` over `U`. -/
def equivariantRankLocus_rankPred {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) : ObjectProperty (F.stack.val.obj ⟨op U⟩) :=
  let atlasF := (stackActionQuotientAtlasMap G.val F.stack F.action).left
  let NF := stackFiniteLocallyFree_pullback atlasF N
  fun x => ∀ t : U.left, (NF.pullback ⟨U.left, SliceExtension.mk U.hom x⟩).rank t = s

/-- The rank predicate transported to the fibres of the coherent action pseudofunctor. -/
def equivariantRankLocus_actPred {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (a : Grothendieck (deloopedPresheaf (yonedaGrp.obj G.val))) :
    ObjectProperty (F.action.action.obj ⟨a⟩) := fun x =>
  have ha : a = (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj a.base := by
    cases a with | mk base fiber => cases fiber; rfl
  have eqA : F.action.action.obj ⟨a⟩ = F.stack.val.obj ⟨a.base⟩ :=
    (congrArg (fun b => F.action.action.obj ⟨b⟩) ha).trans
      (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨a.base⟩)
        F.action.restrict)
  equivariantRankLocus_rankPred F N s a.base.unop ((eqToHom eqA).toFunctor.obj x)

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
lemma equivariantRankLocus_actPred_closed {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    {a b : Grothendieck (deloopedPresheaf (yonedaGrp.obj G.val))}
    (φ : a ⟶ b) (x : F.action.action.obj ⟨a⟩) :
    equivariantRankLocus_actPred F N s a x →
      equivariantRankLocus_actPred F N s b ((F.action.action.map ⟨φ⟩).toFunctor.obj x) := by
  rcases a with ⟨⟨aU⟩, ⟨⟩⟩
  rcases b with ⟨⟨bU⟩, ⟨⟩⟩
  intro hx
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let kA := (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op aU)
  let kB := (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op bU)
  let φ₁ : kA ⟶ kB := (yonedaGrp.obj G.val).singleObjSection.toFunctor.map φ.base
  let φ₂ : kB ⟶ kB := ⟨𝟙 (op bU), φ.fiber⟩
  have hfac : φ = φ₁ ≫ φ₂ := by
    apply Grothendieck.ext
    · dsimp [φ₁, φ₂]
      simp only [Category.id_comp, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).symm
    · exact (Category.comp_id _).symm
  have h1 : equivariantRankLocus_rankPred F N s bU
      ((F.stack.val.map ⟨φ.base⟩).toFunctor.obj
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op aU⟩)
          F.action.restrict)).toFunctor.obj x)) :=
    equivariantRankLocus_rankPred_pull F N s φ.base.unop _ hx
  have h2 := equivariantRankLocus_rankPred_act F N s bU φ.fiber _ h1
  have hPullEq :
      (eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op bU⟩)
        F.action.restrict).symm).toFunctor.obj
        ((F.stack.val.map ⟨φ.base⟩).toFunctor.obj
          ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op aU⟩)
            F.action.restrict)).toFunctor.obj x)) =
      (F.action.action.map ⟨φ₁⟩).toFunctor.obj x := by
    have hGen : ∀ (H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (hH : J.comp F.action.action = H),
        (eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op bU⟩)
          hH).symm).toFunctor.obj
          ((H.map ⟨φ.base⟩).toFunctor.obj
            ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op aU⟩)
              hH)).toFunctor.obj x)) =
        (F.action.action.map ⟨φ₁⟩).toFunctor.obj x := by
      rintro H rfl
      rfl
    exact hGen F.stack.val F.action.restrict
  have h2' : equivariantRankLocus_rankPred F N s bU
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op bU⟩)
        F.action.restrict)).toFunctor.obj
        ((F.action.action.map ⟨φ₂⟩).toFunctor.obj
          ((F.action.action.map ⟨φ₁⟩).toFunctor.obj x))) :=
    (congrArg (fun z => equivariantRankLocus_rankPred F N s bU
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op bU⟩)
        F.action.restrict)).toFunctor.obj
        ((F.action.action.map ⟨φ₂⟩).toFunctor.obj z))) hPullEq).mp h2
  let eMC := F.action.action.mapComp ⟨φ₁⟩ ⟨φ₂⟩
  have eComp : (F.action.action.map ⟨φ⟩).toFunctor.obj x ≅
      (F.action.action.map ⟨φ₂⟩).toFunctor.obj ((F.action.action.map ⟨φ₁⟩).toFunctor.obj x) :=
    eqToIso (congrArg (fun ψ => (F.action.action.map ⟨ψ⟩).toFunctor.obj x) hfac) ≪≫
      ⟨eMC.hom.toNatTrans.app x, eMC.inv.toNatTrans.app x,
        congrArg (fun t => t.toNatTrans.app x) eMC.hom_inv_id,
        congrArg (fun t => t.toNatTrans.app x) eMC.inv_hom_id⟩
  let eqB := congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op bU⟩)
    F.action.restrict
  exact (equivariantRankLocus_rankPred_iso F N s ((eqToHom eqB).toFunctor.mapIso eComp)).mpr h2'

/-- The object property of `F.action.action` given by the rank predicate. -/
def equivariantRankLocus_actObjectProperty {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    F.action.action.ObjectProperty :=
  ⟨fun a => equivariantRankLocus_actPred F N s a.as⟩

instance equivariantRankLocus_actObjectProperty_closed {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    (equivariantRankLocus_actObjectProperty F N s).IsClosedUnderMapObj :=
  ⟨fun hM f => equivariantRankLocus_actPred_closed F N s f.as _ hM⟩

lemma equivariantRankLocus_exists_hLGrp
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    let L_act := (equivariantRankLocus_actObjectProperty F N s).fullsubcategory
    let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
    let L_val := J.comp L_act
    ∀ U : (Over B)ᵒᵖ, IsGroupoid (L_val.obj ⟨U⟩) := fun U => by
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  haveI := isGroupoid_coherentAction_obj G.val F.stack.property.1 F.action (J.obj ⟨U⟩).as
  change IsGroupoid ((equivariantRankLocus_actObjectProperty F N s).prop (J.obj ⟨U⟩)).FullSubcategory
  infer_instance

private lemma equivariantRankLocus_exists_hFull
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) (R : Sieve U) (hR : R ∈ (Scheme.fppfTopology.over B) U) :
    let L_act := (equivariantRankLocus_actObjectProperty F N s).fullsubcategory
    let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
    let L_val := J.comp L_act
    (L_val.toDescentData (fun (f : R.arrows.category) => f.obj.hom)).Full := by
  let P := equivariantRankLocus_actObjectProperty F N s
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let L_val := J.comp P.fullsubcategory
  let tau : L_val ⟶ F.stack.val := F.action.restrict ▸ J.whiskerLeft P.ι
  have hTau : ∀ V : Over B, (tau.app (.mk (op V))).toFunctor.FullyFaithful := by
    have hAux : ∀ (H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (hH : J.comp F.action.action = H) (V : Over B),
        (((hH ▸ J.whiskerLeft P.ι : L_val ⟶ H).app (.mk (op V))).toFunctor).FullyFaithful := by
      rintro H rfl V
      haveI : ((J.whiskerLeft P.ι).app (.mk (op V))).toFunctor.Full :=
        inferInstanceAs (P.prop (J.obj ⟨op V⟩)).ι.Full
      haveI : ((J.whiskerLeft P.ι).app (.mk (op V))).toFunctor.Faithful :=
        inferInstanceAs (P.prop (J.obj ⟨op V⟩)).ι.Faithful
      exact Functor.FullyFaithful.ofFullyFaithful _
    exact hAux F.stack.val F.action.restrict
  haveI : F.stack.val.IsStack (Scheme.fppfTopology.over B) := F.stack.property.2
  haveI := (F.stack.val.isStackFor' R hR).isEquivalence
  have hG := Functor.FullyFaithful.ofFullyFaithful
    (F.stack.val.toDescentData (fun (f : R.arrows.category) => f.obj.hom))
  exact (Pseudofunctor.StrongTrans.fullyFaithfulToDescentData tau _ hTau hG).full

private lemma equivariantRankLocus_exists_hFaith
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) (R : Sieve U) (hR : R ∈ (Scheme.fppfTopology.over B) U) :
    let L_act := (equivariantRankLocus_actObjectProperty F N s).fullsubcategory
    let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
    let L_val := J.comp L_act
    (L_val.toDescentData (fun (f : R.arrows.category) => f.obj.hom)).Faithful := by
  let P := equivariantRankLocus_actObjectProperty F N s
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let L_val := J.comp P.fullsubcategory
  let tau : L_val ⟶ F.stack.val := F.action.restrict ▸ J.whiskerLeft P.ι
  have hTau : ∀ V : Over B, (tau.app (.mk (op V))).toFunctor.FullyFaithful := by
    have hAux : ∀ (H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (hH : J.comp F.action.action = H) (V : Over B),
        (((hH ▸ J.whiskerLeft P.ι : L_val ⟶ H).app (.mk (op V))).toFunctor).FullyFaithful := by
      rintro H rfl V
      haveI : ((J.whiskerLeft P.ι).app (.mk (op V))).toFunctor.Full :=
        inferInstanceAs (P.prop (J.obj ⟨op V⟩)).ι.Full
      haveI : ((J.whiskerLeft P.ι).app (.mk (op V))).toFunctor.Faithful :=
        inferInstanceAs (P.prop (J.obj ⟨op V⟩)).ι.Faithful
      exact Functor.FullyFaithful.ofFullyFaithful _
    exact hAux F.stack.val F.action.restrict
  haveI : F.stack.val.IsStack (Scheme.fppfTopology.over B) := F.stack.property.2
  haveI := (F.stack.val.isStackFor' R hR).isEquivalence
  have hG := Functor.FullyFaithful.ofFullyFaithful
    (F.stack.val.toDescentData (fun (f : R.arrows.category) => f.obj.hom))
  exact (Pseudofunctor.StrongTrans.fullyFaithfulToDescentData tau _ hTau hG).faithful

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
private lemma equivariantRankLocus_exists_hEss
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) (R : Sieve U) (hR : R ∈ (Scheme.fppfTopology.over B) U) :
    let L_act := (equivariantRankLocus_actObjectProperty F N s).fullsubcategory
    let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
    let L_val := J.comp L_act
    (L_val.toDescentData (fun (f : R.arrows.category) => f.obj.hom)).EssSurj := by
  let P := equivariantRankLocus_actObjectProperty F N s
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let L_val := J.comp P.fullsubcategory
  let tau : L_val ⟶ F.stack.val := F.action.restrict ▸ J.whiskerLeft P.ι
  have hTau : ∀ V : Over B, (tau.app (.mk (op V))).toFunctor.FullyFaithful := by
    have hAux : ∀ (H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (hH : J.comp F.action.action = H) (V : Over B),
        (((hH ▸ J.whiskerLeft P.ι : L_val ⟶ H).app (.mk (op V))).toFunctor).FullyFaithful := by
      rintro H rfl V
      haveI : ((J.whiskerLeft P.ι).app (.mk (op V))).toFunctor.Full :=
        inferInstanceAs (P.prop (J.obj ⟨op V⟩)).ι.Full
      haveI : ((J.whiskerLeft P.ι).app (.mk (op V))).toFunctor.Faithful :=
        inferInstanceAs (P.prop (J.obj ⟨op V⟩)).ι.Faithful
      exact Functor.FullyFaithful.ofFullyFaithful _
    exact hAux F.stack.val F.action.restrict
  have hTauApp : ∀ (V : Over B) (z : L_val.obj ⟨op V⟩),
      equivariantRankLocus_rankPred F N s V ((tau.app ⟨op V⟩).toFunctor.obj z) := by
    have hAux : ∀ (H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (hH : J.comp F.action.action = H) (V : Over B) (z : L_val.obj ⟨op V⟩),
        equivariantRankLocus_rankPred F N s V
          ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op V⟩)
            (hH.symm.trans F.action.restrict))).toFunctor.obj
            (((hH ▸ J.whiskerLeft P.ι : L_val ⟶ H).app ⟨op V⟩).toFunctor.obj z)) := by
      rintro H rfl V z
      exact z.property
    intro V z
    simpa using hAux F.stack.val F.action.restrict V z
  haveI : F.stack.val.IsStack (Scheme.fppfTopology.over B) := F.stack.property.2
  haveI := (F.stack.val.isStackFor' R hR).isEquivalence
  refine ⟨fun D => ?_⟩
  let DF := (tau.mapDescentData (fun (f : R.arrows.category) => f.obj.hom)).obj D
  let x₀ := (F.stack.val.toDescentData (fun (f : R.arrows.category) => f.obj.hom)).objPreimage DF
  let eF : (F.stack.val.toDescentData (fun (f : R.arrows.category) => f.obj.hom)).obj x₀ ≅ DF :=
    (F.stack.val.toDescentData (fun (f : R.arrows.category) => f.obj.hom)).objObjPreimageIso DF
  have hx₀ : equivariantRankLocus_rankPred F N s U x₀ := by
    intro t
    have hle : Scheme.fppfTopology.{u} ≤ Scheme.jointlySurjectiveTopology := by
      rw [Scheme.jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology]
      change Scheme.fppfPrecoverage.toGrothendieck ≤
        Scheme.jointlySurjectivePrecoverage.toPretopology.toGrothendieck
      rw [Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck]
      exact Precoverage.toGrothendieck_mono
        (show Scheme.fppfPrecoverage ≤ Scheme.jointlySurjectivePrecoverage from inf_le_left)
    have hRbase : Sieve.functorPushforward (Over.forget B) R ∈ Scheme.fppfTopology U.left := hR
    have hcover := Scheme.mem_jointlySurjectiveTopology_iff_jointlySurjectivePretopology.mp
      (hle _ hRbase)
    obtain ⟨V₀, g₀, hg₀, v₀, hv₀⟩ := hcover t
    obtain ⟨V, f, u, hfR, hu⟩ := hg₀
    let i : R.arrows.category := ⟨Over.mk f, hfR⟩
    let v : V.left := u v₀
    have hv : f.left v = t := by
      rw [hu] at hv₀
      exact hv₀
    have hrank_i : equivariantRankLocus_rankPred F N s V (DF.obj i) := hTauApp V (D.obj i)
    have eFi : ((F.stack.val.map ⟨f.op⟩).toFunctor.obj x₀) ≅ DF.obj i :=
      ⟨eF.hom.hom i, eF.inv.hom i,
        congrArg (fun ψ => ψ.hom i) eF.hom_inv_id,
        congrArg (fun ψ => ψ.hom i) eF.inv_hom_id⟩
    have hrank_pull : equivariantRankLocus_rankPred F N s V
        ((F.stack.val.map ⟨f.op⟩).toFunctor.obj x₀) :=
      (equivariantRankLocus_rankPred_iso F N s eFi).mpr hrank_i
    rw [← hv]
    have hpull_eq : ∀ (U' V' : Over B) (f' : V' ⟶ U') (y : F.stack.val.obj ⟨op U'⟩) (w : V'.left),
        ((stackFiniteLocallyFree_pullback
          (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
          ⟨V'.left, SliceExtension.mk V'.hom ((F.stack.val.map ⟨f'.op⟩).toFunctor.obj y)⟩).rank w =
        ((stackFiniteLocallyFree_pullback
          (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
          ⟨U'.left, SliceExtension.mk U'.hom y⟩).rank (f'.left w) := by
      intro U' V' f' y w
      rcases U' with ⟨Ul, ⟨⟩, Uh⟩
      rcases V' with ⟨Vl, ⟨⟩, Vh⟩
      rcases f' with ⟨fl, fr, fw⟩
      dsimp only at fl fw
      obtain rfl : Vh = fl ≫ Uh := by simpa using fw.symm
      let NF := stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G.val F.stack F.action).left N
      let φ :=
        Pseudofunctor.CoGrothendieck.cartesianLift (F := F.toStackOver.X.toSchPseudofunctor)
          (SliceExtension.mk Uh y) fl
      exact stackFiniteLocallyFree_rank_hom NF φ w
    rw [← hpull_eq U V f x₀ v]
    exact hrank_pull v
  have hLift : ∃ xL : L_val.obj ⟨op U⟩, Nonempty ((tau.app ⟨op U⟩).toFunctor.obj xL ≅ x₀) := by
    have hAux : ∀ (H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (hH : J.comp F.action.action = H)
        (y : H.obj ⟨op U⟩),
        equivariantRankLocus_rankPred F N s U
          ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩)
            (hH.symm.trans F.action.restrict))).toFunctor.obj y) →
        ∃ xL : L_val.obj ⟨op U⟩,
          Nonempty ((((hH ▸ J.whiskerLeft P.ι : L_val ⟶ H).app ⟨op U⟩).toFunctor.obj xL) ≅ y) := by
      rintro H rfl y hy
      exact ⟨⟨y, hy⟩, ⟨Iso.refl _⟩⟩
    exact hAux F.stack.val F.action.restrict x₀ (by simpa using hx₀)
  obtain ⟨xL, ⟨eL⟩⟩ := hLift
  refine ⟨xL, ⟨(tau.fullyFaithfulMapDescentData _ hTau).preimageIso ?_⟩⟩
  exact (tau.toDescentDataCompMapDescentDataIso _).app xL ≪≫
    (F.stack.val.toDescentData _).mapIso eL ≪≫ eF

lemma equivariantRankLocus_exists_hLStack
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    let L_act := (equivariantRankLocus_actObjectProperty F N s).fullsubcategory
    let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
    let L_val := J.comp L_act
    L_val.IsStack (Scheme.fppfTopology.over B) := by
  refine Pseudofunctor.IsStack.of_isStackFor (fun U R hR => ?_)
  rw [Pseudofunctor.isStackFor_iff]
  haveI := equivariantRankLocus_exists_hFull F N s U R hR
  haveI := equivariantRankLocus_exists_hFaith F N s U R hR
  haveI := equivariantRankLocus_exists_hEss F N s U R hR
  exact { }



open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
lemma equivariantRankLocus_rankPred_iff {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) (x : F.stack.val.obj ⟨op U⟩) :
    equivariantRankLocus_rankPred F N s U x ↔
      ∀ t : U.left, ((stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
        ⟨U.left, SliceExtension.mk U.hom x⟩).rank t = s := Iff.rfl

lemma equivariantRankLocus_actObjectProperty_prop_singleObj_iff {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B)
    (x : F.action.action.obj ⟨(yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op U)⟩) :
    (equivariantRankLocus_actObjectProperty F N s).prop
        ((yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor.obj ⟨op U⟩) x ↔
      equivariantRankLocus_rankPred F N s U
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩)
          F.action.restrict)).toFunctor.obj x) := Iff.rfl

end HodgeAtoms.Stack
