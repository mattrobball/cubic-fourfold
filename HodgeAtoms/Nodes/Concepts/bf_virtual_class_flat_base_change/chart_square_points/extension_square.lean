module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.pasting_coherence
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_ambient_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option backward.isDefEq.respectTransparency false in
/-- Extend a local lift to a chart square and compare its point with the projected lift. -/
theorem exists_chartSquare_of_extension (e : g ≫ p ≅ p' ≫ i)
    (W : RelativeConeEmbeddingChart p)
    {P₁ D : Scheme.{0}} (r : P₁ ⟶ W.P) (uP : D ⟶ P₁) (uU : D ⟶ W.U)
    (hpb : IsPullback uP uU r W.i)
    (aP : (schemeStack P₁).toSchPseudofunctor ⟶ twoFiberProduct.{1, 0} W.toTarget i)
    (ef : aP ≫ twoFiberProduct.fst.{1, 0} W.toTarget i ≅ HodgeAtoms.schemeStackMap r)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth)
      (aP ≫ twoFiberProduct.snd.{1, 0} W.toTarget i))
    {V V₀ Q T : Scheme.{0}} (h : V ⟶ D)
    (v : (schemeStack V).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (a : V₀ ⟶ V) (j : V₀ ⟶ Q) (r' : Q ⟶ P₁)
    [IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion j] [Etale r']
    (ambient : MorphismProperty Scheme.{0}) (hr : ambient (r' ≫ r))
    (hp : IsPullback j (a ≫ h) r' uP) (c : T ⟶ V₀) :
    let U : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap uU
    let R : (schemeStack P₁).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap r
    let I : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap W.i
    let P : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack P₁).toSchPseudofunctor := HodgeAtoms.schemeStackMap uP
    let s : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
    let t : (schemeStack W.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := W.toTarget
    let t₁ : (schemeStack P₁).toSchPseudofunctor ⟶ S'.toSchPseudofunctor := aP ≫ twoFiberProduct.snd.{1, 0} t i
    let O : I ≫ t ≅ s ≫ p :=
      Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) t ≪≫ W.overTarget
    let C₂ : t₁ ≫ i ≅ R ≫ t :=
      (chartSquareIso t i aP).symm ≪≫ Bicategory.whiskerRightIso ef t
    let H : P ≫ R ≅ U ≫ I :=
      eqToIso (schemeStackMap_comp_eq uP r).symm ≪≫
        eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.w) ≪≫
        eqToIso (schemeStackMap_comp_eq uU W.i)
    let ψ : (U ≫ s) ≫ p ≅ (P ≫ t₁) ≫ i :=
      α_ U s p ≪≫ Bicategory.whiskerLeftIso U O.symm ≪≫ (α_ U I t).symm ≪≫
        Bicategory.whiskerRightIso H.symm t ≪≫ α_ P R t ≪≫ Bicategory.whiskerLeftIso P C₂.symm ≪≫
        (α_ P t₁ i).symm
    let L := twoFiberProduct.lift.{1, 0} p i g p' e
    let A := twoFiberProduct.lift.{1, 0} p i (U ≫ s) (P ≫ t₁) ψ
    let project := fun (z : (twoFiberProduct.{1, 0} L A).CoGrothendieck) =>
      (⟨z.base, ⟨z.fiber.fst, (U.app ⟨op z.base⟩).toFunctor.obj z.fiber.snd,
        ((twoFiberProduct.fst.{1, 0} p i).app ⟨op z.base⟩).toFunctor.mapIso z.fiber.iso⟩⟩ :
          (twoFiberProduct.{1, 0} g s).CoGrothendieck)
    ∀ cV : v ≫ L ≅ HodgeAtoms.schemeStackMap h ≫ A,
      let N := twoFiberProduct.lift.{1, 0} L A v (HodgeAtoms.schemeStackMap h) cV
      ∃ (W' : RelativeConeEmbeddingChart p') (sq : RelativeChartSquare (g := g) (i := i) e W W' (fun d => ambient d)),
        Nonempty (project ⟨T, (N.app ⟨op T⟩).toFunctor.obj (schemePt (c ≫ a))⟩ ⟶
          ⟨W'.U, ((twoFiberProduct.lift.{1, 0} g W.toSource W'.toSource
            (HodgeAtoms.schemeStackMap sq.h) sq.c₁).app ⟨op W'.U⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 W'.U)))⟩) := by
  intro U R I P s t t₁ O C₂ H ψ L A project cV N
  let F := twoFiberProduct.fst.{1, 0} p i
  let G := twoFiberProduct.snd.{1, 0} p i
  let l₁ := twoFiberProduct.liftCompFst.{1, 0} p i g p' e
  let l₂ := twoFiberProduct.liftCompSnd.{1, 0} p i g p' e
  let m₁ := twoFiberProduct.liftCompFst.{1, 0} p i (U ≫ s) (P ≫ t₁) ψ
  let m₂ := twoFiberProduct.liftCompSnd.{1, 0} p i (U ≫ s) (P ≫ t₁) ψ
  let B : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := HodgeAtoms.schemeStackMap a
  let J : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor := HodgeAtoms.schemeStackMap j
  let K : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack D).toSchPseudofunctor := HodgeAtoms.schemeStackMap h
  let R' : (schemeStack Q).toSchPseudofunctor ⟶ (schemeStack P₁).toSchPseudofunctor := HodgeAtoms.schemeStackMap r'
  let b := (a ≫ h) ≫ uU
  let d := r' ≫ r
  let M : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap b
  let D' : (schemeStack Q).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap d
  have pb : IsPullback j b d W.i := hp.paste_vert hpb
  let hH : B ≫ (K ≫ U) ≅ M :=
    (α_ B K U).symm ≪≫ Bicategory.whiskerRightIso (eqToIso (schemeStackMap_comp_eq a h).symm) U ≪≫
      eqToIso (schemeStackMap_comp_eq (a ≫ h) uU).symm
  let hR : R' ≫ R ≅ D' := eqToIso (schemeStackMap_comp_eq r' r).symm
  let hJ : J ≫ R' ≅ B ≫ (K ≫ P) :=
    eqToIso (schemeStackMap_comp_eq j r').symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap hp.w) ≪≫
      eqToIso (schemeStackMap_comp_eq (a ≫ h) uP) ≪≫
      Bicategory.whiskerRightIso (eqToIso (schemeStackMap_comp_eq a h)) P ≪≫ α_ B K P
  let hC : J ≫ D' ≅ M ≫ I :=
    eqToIso (schemeStackMap_comp_eq j d).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap pb.w) ≪≫
      eqToIso (schemeStackMap_comp_eq b W.i)
  let c₁V : v ≫ g ≅ K ≫ (U ≫ s) :=
    Bicategory.whiskerLeftIso v l₁.symm ≪≫ (α_ v L F).symm ≪≫ Bicategory.whiskerRightIso cV F ≪≫
      α_ K A F ≪≫ Bicategory.whiskerLeftIso K m₁
  let overV : K ≫ (P ≫ t₁) ≅ v ≫ p' :=
    Bicategory.whiskerLeftIso K m₂.symm ≪≫ (α_ K A G).symm ≪≫ Bicategory.whiskerRightIso cV.symm G ≪≫
      α_ v L G ≪≫ Bicategory.whiskerLeftIso v l₂
  let over : J ≫ (R' ≫ t₁) ≅ (B ≫ v) ≫ p' :=
    (α_ J R' t₁).symm ≪≫ Bicategory.whiskerRightIso hJ t₁ ≪≫ α_ B (K ≫ P) t₁ ≪≫
      Bicategory.whiskerLeftIso B (α_ K P t₁ ≪≫ overV) ≪≫ (α_ B v p').symm
  let c₁ : (B ≫ v) ≫ g ≅ M ≫ s :=
    α_ B v g ≪≫ Bicategory.whiskerLeftIso B (c₁V ≪≫ (α_ K U s).symm) ≪≫
      (α_ B (K ≫ U) s).symm ≪≫ Bicategory.whiskerRightIso hH s
  let c₂ : (R' ≫ t₁) ≫ i ≅ D' ≫ t :=
    α_ R' t₁ i ≪≫ Bicategory.whiskerLeftIso R' C₂ ≪≫ (α_ R' R t).symm ≪≫ Bicategory.whiskerRightIso hR t
  have hs : IsRepresentableWith (HoldsViaSome @Smooth) R' := by
    obtain ⟨hF, hG, hR'⟩ := schemeStackMap_representableEtale r'
    refine ⟨hF, hG, fun S s => ?_⟩
    obtain ⟨RS, hRS⟩ := hR' S s
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hRS
    exact ⟨RS, (holdsViaSome_iff_exists _).mpr ⟨π, inferInstance⟩⟩
  let W' : RelativeConeEmbeddingChart p' :=
    { U := V₀
      toSource := B ≫ v
      etale := compositionRepresentableEtale B v (schemeStackMap_representableEtale a) hv
      P := Q
      toTarget := R' ≫ t₁
      smooth := compositionRepresentableSmooth R' t₁ hs ht
      i := j
      isClosedImmersion := inferInstance
      overTarget := over }
  have paste : chartPastingIsoA e W W' = chartPastingIsoB W W' b d pb c₁ c₂ := by
    have ho : Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def j)) (R' ≫ t₁) ≪≫ over =
        over := by
      have hself : HodgeAtoms.schemeStackMap_def j =
          (rfl : HodgeAtoms.schemeStackMap j = HodgeAtoms.schemeStackMap j) := Subsingleton.elim _ _
      apply Iso.ext
      rw [hself]
      simp [Bicategory.whiskerRightIso, id_whiskerRight]
    rw [chartPastingIsoA_def, chartPastingIsoB_def]
    dsimp only [W']
    rw [ho]
    exact chartSquare_pasting_bicategory e (twoFiberProduct.iso.{1, 0} p i)
      l₁ l₂ O C₂ H m₁ m₂ cV hJ hH hR hC
      (twoFiberProduct.whiskerLeft_lift_iso_hom.{1, 0} p i g p' e)
      (twoFiberProduct.whiskerLeft_lift_iso_hom.{1, 0} p i (U ≫ s) (P ≫ t₁) ψ)
      (Iso.ext ((subsingleton_strongTrans_hom_schemeStack (J ≫ D') (M ≫ I)).elim _ _))
  let sq : RelativeChartSquare (g := g) (i := i) e W W' (fun d => ambient d) :=
    ⟨b, d, hr, pb, c₁, c₂, paste⟩
  let Z := twoFiberProduct.lift.{1, 0} g s (B ≫ v) M c₁
  let w := schemePt (d := op T) c
  let y := (Z.app ⟨op T⟩).toFunctor.obj w
  let z := project ⟨T, (N.app ⟨op T⟩).toFunctor.obj ((B.app ⟨op T⟩).toFunctor.obj w)⟩
  let ρ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hH ⟨op T⟩)).app w
  have iso : z.fiber ≅ y := by
    refine CategoricalPullback.mkIso (Iso.refl _) ρ ?_
    simp only [ρ, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change (g.app ⟨op T⟩).toFunctor.map (𝟙 _) ≫
      (𝟙 _ ≫ ((𝟙 _ ≫ 𝟙 _ ≫ z.fiber.iso.hom ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        (s.app ⟨op T⟩).toFunctor.map ((hH.hom.as.app ⟨op T⟩).toNatTrans.app w)) = z.fiber.iso.hom ≫ _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  let β : (⟨T, w⟩ : (schemeStack V₀).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨V₀, ULift.up (Discrete.mk (𝟙 V₀))⟩ :=
    ⟨c, eqToHom ((schemePt_eq_mk (d := op T) c).trans
      (congrArg (fun q => ULift.up (Discrete.mk q)) (Category.comp_id c).symm))⟩
  refine ⟨W', sq, ?_⟩
  rw [← schemeStackMap_obj_schemePt a (op T) c]
  exact ⟨(ι (twoFiberProduct.{1, 0} g s) T).map iso.hom ≫
    (Pseudofunctor.CoGrothendieck.map Z).map β⟩

end HodgeAtoms.Stack

