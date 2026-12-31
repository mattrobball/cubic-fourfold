module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.stack_points_preimage_image_of_presentation

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma fullSubstackLift_vcomp_ι {G Y : StackInGroupoids.{u}}
    (P : Y.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
    (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
    (φ : StackInGroupoids.Hom G Y)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
      P.prop T ((φ.app T).toFunctor.obj w)) :
    Pseudofunctor.StrongTrans.vcomp (fullSubstackLift P hStack φ h) P.ι = φ := by
  cases φ with | mk app nat nn ni nc =>
  simp only [fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
    Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
    Oplax.OplaxTrans.vcomp, Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
  congr 1
  funext a b f
  apply Iso.ext
  ext x
  simp
  change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
  exact Category.comp_id _

private abbrev toHomU {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    (f : F ⟶ yoneda.obj U) {b : Scheme.{u}ᵒᵖ} (r : F.obj b) : b.unop ⟶ U :=
  f.app b r

private abbrev openSubpresheafObj {F : SchemePresheaf.{u}} {U U₀ : Scheme.{u}}
    (f : F ⟶ yoneda.obj U) (ι : U₀ ⟶ U) (b : Scheme.{u}ᵒᵖ) : Type u :=
  { r : F.obj b // Set.range (toHomU f r) ⊆ Set.range ι }

private noncomputable def openSubpresheaf {F : SchemePresheaf.{u}} {U U₀ : Scheme.{u}}
    (f : F ⟶ yoneda.obj U) (ι : U₀ ⟶ U) : SchemePresheaf.{u} where
  obj b := openSubpresheafObj f ι b
  map {b c} u := TypeCat.ofHom fun (r : openSubpresheafObj f ι b) =>
    (⟨F.map u r.1, by
      rintro _ ⟨s, rfl⟩
      have hnat : toHomU f (F.map u r.1) = u.unop ≫ toHomU f r.1 :=
        ConcreteCategory.congr_hom (f.naturality u) r.1
      rw [hnat, Scheme.Hom.comp_apply]
      exact r.2 ⟨u.unop s, rfl⟩⟩ : openSubpresheafObj f ι c)
  map_id b := by
    ext r
    exact ConcreteCategory.congr_hom (F.map_id b) r.1
  map_comp u v := by
    ext r
    exact ConcreteCategory.congr_hom (F.map_comp u v) r.1

private noncomputable def openSubpresheafIncl {F : SchemePresheaf.{u}} {U U₀ : Scheme.{u}}
    (f : F ⟶ yoneda.obj U) (ι : U₀ ⟶ U) : openSubpresheaf f ι ⟶ F where
  app b := TypeCat.ofHom fun (r : openSubpresheafObj f ι b) => r.1
  naturality _ _ _ := rfl

private lemma openSubpresheaf_mem {F : SchemePresheaf.{u}} {U U₀ : Scheme.{u}}
    (f : F ⟶ yoneda.obj U) (ι : U₀ ⟶ U) {b : Scheme.{u}ᵒᵖ} (r : (openSubpresheaf f ι).obj b) :
    Set.range (toHomU f ((openSubpresheafIncl f ι).app b r)) ⊆ Set.range ι :=
  (r : openSubpresheafObj f ι b).2

private lemma openSubpresheaf_ext {F : SchemePresheaf.{u}} {U U₀ : Scheme.{u}}
    (f : F ⟶ yoneda.obj U) (ι : U₀ ⟶ U) {b : Scheme.{u}ᵒᵖ}
    {r₁ r₂ : (openSubpresheaf f ι).obj b}
    (h : (openSubpresheafIncl f ι).app b r₁ = (openSubpresheafIncl f ι).app b r₂) :
    r₁ = r₂ :=
  Subtype.ext (a1 := (r₁ : openSubpresheafObj f ι b)) (a2 := (r₂ : openSubpresheafObj f ι b)) h

private noncomputable def openSubpresheafMk {F : SchemePresheaf.{u}} {U U₀ : Scheme.{u}}
    (f : F ⟶ yoneda.obj U) (ι : U₀ ⟶ U) {b : Scheme.{u}ᵒᵖ}
    (r : F.obj b) (hr : Set.range (toHomU f r) ⊆ Set.range ι) :
    (openSubpresheaf f ι).obj b :=
  (⟨r, hr⟩ : openSubpresheafObj f ι b)

private lemma openSubpresheaf_isAlgebraicSpace_and_presentation
    {F : SchemePresheaf.{u}} {U U₀ : Scheme.{u}}
    (hF : IsAlgebraicSpace F) (f : F ⟶ yoneda.obj U) (ι : U₀ ⟶ U) [IsOpenImmersion ι]
    (π : EtalePresentation F) :
    let F₀ := openSubpresheaf f ι
    let incl : F₀ ⟶ F := openSubpresheafIncl f ι
    let h : π.U ⟶ U := yoneda.preimage (π.a ≫ f)
    let E₀ : π.U.Opens := ⟨h ⁻¹' Set.range ι, ι.isOpenEmbedding.isOpen_range.preimage h.continuous⟩
    ∃ (_hF₀ : IsAlgebraicSpace F₀) (a₀ : yoneda.obj (E₀ : Scheme.{u}) ⟶ F₀),
      EtaleAtlas a₀ ∧ a₀ ≫ incl = yoneda.map E₀.ι ≫ π.a := by
  classical
  let F₀ := openSubpresheaf f ι
  let incl : F₀ ⟶ F := openSubpresheafIncl f ι
  let h : π.U ⟶ U := yoneda.preimage (π.a ≫ f)
  have hh_eq : yoneda.map h = π.a ≫ f := yoneda.map_preimage _
  let E₀ : π.U.Opens := ⟨h ⁻¹' Set.range ι, ι.isOpenEmbedding.isOpen_range.preimage h.continuous⟩
  have : Mono incl := by
    rw [NatTrans.mono_iff_mono_app]
    intro b
    rw [mono_iff_injective]
    intro r₁ r₂ eq
    exact openSubpresheaf_ext f ι eq
  have hmem_iff : ∀ {S : Scheme.{u}} (q : yoneda.obj S ⟶ F),
      (∃ q₀ : yoneda.obj S ⟶ F₀, q₀ ≫ incl = q) ↔
        Set.range (yoneda.preimage (q ≫ f)) ⊆ Set.range ι := by
    intro S q
    constructor
    · rintro ⟨q₀, rfl⟩
      have h1 : yoneda.preimage ((q₀ ≫ incl) ≫ f) =
          f.app (op S) (incl.app (op S) (q₀.app (op S) (𝟙 S))) := by
        apply Functor.map_injective yoneda
        rw [yoneda.map_preimage]
        apply yonedaEquiv.injective
        simp [yonedaEquiv]
      rw [h1]
      exact openSubpresheaf_mem f ι (q₀.app (op S) (𝟙 S))
    · intro hrange
      have hq_nat : ∀ {b : Scheme.{u}ᵒᵖ} (g : b.unop ⟶ S),
          f.app b (q.app b g) = g ≫ yoneda.preimage (q ≫ f) := by
        intro b g
        have h1 : (q ≫ f).app b g = (yoneda.map (yoneda.preimage (q ≫ f))).app b g := by
          rw [yoneda.map_preimage]
        exact h1
      refine ⟨{
        app := fun b => TypeCat.ofHom fun g => openSubpresheafMk f ι (q.app b g) (by
          rintro _ ⟨s, rfl⟩
          let g' : b.unop ⟶ S := g
          have hg' : toHomU f (q.app b g) = g' ≫ yoneda.preimage (q ≫ f) := hq_nat g
          rw [hg', Scheme.Hom.comp_apply]
          exact hrange ⟨g' s, rfl⟩)
        naturality := fun {b c} u => by
          ext g
          exact openSubpresheaf_ext f ι (ConcreteCategory.congr_hom (q.naturality u) g) },
        by ext b g; rfl⟩
  -- Étale presentation `a₀ : h_{E₀} ⟶ F₀`
  have ha₀_range : Set.range (yoneda.preimage ((yoneda.map E₀.ι ≫ π.a) ≫ f)) ⊆ Set.range ι := by
    have heq : yoneda.preimage ((yoneda.map E₀.ι ≫ π.a) ≫ f) = E₀.ι ≫ h := by
      apply Functor.map_injective yoneda
      rw [yoneda.map_preimage, Functor.map_comp, Category.assoc, hh_eq]
    rw [heq]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact x.2
  obtain ⟨a₀, ha₀_eq⟩ := (hmem_iff (yoneda.map E₀.ι ≫ π.a)).2 ha₀_range
  -- Pullback of `a₀` along any `q : h_S ⟶ F₀`
  have hpb_a₀ : ∀ {S : Scheme.{u}} (q : yoneda.obj S ⟶ F₀),
      ∃ (W : Scheme.{u}) (w : W ⟶ S) (wE : yoneda.obj W ⟶ yoneda.obj (E₀ : Scheme.{u})),
        IsPullback wE (yoneda.map w) a₀ q ∧ Etale w ∧ Surjective w := by
    intro S q
    obtain ⟨W, w, wU, hpb⟩ := π.isEtaleAtlas.etale.1 (q ≫ incl)
    have hwEt : Etale w := π.isEtaleAtlas.etale.2 (q ≫ incl) wU w hpb
    have hwSurj : Surjective w := π.isEtaleAtlas.surjective.2 (q ≫ incl) wU w hpb
    let uW : W ⟶ π.U := yoneda.preimage wU
    have huW_eq : yoneda.map uW = wU := yoneda.map_preimage _
    have hq_range : Set.range (yoneda.preimage ((q ≫ incl) ≫ f)) ⊆ Set.range ι :=
      (hmem_iff (q ≫ incl)).1 ⟨q, rfl⟩
    have huW_range : Set.range uW ⊆ Set.range E₀.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change h (uW x) ∈ Set.range ι
      have hcomm : uW ≫ h = w ≫ yoneda.preimage ((q ≫ incl) ≫ f) := by
        apply Functor.map_injective yoneda
        calc yoneda.map (uW ≫ h) = wU ≫ π.a ≫ f := by rw [Functor.map_comp, huW_eq, hh_eq]
          _ = (wU ≫ π.a) ≫ f := by rw [Category.assoc]
          _ = (yoneda.map w ≫ q ≫ incl) ≫ f := by rw [hpb.w]
          _ = yoneda.map w ≫ ((q ≫ incl) ≫ f) := by rw [Category.assoc]
          _ = yoneda.map w ≫ yoneda.map (yoneda.preimage ((q ≫ incl) ≫ f)) := by
                rw [yoneda.map_preimage]
          _ = yoneda.map (w ≫ yoneda.preimage ((q ≫ incl) ≫ f)) := (Functor.map_comp _ _ _).symm
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
      exact hq_range ⟨w x, rfl⟩
    let uW₀ : W ⟶ (E₀ : Scheme.{u}) := IsOpenImmersion.lift E₀.ι uW huW_range
    have huW₀_fac : uW₀ ≫ E₀.ι = uW := IsOpenImmersion.lift_fac E₀.ι uW huW_range
    have hw_sq : yoneda.map uW₀ ≫ a₀ = yoneda.map w ≫ q := by
      rw [← cancel_mono incl, Category.assoc, ha₀_eq, ← Category.assoc,
        ← Functor.map_comp, huW₀_fac, huW_eq, Category.assoc]
      exact hpb.w
    have hispb : IsPullback (yoneda.map uW₀) (yoneda.map w) a₀ q := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map uW₀) (yoneda.map w) hw_sq) fun s => ?_)
      have hsq' : (s.fst ≫ yoneda.map E₀.ι) ≫ π.a = s.snd ≫ (q ≫ incl) := by
        rw [Category.assoc, ← ha₀_eq, ← Category.assoc, s.condition, Category.assoc]
      let l : s.pt ⟶ yoneda.obj W := hpb.lift (s.fst ≫ yoneda.map E₀.ι) s.snd hsq'
      have hl_fst : l ≫ wU = s.fst ≫ yoneda.map E₀.ι := hpb.lift_fst _ _ _
      have hl_snd : l ≫ yoneda.map w = s.snd := hpb.lift_snd _ _ _
      have : Mono (yoneda.map E₀.ι) := inferInstance
      have hl_fst0 : l ≫ yoneda.map uW₀ = s.fst := by
        rw [← cancel_mono (yoneda.map E₀.ι), Category.assoc, ← Functor.map_comp, huW₀_fac, huW_eq]
        exact hl_fst
      refine ⟨l, hl_fst0, hl_snd, fun {m} hm₁ hm₂ => hpb.hom_ext ?_ (hm₂.trans hl_snd.symm)⟩
      dsimp only [PullbackCone.mk_fst] at hm₁
      rw [← huW_eq, ← huW₀_fac, Functor.map_comp, ← Category.assoc, ← Category.assoc, hm₁, hl_fst0]
    exact ⟨W, w, yoneda.map uW₀, hispb, hwEt, hwSurj⟩
  have ha₀_rep : yoneda.relativelyRepresentable a₀ := fun S q => by
    obtain ⟨W, w, wE, hpb, _, _⟩ := hpb_a₀ q
    exact ⟨W, w, wE, hpb⟩
  have ha₀_et : EtaleAtlas a₀ := by
    refine EtaleAtlas.of_snd ha₀_rep (fun {S} q => ?_) (fun {S} q => ?_)
    · obtain ⟨W', w', wE', hpb', hwEt', _⟩ := hpb_a₀ q
      let e : yoneda.obj (ha₀_rep.pullback q) ≅ yoneda.obj W' :=
        (ha₀_rep.isPullback q).isoIsPullback _ _ hpb'
      let eS : ha₀_rep.pullback q ≅ W' := yoneda.preimageIso e
      have hcomm : eS.hom ≫ w' = ha₀_rep.snd q := by
        apply Functor.map_injective yoneda
        rw [Functor.map_comp]
        have hmap : yoneda.map eS.hom = e.hom := yoneda.map_preimage _
        rw [hmap]
        exact (ha₀_rep.isPullback q).isoIsPullback_hom_snd _ _ hpb'
      rw [← hcomm]
      have : Etale w' := hwEt'
      exact inferInstance
    · obtain ⟨W', w', wE', hpb', _, hwSurj'⟩ := hpb_a₀ q
      let e : yoneda.obj (ha₀_rep.pullback q) ≅ yoneda.obj W' :=
        (ha₀_rep.isPullback q).isoIsPullback _ _ hpb'
      let eS : ha₀_rep.pullback q ≅ W' := yoneda.preimageIso e
      have hcomm : eS.hom ≫ w' = ha₀_rep.snd q := by
        apply Functor.map_injective yoneda
        rw [Functor.map_comp]
        have hmap : yoneda.map eS.hom = e.hom := yoneda.map_preimage _
        rw [hmap]
        exact (ha₀_rep.isPullback q).isoIsPullback_hom_snd _ _ hpb'
      rw [← hcomm]
      have : Surjective w' := hwSurj'
      exact inferInstance
  -- `F₀` is an fppf sheaf
  have hF₀_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F₀ := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro S R hR sf hsf
    let sfF : Presieve.FamilyOfElements F R.arrows := fun Y g hg => incl.app (op Y) (sf g hg)
    have hsfF : sfF.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm => by
      simpa [sfF] using congrArg (incl.app (op Z)) (hsf g₁ g₂ h₁ h₂ hcomm)
    obtain ⟨r, hr, hruniq⟩ :=
      ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).1 hF.isSheaf) R hR sfF hsfF
    have hr_mem : Set.range (toHomU f r) ⊆ Set.range ι := by
      rintro _ ⟨s, rfl⟩
      obtain ⟨Y, g, hg, y, rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR s
      have hnat : toHomU f (F.map g.op r) = g ≫ toHomU f r :=
        ConcreteCategory.congr_hom (f.naturality g.op) r
      rw [← Scheme.Hom.comp_apply, ← hnat, hr g hg]
      exact openSubpresheaf_mem f ι (sf g hg) ⟨y, rfl⟩
    refine ⟨openSubpresheafMk f ι r hr_mem,
      fun Y g hg => openSubpresheaf_ext f ι (hr g hg),
      fun r' hr' => openSubpresheaf_ext f ι ?_⟩
    exact hruniq (incl.app (op S) r') (fun Y g hg => congrArg (incl.app (op Y)) (hr' g hg))
  -- `F₀` has representable diagonal
  have hF₀_diag : RepresentableDiagonal F₀ := by
    rw [representableDiagonal_iff]
    intro S g T q
    obtain ⟨W, w, wS, hpb⟩ := hF.representableDiagonal.relativelyRepresentable (g ≫ incl) (q ≫ incl)
    have hsq : wS ≫ g = yoneda.map w ≫ q := by
      rw [← cancel_mono incl, Category.assoc, Category.assoc]
      exact hpb.w
    refine ⟨W, w, wS, IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk wS (yoneda.map w) hsq) fun s => ?_)⟩
    have hsq' : s.fst ≫ (g ≫ incl) = s.snd ≫ (q ≫ incl) := by
      rw [← Category.assoc, ← Category.assoc, s.condition]
    refine ⟨hpb.lift s.fst s.snd hsq', hpb.lift_fst _ _ _, hpb.lift_snd _ _ _,
      fun {m} hm₁ hm₂ => hpb.hom_ext (hm₁.trans (hpb.lift_fst _ _ _).symm)
        (hm₂.trans (hpb.lift_snd _ _ _).symm)⟩
  exact ⟨⟨hF₀_sheaf, hF₀_diag, ⟨(E₀ : Scheme.{u}), a₀, ha₀_et⟩⟩, a₀, ha₀_et, ha₀_eq⟩

private abbrev schPt {X : Scheme.{u}} {b : Scheme.{u}ᵒᵖ} (m : b.unop ⟶ X) :
    (schemeStack X).toSchPseudofunctor.obj ⟨b⟩ :=
  ULift.up (Discrete.mk m)

private abbrev presheafPt {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} (r : F.obj b) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ :=
  ULift.up (Discrete.mk r)

private noncomputable def openSubpresheafEquivObj {Z : StackInGroupoids.{u}}
    (P_O : Z.toSchPseudofunctor.ObjectProperty) [P_O.IsClosedUnderMapObj]
    (hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology)
    {U U₀ T : Scheme.{u}} (ι : U₀ ⟶ U) [IsOpenImmersion ι]
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (k : StackInGroupoids.Hom (schemeStack U₀)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (hk_obj : ∀ (b : Scheme.{u}ᵒᵖ) (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) =
        (p.app ⟨b⟩).toFunctor.obj (schPt (m₀ ≫ ι)))
    (t : StackInGroupoids.Hom (schemeStack T)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (R : SpaceRep p (t.vcomp P_O.ι))
    (b : Scheme.{u}ᵒᵖ)
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (openSubpresheaf R.toSource ι)).obj ⟨b⟩) :
    Limits.CategoricalPullback (k.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
  let F₀ := openSubpresheaf R.toSource ι
  let incl : F₀ ⟶ R.space := openSubpresheafIncl R.toSource ι
  let r : F₀.obj b := pt F₀ x
  let rv : R.space.obj b := incl.app b r
  let c := (R.equiv b).obj (presheafPt rv)
  let m : b.unop ⟶ U := R.toSource.app b rv
  let m₀ : b.unop ⟶ U₀ := IsOpenImmersion.lift ι m (openSubpresheaf_mem R.toSource ι r)
  have hm₀ : m₀ ≫ ι = m := IsOpenImmersion.lift_fac ι m (openSubpresheaf_mem R.toSource ι r)
  have hfst : schPt (m₀ ≫ ι) = c.fst :=
    pt_injective (P := yoneda.obj U) hm₀
  have hiso : (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) ≅
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj c.snd) :=
    eqToIso (hk_obj b m₀) ≪≫ (p.app ⟨b⟩).toFunctor.mapIso (eqToIso hfst) ≪≫ c.iso
  ⟨schPt m₀, c.snd,
    (ObjectProperty.fullyFaithfulι (P_O.prop ⟨b⟩)).preimageIso hiso⟩

private noncomputable def openSubpresheafEquivFunctor {Z : StackInGroupoids.{u}}
    (P_O : Z.toSchPseudofunctor.ObjectProperty) [P_O.IsClosedUnderMapObj]
    (hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology)
    {U U₀ T : Scheme.{u}} (ι : U₀ ⟶ U) [IsOpenImmersion ι]
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (k : StackInGroupoids.Hom (schemeStack U₀)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (hk_obj : ∀ (b : Scheme.{u}ᵒᵖ) (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) =
        (p.app ⟨b⟩).toFunctor.obj (schPt (m₀ ≫ ι)))
    (t : StackInGroupoids.Hom (schemeStack T)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (R : SpaceRep p (t.vcomp P_O.ι))
    (b : Scheme.{u}ᵒᵖ) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (openSubpresheaf R.toSource ι)).obj ⟨b⟩ ⥤
      Limits.CategoricalPullback (k.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor where
  obj := openSubpresheafEquivObj P_O hPO_stack ι p k hk_obj t R b
  map {x₁ x₂} φ := by
    rcases x₁ with ⟨⟨a₁⟩⟩
    rcases x₂ with ⟨⟨a₂⟩⟩
    rcases φ with ⟨⟨rfl⟩⟩
    exact 𝟙 _
  map_id _ := rfl
  map_comp {x₁ x₂ x₃} φ ψ := by
    rcases x₁ with ⟨⟨a₁⟩⟩
    rcases x₂ with ⟨⟨a₂⟩⟩
    rcases x₃ with ⟨⟨a₃⟩⟩
    rcases φ with ⟨⟨rfl⟩⟩
    rcases ψ with ⟨⟨rfl⟩⟩
    exact (Category.id_comp _).symm

private lemma openSubpresheafEquivObj_iso_hom {Z : StackInGroupoids.{u}}
    (P_O : Z.toSchPseudofunctor.ObjectProperty) [P_O.IsClosedUnderMapObj]
    (hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology)
    {U U₀ T : Scheme.{u}} (ι : U₀ ⟶ U) [IsOpenImmersion ι]
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (k : StackInGroupoids.Hom (schemeStack U₀)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (hk_obj : ∀ (b : Scheme.{u}ᵒᵖ) (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) =
        (p.app ⟨b⟩).toFunctor.obj (schPt (m₀ ≫ ι)))
    (t : StackInGroupoids.Hom (schemeStack T)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (R : SpaceRep p (t.vcomp P_O.ι))
    (b : Scheme.{u}ᵒᵖ)
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (openSubpresheaf R.toSource ι)).obj ⟨b⟩) :
    let F₀ := openSubpresheaf R.toSource ι
    let incl : F₀ ⟶ R.space := openSubpresheafIncl R.toSource ι
    let r : F₀.obj b := pt F₀ x
    let rv : R.space.obj b := incl.app b r
    let c := (R.equiv b).obj (presheafPt rv)
    let m : b.unop ⟶ U := R.toSource.app b rv
    let m₀ : b.unop ⟶ U₀ := IsOpenImmersion.lift ι m (openSubpresheaf_mem R.toSource ι r)
    have hfst : schPt (m₀ ≫ ι) = c.fst :=
      pt_injective (P := yoneda.obj U) (IsOpenImmersion.lift_fac ι m (openSubpresheaf_mem R.toSource ι r))
    (P_O.ι.app ⟨b⟩).toFunctor.map
        (openSubpresheafEquivObj P_O hPO_stack ι p k hk_obj t R b x).iso.hom =
      eqToHom (hk_obj b m₀) ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom hfst) ≫ c.iso.hom := by
  exact (ObjectProperty.fullyFaithfulι (P_O.prop ⟨b⟩)).map_preimage _

set_option backward.isDefEq.respectTransparency false in
private lemma openSubpresheafEquiv_isEquivalence {Z : StackInGroupoids.{u}}
    (P_O : Z.toSchPseudofunctor.ObjectProperty) [P_O.IsClosedUnderMapObj]
    (hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology)
    {U U₀ T : Scheme.{u}} (ι : U₀ ⟶ U) [IsOpenImmersion ι]
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (k : StackInGroupoids.Hom (schemeStack U₀)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (hk_obj : ∀ (b : Scheme.{u}ᵒᵖ) (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) =
        (p.app ⟨b⟩).toFunctor.obj (schPt (m₀ ≫ ι)))
    (t : StackInGroupoids.Hom (schemeStack T)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (R : SpaceRep p (t.vcomp P_O.ι))
    (b : Scheme.{u}ᵒᵖ) :
    (openSubpresheafEquivFunctor P_O hPO_stack ι p k hk_obj t R b).IsEquivalence := by
  classical
  let tW : StackInGroupoids.Hom (schemeStack T) Z := t.vcomp P_O.ι
  let F₀ := openSubpresheaf R.toSource ι
  let incl : F₀ ⟶ R.space := openSubpresheafIncl R.toSource ι
  let E := openSubpresheafEquivFunctor P_O hPO_stack ι p k hk_obj t R b
  have hdisc_sub : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m₁ m₂ : x ⟶ y),
      m₁ = m₂ := by
    intro P b x y m₁ m₂
    cases b with | op b => exact Subsingleton.elim _ _
  have hff : (P_O.ι.app ⟨b⟩).toFunctor.FullyFaithful := ObjectProperty.fullyFaithfulι (P_O.prop ⟨b⟩)
  have hk_map : ∀ {m₁ m₂ : b.unop ⟶ U₀} (h : m₁ = m₂) (f : schPt m₁ ⟶ schPt m₂),
      (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map f) ≫ eqToHom (hk_obj b m₂) =
        eqToHom (hk_obj b m₁) ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun u => schPt (u ≫ ι)) h)) := by
    rintro m₁ _ rfl f
    have hf : f = 𝟙 _ := hdisc_sub _ _
    subst hf
    have h0 : congrArg (fun u => schPt (u ≫ ι)) (rfl : m₁ = m₁) = rfl := rfl
    rw [h0, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have : (R.equiv b).IsEquivalence := R.isEquivalence b
  have : E.Faithful := ⟨fun {_ _} m₁ m₂ _ => hdisc_sub m₁ m₂⟩
  have : E.Full := ⟨fun {x₁ x₂} φ => by
    let r₁ : F₀.obj b := pt F₀ x₁
    let r₂ : F₀.obj b := pt F₀ x₂
    let rv₁ : R.space.obj b := incl.app b r₁
    let rv₂ : R.space.obj b := incl.app b r₂
    let c₁ := (R.equiv b).obj (presheafPt rv₁)
    let c₂ := (R.equiv b).obj (presheafPt rv₂)
    have hf1 : IsOpenImmersion.lift ι (R.toSource.app b rv₁) (openSubpresheaf_mem R.toSource ι r₁) =
        IsOpenImmersion.lift ι (R.toSource.app b rv₂) (openSubpresheaf_mem R.toSource ι r₂) :=
      hom_eq (yoneda.obj U₀) φ.fst
    have hm_eq : R.toSource.app b rv₁ = R.toSource.app b rv₂ := by
      have hfac1 : IsOpenImmersion.lift ι (toHomU R.toSource rv₁) (openSubpresheaf_mem R.toSource ι r₁) ≫ ι =
          toHomU R.toSource rv₁ := IsOpenImmersion.lift_fac ι _ (openSubpresheaf_mem R.toSource ι r₁)
      have hfac2 : IsOpenImmersion.lift ι (toHomU R.toSource rv₂) (openSubpresheaf_mem R.toSource ι r₂) ≫ ι =
          toHomU R.toSource rv₂ := IsOpenImmersion.lift_fac ι _ (openSubpresheaf_mem R.toSource ι r₂)
      exact hfac1.symm.trans ((congrArg (· ≫ ι) hf1).trans hfac2)
    have hc_fst : c₁.fst = c₂.fst := pt_injective (P := yoneda.obj U) hm_eq
    have hc_snd : c₁.snd = c₂.snd := pt_injective (P := yoneda.obj T) (hom_eq (yoneda.obj T) φ.snd)
    have hψw : (p.app ⟨b⟩).toFunctor.map (eqToHom hc_fst) ≫ c₂.iso.hom =
        c₁.iso.hom ≫ (tW.app ⟨b⟩).toFunctor.map (eqToHom hc_snd) := by
      have hw := congrArg (P_O.ι.app ⟨b⟩).toFunctor.map φ.w
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hw
      change (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map φ.fst) ≫
            (P_O.ι.app ⟨b⟩).toFunctor.map (openSubpresheafEquivObj P_O hPO_stack ι p k hk_obj t R b x₂).iso.hom =
          (P_O.ι.app ⟨b⟩).toFunctor.map (openSubpresheafEquivObj P_O hPO_stack ι p k hk_obj t R b x₁).iso.hom ≫
            (P_O.ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ.snd) at hw
      rw [openSubpresheafEquivObj_iso_hom P_O hPO_stack ι p k hk_obj t R b x₁,
        openSubpresheafEquivObj_iso_hom P_O hPO_stack ι p k hk_obj t R b x₂] at hw
      have hfst1 : schPt (IsOpenImmersion.lift ι (R.toSource.app b rv₁) (openSubpresheaf_mem R.toSource ι r₁) ≫ ι) = c₁.fst :=
        pt_injective (P := yoneda.obj U) (IsOpenImmersion.lift_fac ι _ (openSubpresheaf_mem R.toSource ι r₁))
      have hfst2 : schPt (IsOpenImmersion.lift ι (R.toSource.app b rv₂) (openSubpresheaf_mem R.toSource ι r₂) ≫ ι) = c₂.fst :=
        pt_injective (P := yoneda.obj U) (IsOpenImmersion.lift_fac ι _ (openSubpresheaf_mem R.toSource ι r₂))
      have htf : (P_O.ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ.snd) =
          (tW.app ⟨b⟩).toFunctor.map (eqToHom hc_snd) := by
        have h1 : φ.snd = eqToHom hc_snd := hdisc_sub _ _
        rw [h1]
        rfl
      rw [htf] at hw
      simp only [← Category.assoc] at hw
      rw [hk_map hf1 φ.fst] at hw
      have hcomp_eq : (p.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun u => schPt (u ≫ ι)) hf1)) ≫
          (p.app ⟨b⟩).toFunctor.map (eqToHom hfst2) =
          (p.app ⟨b⟩).toFunctor.map (eqToHom hfst1) ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom hc_fst) := by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg (p.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)
      have hw1 : eqToHom (hk_obj b (IsOpenImmersion.lift ι (R.toSource.app b rv₁) (openSubpresheaf_mem R.toSource ι r₁))) ≫
          ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst1) ≫ (p.app ⟨b⟩).toFunctor.map (eqToHom hc_fst) ≫ c₂.iso.hom) =
          eqToHom (hk_obj b (IsOpenImmersion.lift ι (R.toSource.app b rv₁) (openSubpresheaf_mem R.toSource ι r₁))) ≫
          ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst1) ≫ c₁.iso.hom ≫ (tW.app ⟨b⟩).toFunctor.map (eqToHom hc_snd)) := by
        simp only [Category.assoc] at hw ⊢
        rw [← Category.assoc ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst1)) ((p.app ⟨b⟩).toFunctor.map (eqToHom hc_fst)),
          ← hcomp_eq, Category.assoc]
        exact hw
      have hw2 := (cancel_epi (eqToHom (hk_obj b _))).mp hw1
      exact (cancel_epi ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst1))).mp hw2
    let ψ : c₁ ⟶ c₂ := ⟨eqToHom hc_fst, eqToHom hc_snd, hψw⟩
    have hr_eq : rv₁ = rv₂ := hom_eq R.space ((R.equiv b).preimage ψ)
    have hx_eq : x₁ = x₂ := pt_injective (P := F₀) (openSubpresheaf_ext R.toSource ι hr_eq)
    subst hx_eq
    refine ⟨𝟙 x₁, ?_⟩
    apply Limits.CategoricalPullback.hom_ext <;> exact hdisc_sub _ _⟩
  have : E.EssSurj := ⟨fun c => by
    let m₀ : b.unop ⟶ U₀ := pt (yoneda.obj U₀) c.fst
    have hm₀_eq : schPt m₀ = c.fst := pt_injective (P := yoneda.obj U₀) rfl
    let cW : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (tW.app ⟨b⟩).toFunctor :=
      ⟨schPt (m₀ ≫ ι), c.snd,
        eqToIso (hk_obj b m₀).symm ≪≫
          (P_O.ι.app ⟨b⟩).toFunctor.mapIso ((k.app ⟨b⟩).toFunctor.mapIso (eqToIso hm₀_eq)) ≪≫
          (P_O.ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
    let rObj := (R.equiv b).asEquivalence.inverse.obj cW
    let r : R.space.obj b := pt R.space rObj
    let counit := (R.equiv b).asEquivalence.counitIso.app cW
    have hr_fst : R.toSource.app b r = m₀ ≫ ι := hom_eq (yoneda.obj U) counit.hom.fst
    have hr_mem : Set.range (toHomU R.toSource r) ⊆ Set.range ι := by
      rintro _ ⟨s, rfl⟩
      have hEq : toHomU R.toSource r = m₀ ≫ ι := hr_fst
      rw [hEq, Scheme.Hom.comp_apply]
      exact ⟨m₀ s, rfl⟩
    let r₀ : F₀.obj b := openSubpresheafMk R.toSource ι r hr_mem
    have hlift : IsOpenImmersion.lift ι (R.toSource.app b r) hr_mem = m₀ := by
      rw [← cancel_mono ι, IsOpenImmersion.lift_fac]
      exact hr_fst
    have hfst_eq : schPt (IsOpenImmersion.lift ι (R.toSource.app b r) hr_mem) = c.fst :=
      (congrArg schPt hlift).trans hm₀_eq
    let cR := (R.equiv b).obj (presheafPt r)
    have hsnd_eq : cR.snd = c.snd := pt_injective (P := yoneda.obj T) (hom_eq (yoneda.obj T) counit.hom.snd)
    refine ⟨presheafPt r₀, ⟨Limits.CategoricalPullback.mkIso
      (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_⟩⟩
    apply hff.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    dsimp only [eqToIso.hom]
    change (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq)) ≫
          (P_O.ι.app ⟨b⟩).toFunctor.map c.iso.hom =
        (P_O.ι.app ⟨b⟩).toFunctor.map
          (openSubpresheafEquivObj P_O hPO_stack ι p k hk_obj t R b (presheafPt r₀)).iso.hom ≫
          (P_O.ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq))
    rw [openSubpresheafEquivObj_iso_hom P_O hPO_stack ι p k hk_obj t R b (presheafPt r₀)]
    have h1 : (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq)) =
        (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom (congrArg schPt hlift))) ≫
          (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom hm₀_eq)) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      exact congrArg (fun f => (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map f)) (hdisc_sub _ _)
    have h2 : (P_O.ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq)) =
        (tW.app ⟨b⟩).toFunctor.map counit.hom.snd := by
      have : eqToHom hsnd_eq = counit.hom.snd := hdisc_sub _ _
      rw [this]; rfl
    have hfstR : schPt (IsOpenImmersion.lift ι (R.toSource.app b r) hr_mem ≫ ι) = cR.fst :=
      pt_injective (P := yoneda.obj U) (IsOpenImmersion.lift_fac ι (R.toSource.app b r) hr_mem)
    have hcfst_counit : (p.app ⟨b⟩).toFunctor.map (eqToHom hfstR) ≫
        (p.app ⟨b⟩).toFunctor.map counit.hom.fst =
        (p.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun u => schPt (u ≫ ι)) hlift)) := by
      rw [← CategoryTheory.Functor.map_comp]
      exact congrArg (p.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)
    have hcw := counit.hom.w
    dsimp [cW] at hcw
    rw [h1, h2, Category.assoc]
    have hkm := hk_map hlift (eqToHom (congrArg schPt hlift))
    calc (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom (congrArg schPt hlift))) ≫
          (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom hm₀_eq)) ≫
          (P_O.ι.app ⟨b⟩).toFunctor.map c.iso.hom
        = ((P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom (congrArg schPt hlift))) ≫
            eqToHom (hk_obj b m₀)) ≫
          (eqToHom (hk_obj b m₀).symm ≫
            (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom hm₀_eq)) ≫
            (P_O.ι.app ⟨b⟩).toFunctor.map c.iso.hom) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = (eqToHom (hk_obj b _) ≫
            (p.app ⟨b⟩).toFunctor.map (eqToHom (congrArg (fun u => schPt (u ≫ ι)) hlift))) ≫
          (eqToHom (hk_obj b m₀).symm ≫
            (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom hm₀_eq)) ≫
            (P_O.ι.app ⟨b⟩).toFunctor.map c.iso.hom) := by
          rw [hkm]
      _ = eqToHom (hk_obj b _) ≫
          ((p.app ⟨b⟩).toFunctor.map (eqToHom hfstR) ≫
            ((p.app ⟨b⟩).toFunctor.map counit.hom.fst ≫
              (eqToHom (hk_obj b m₀).symm ≫
                (P_O.ι.app ⟨b⟩).toFunctor.map ((k.app ⟨b⟩).toFunctor.map (eqToHom hm₀_eq)) ≫
                (P_O.ι.app ⟨b⟩).toFunctor.map c.iso.hom))) := by
          rw [← hcfst_counit]
          simp only [Category.assoc]
      _ = (eqToHom (hk_obj b _) ≫
            (p.app ⟨b⟩).toFunctor.map (eqToHom hfstR) ≫
            cR.iso.hom) ≫ (tW.app ⟨b⟩).toFunctor.map counit.hom.snd := by
          have hhm : eqToHom hm₀_eq = 𝟙 (schPt m₀) := hdisc_sub _ _
          rw [hhm, hcw]
          simp only [Category.assoc]
          rfl⟩
  exact { }

set_option backward.isDefEq.respectTransparency false in
private noncomputable def openSubpresheafEquiv_naturality {Z : StackInGroupoids.{u}}
    (P_O : Z.toSchPseudofunctor.ObjectProperty) [P_O.IsClosedUnderMapObj]
    (hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology)
    {U U₀ T : Scheme.{u}} (ι : U₀ ⟶ U) [IsOpenImmersion ι]
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (k : StackInGroupoids.Hom (schemeStack U₀)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (hk_obj : ∀ (b : Scheme.{u}ᵒᵖ) (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) =
        (p.app ⟨b⟩).toFunctor.obj (schPt (m₀ ≫ ι)))
    (hk_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b'⟩).toFunctor.map ((k.naturality u.toLoc).hom.toNatTrans.app (schPt m₀)) ≫
        (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hk_obj b m₀)) =
      eqToHom (hk_obj b' (u.unop ≫ m₀)) ≫
        (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
        (p.naturality u.toLoc).hom.toNatTrans.app (schPt (m₀ ≫ ι)))
    (t : StackInGroupoids.Hom (schemeStack T)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (R : SpaceRep p (t.vcomp P_O.ι))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (openSubpresheaf R.toSource ι)).map u.toLoc).toFunctor ⋙
        openSubpresheafEquivFunctor P_O hPO_stack ι p k hk_obj t R b' ≅
      openSubpresheafEquivFunctor P_O hPO_stack ι p k hk_obj t R b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} k t u := by
  classical
  let tW : StackInGroupoids.Hom (schemeStack T) Z := t.vcomp P_O.ι
  let F₀ := openSubpresheaf R.toSource ι
  let incl : F₀ ⟶ R.space := openSubpresheafIncl R.toSource ι
  let E := openSubpresheafEquivFunctor P_O hPO_stack ι p k hk_obj t R
  have hdisc_sub : ∀ {P : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨c⟩} (m₁ m₂ : x ⟶ y),
      m₁ = m₂ := by
    intro P c x y m₁ m₂
    cases c with | op c => exact Subsingleton.elim _ _
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G) (g : H.StrongTrans G)
      {c c' : Scheme.{u}ᵒᵖ} (v : c ⟶ c')
      (w : Limits.CategoricalPullback (f.app ⟨c⟩).toFunctor (g.app ⟨c⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj w).iso.hom =
        (f.naturality v.toLoc).hom.toNatTrans.app w.fst ≫
          (G.map v.toLoc).toFunctor.map w.iso.hom ≫
          (g.naturality v.toLoc).inv.toNatTrans.app w.snd := by
    intro F G H f g c c' v w; rfl
  have hff : ∀ c : Scheme.{u}ᵒᵖ, (P_O.ι.app ⟨c⟩).toFunctor.FullyFaithful := fun c =>
    ObjectProperty.fullyFaithfulι (P_O.prop ⟨c⟩)
  have hk_map' : ∀ {m₁ m₂ : b'.unop ⟶ U₀} (h : m₁ = m₂) (f : schPt m₁ ⟶ schPt m₂),
      (P_O.ι.app ⟨b'⟩).toFunctor.map ((k.app ⟨b'⟩).toFunctor.map f) ≫ eqToHom (hk_obj b' m₂) =
        eqToHom (hk_obj b' m₁) ≫ (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => schPt (z ≫ ι)) h)) := by
    rintro m₁ _ rfl f
    have hf : f = 𝟙 _ := hdisc_sub _ _
    subst hf
    have h0 : congrArg (fun z => schPt (z ≫ ι)) (rfl : m₁ = m₁) = rfl := rfl
    rw [h0, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  refine NatIso.ofComponents (fun x => ?_) (fun {x₁ x₂} m => by
    have hm : x₁ = x₂ := pt_injective (P := F₀) (hom_eq F₀ m)
    subst hm
    have hm' : m = 𝟙 x₁ := hdisc_sub _ _
    subst hm'
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id])
  let r : F₀.obj b := pt F₀ x
  let r' : F₀.obj b' := F₀.map u r
  let rv : R.space.obj b := incl.app b r
  let rv' : R.space.obj b' := incl.app b' r'
  let rx : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ := presheafPt rv
  let rx' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b'⟩ := presheafPt rv'
  let rn := (R.naturality u).app rx
  let m₀ : b.unop ⟶ U₀ := IsOpenImmersion.lift ι (R.toSource.app b rv) (openSubpresheaf_mem R.toSource ι r)
  let m₀' : b'.unop ⟶ U₀ := IsOpenImmersion.lift ι (R.toSource.app b' rv') (openSubpresheaf_mem R.toSource ι r')
  have hm_nat : R.toSource.app b' rv' = u.unop ≫ R.toSource.app b rv := by
    simp [rv', rv, r', incl]
  have hlift_nat : m₀' = u.unop ≫ m₀ := by
    rw [← cancel_mono ι, IsOpenImmersion.lift_fac, Category.assoc, IsOpenImmersion.lift_fac]
    exact hm_nat
  have hfst_nat : ((E b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F₀).map u.toLoc).toFunctor.obj x)).fst =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} k t u).obj ((E b).obj x)).fst :=
    pt_injective (P := yoneda.obj U₀) hlift_nat
  have hsnd_nat : ((E b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F₀).map u.toLoc).toFunctor.obj x)).snd =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} k t u).obj ((E b).obj x)).snd :=
    pt_injective (P := yoneda.obj T) (hom_eq (yoneda.obj T) rn.hom.snd)
  refine Limits.CategoricalPullback.mkIso (eqToIso hfst_nat) (eqToIso hsnd_nat) ?_
  apply (hff b').map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  dsimp only [eqToIso.hom, CategoryTheory.Functor.comp_obj]
  change (P_O.ι.app ⟨b'⟩).toFunctor.map ((k.app ⟨b'⟩).toFunctor.map (eqToHom hfst_nat)) ≫
        (P_O.ι.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} k t u).obj ((E b).obj x)).iso.hom =
      (P_O.ι.app ⟨b'⟩).toFunctor.map (openSubpresheafEquivObj P_O hPO_stack ι p k hk_obj t R b'
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F₀).map u.toLoc).toFunctor.obj x)).iso.hom ≫
        (P_O.ι.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_nat))
  rw [openSubpresheafEquivObj_iso_hom P_O hPO_stack ι p k hk_obj t R b'
    (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F₀).map u.toLoc).toFunctor.obj x)]
  have h2 : (P_O.ι.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_nat)) =
      (tW.app ⟨b'⟩).toFunctor.map rn.hom.snd := by
    have : eqToHom hsnd_nat = rn.hom.snd := hdisc_sub _ _
    rw [this]; rfl
  have hkn := hk_nat u m₀
  have htn : (P_O.ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd) =
      (tW.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd := by
    have ht2 : (tW.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj rx).snd =
        (P_O.ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj rx).snd) :=
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app t P_O.ι u.toLoc
        ((R.equiv b).obj rx).snd).trans (Category.comp_id _)
    have hinv_t : (t.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj rx).snd ≫
        (t.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd = 𝟙 _ :=
      ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app _).hom_inv_id
    let e := (Cat.Hom.toNatIso (tW.naturality u.toLoc)).app ((R.equiv b).obj rx).snd
    have hcomp : e.hom ≫ (P_O.ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app _) = 𝟙 _ := by
      change (tW.naturality u.toLoc).hom.toNatTrans.app _ ≫ _ = 𝟙 _
      rw [ht2, ← CategoryTheory.Functor.map_comp, hinv_t, CategoryTheory.Functor.map_id]
      rfl
    exact (Category.comp_id e.inv).symm.trans
      ((congrArg (e.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e.inv e.hom _).symm.trans
          ((congrArg (· ≫ _) e.inv_hom_id).trans (Category.id_comp _)))) |>.symm
  have hfst_b : schPt (IsOpenImmersion.lift ι (R.toSource.app b rv) (openSubpresheaf_mem R.toSource ι r) ≫ ι) =
      ((R.equiv b).obj rx).fst :=
    pt_injective (P := yoneda.obj U) (IsOpenImmersion.lift_fac ι _ (openSubpresheaf_mem R.toSource ι r))
  have hfst_b' : schPt (IsOpenImmersion.lift ι (R.toSource.app b' rv') (openSubpresheaf_mem R.toSource ι r') ≫ ι) =
      ((R.equiv b').obj rx').fst :=
    pt_injective (P := yoneda.obj U) (IsOpenImmersion.lift_fac ι _ (openSubpresheaf_mem R.toSource ι r'))
  have h2fp_k : (P_O.ι.app ⟨b'⟩).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} k t u).obj ((E b).obj x)).iso.hom) =
      eqToHom (hk_obj b' (u.unop ≫ m₀)) ≫
        (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
        (p.naturality u.toLoc).hom.toNatTrans.app (schPt (m₀ ≫ ι)) ≫
        (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map
          ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst_b) ≫ ((R.equiv b).obj rx).iso.hom) ≫
        (tW.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd := by
    rw [h2fp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hobj_b := openSubpresheafEquivObj_iso_hom P_O hPO_stack ι p k hk_obj t R b x
    change (P_O.ι.app ⟨b'⟩).toFunctor.map ((k.naturality u.toLoc).hom.toNatTrans.app (schPt m₀)) ≫
        (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map
          ((P_O.ι.app ⟨b⟩).toFunctor.map (openSubpresheafEquivObj P_O hPO_stack ι p k hk_obj t R b x).iso.hom) ≫
        (P_O.ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd) = _
    rw [hobj_b, htn, CategoryTheory.Functor.map_comp]
    simp only [← Category.assoc]
    rw [hkn]
    simp only [Category.assoc]
    rfl
  rw [h2, h2fp_k, ← Category.assoc]
  have hkm := hk_map' hlift_nat (eqToHom hfst_nat)
  have hnat_p := (Cat.Hom.toNatIso (p.naturality u.toLoc)).hom.naturality (eqToHom hfst_b)
  have hrn_w := rn.hom.w
  dsimp only [CategoryTheory.Functor.comp_obj] at hrn_w
  rw [h2fp] at hrn_w
  have hpfst : (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => schPt (z ≫ ι)) hlift_nat)) ≫
      (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
      (p.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom hfst_b)) =
      (p.app ⟨b'⟩).toFunctor.map (eqToHom hfst_b') ≫ (p.app ⟨b'⟩).toFunctor.map rn.hom.fst := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp]
    exact congrArg (p.app ⟨b'⟩).toFunctor.map (hdisc_sub _ _)
  calc ((P_O.ι.app ⟨b'⟩).toFunctor.map ((k.app ⟨b'⟩).toFunctor.map (eqToHom hfst_nat)) ≫
          eqToHom (hk_obj b' (u.unop ≫ m₀))) ≫
        (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
        (p.naturality u.toLoc).hom.toNatTrans.app (schPt (m₀ ≫ ι)) ≫
        (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map
          ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst_b) ≫ ((R.equiv b).obj rx).iso.hom) ≫
        (tW.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd
      = eqToHom (hk_obj b' m₀') ≫
        ((p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => schPt (z ≫ ι)) hlift_nat)) ≫
          (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
          ((p.naturality u.toLoc).hom.toNatTrans.app (schPt (m₀ ≫ ι)) ≫
            (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst_b)))) ≫
        ((Z.toSchPseudofunctor.map u.toLoc).toFunctor.map ((R.equiv b).obj rx).iso.hom ≫
          (tW.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd) := by
        rw [hkm, CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
    _ = eqToHom (hk_obj b' m₀') ≫
        ((p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => schPt (z ≫ ι)) hlift_nat)) ≫
          (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
          ((p.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom hfst_b)) ≫
            (p.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj rx).fst)) ≫
        ((Z.toSchPseudofunctor.map u.toLoc).toFunctor.map ((R.equiv b).obj rx).iso.hom ≫
          (tW.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd) := by
        congr 4
        exact hnat_p.symm
    _ = eqToHom (hk_obj b' m₀') ≫
        (p.app ⟨b'⟩).toFunctor.map (eqToHom hfst_b') ≫
        ((p.app ⟨b'⟩).toFunctor.map rn.hom.fst ≫
          (p.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj rx).fst ≫
          (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map ((R.equiv b).obj rx).iso.hom ≫
          (tW.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj rx).snd) := by
        have hstep :
            ((p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg (fun z => schPt (z ≫ ι)) hlift_nat)) ≫
              (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
              (p.app ⟨b'⟩).toFunctor.map (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom hfst_b))) =
            (p.app ⟨b'⟩).toFunctor.map (eqToHom hfst_b') ≫ (p.app ⟨b'⟩).toFunctor.map rn.hom.fst := hpfst
        simp only [← Category.assoc]
        congr 3
        simp only [Category.assoc]
        exact congrArg (eqToHom (hk_obj b' m₀') ≫ ·) hstep
    _ = (eqToHom (hk_obj b' m₀') ≫
          (p.app ⟨b'⟩).toFunctor.map (eqToHom hfst_b') ≫
          ((R.equiv b').obj rx').iso.hom) ≫ (tW.app ⟨b'⟩).toFunctor.map rn.hom.snd := by
        rw [hrn_w]
        simp only [Category.assoc]
        rfl

private lemma openSubpresheaf_spaceRep {Z : StackInGroupoids.{u}}
    (P_O : Z.toSchPseudofunctor.ObjectProperty) [P_O.IsClosedUnderMapObj]
    (hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology)
    {U U₀ T : Scheme.{u}} (ι : U₀ ⟶ U) [IsOpenImmersion ι]
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (k : StackInGroupoids.Hom (schemeStack U₀)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (hk_obj : ∀ (b : Scheme.{u}ᵒᵖ) (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) =
        (p.app ⟨b⟩).toFunctor.obj (schPt (m₀ ≫ ι)))
    (hk_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b'⟩).toFunctor.map ((k.naturality u.toLoc).hom.toNatTrans.app (schPt m₀)) ≫
        (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hk_obj b m₀)) =
      eqToHom (hk_obj b' (u.unop ≫ m₀)) ≫
        (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
        (p.naturality u.toLoc).hom.toNatTrans.app (schPt (m₀ ≫ ι)))
    (t : StackInGroupoids.Hom (schemeStack T)
      ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z P_O, hPO_stack⟩)
    (R : SpaceRep p (t.vcomp P_O.ι))
    (π : EtalePresentation R.space)
    (hπ : Etale (yoneda.preimage (π.a ≫ R.toBase)))
    (ht_range : ∀ y : T, StackPoints.ofScheme (t.vcomp P_O.ι) y ∈ StackPoints.ofScheme p '' Set.range ι) :
    ∃ R₀ : SpaceRep k t, HoldsViaSome @Etale R₀.toBase ∧ HoldsViaSome @Surjective R₀.toBase := by
  classical
  let tW : StackInGroupoids.Hom (schemeStack T) Z := t.vcomp P_O.ι
  let F₀ := openSubpresheaf R.toSource ι
  let incl : F₀ ⟶ R.space := openSubpresheafIncl R.toSource ι
  let h : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  let E₀ : π.U.Opens := ⟨h ⁻¹' Set.range ι, ι.isOpenEmbedding.isOpen_range.preimage h.continuous⟩
  obtain ⟨hF₀, a₀, ha₀_et, hπ₀a⟩ :=
    openSubpresheaf_isAlgebraicSpace_and_presentation R.isAlgebraicSpace R.toSource ι π
  let π₀ : EtalePresentation F₀ := ⟨(E₀ : Scheme.{u}), a₀, ha₀_et⟩
  let R₀ : SpaceRep k t :=
    { space := F₀
      isAlgebraicSpace := hF₀
      equiv := openSubpresheafEquivFunctor P_O hPO_stack ι p k hk_obj t R
      isEquivalence := openSubpresheafEquiv_isEquivalence P_O hPO_stack ι p k hk_obj t R
      naturality := fun u => openSubpresheafEquiv_naturality P_O hPO_stack ι p k hk_obj hk_nat t R u }
  have hR₀_toBase : R₀.toBase = incl ≫ R.toBase := by
    ext b r
    rfl
  have hcomp_eq : yoneda.preimage (π₀.a ≫ R₀.toBase) = E₀.ι ≫ g := by
    apply Functor.map_injective yoneda
    rw [yoneda.map_preimage, hR₀_toBase, ← Category.assoc, hπ₀a,
      Functor.map_comp, Category.assoc, yoneda.map_preimage]
  have hEt₀ : Etale (yoneda.preimage (π₀.a ≫ R₀.toBase)) := by
    rw [hcomp_eq]
    have : Etale g := hπ
    have : Etale E₀.ι := inferInstance
    infer_instance
  have hSurj₀ : Surjective (yoneda.preimage (π₀.a ≫ R₀.toBase)) := by
    rw [hcomp_eq]
    exact ⟨fun y => by
      have hypre : y ∈ StackPoints.ofScheme tW ⁻¹' (StackPoints.ofScheme p '' Set.range ι) := ht_range y
      rw [StackPoints.preimage_image_of_presentation p tW R π (Set.range ι)] at hypre
      obtain ⟨uπ, huπ, rfl⟩ := hypre
      exact ⟨⟨uπ, huπ⟩, rfl⟩⟩
  exact ⟨R₀,
    (holdsViaSome_iff_exists (P := @Etale) (q := R₀.toBase)).2 ⟨π₀, hEt₀⟩,
    (holdsViaSome_iff_exists (P := @Surjective) (q := R₀.toBase)).2 ⟨π₀, hSurj₀⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The dense open atlas in a birational chart factors through a dense open substack of the
target, as an étale surjective atlas. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_open_locus"]
theorem normalization_from_coarse_affine_birational_open_locus {B : Scheme.{u}}
    [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (S : StackOver B)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (U₀ : Scheme.{u}) (ι : U₀ ⟶ U)
    (hιOpen : IsOpenImmersion ι) (hιDense : DenseRange ι)
    (_R : SpaceRep ν.left ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p))
    (_hRiso : IsIso _R.toBase) :
    ∃ (V : StackOver B) (j : StackOver.Hom V (W.W.toStackOver X)),
      dmStackOpenImmersion (W.W.toStackOver X) V j ∧
        (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
          dmFiniteTypeProperStacks.pointsTopology V.X
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology W.W.toStack
        ∃ f : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points W.W.toStack,
          Continuous f ∧
            (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
              f (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
                dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                  (t.vcomp j.left) s) ∧
            DenseRange f) ∧
        ∃ k : StackInGroupoids.Hom (schemeStack U₀) V.X,
          IsRepresentableWith (HoldsViaSome @Etale) k ∧
            IsRepresentableWith (HoldsViaSome @Surjective) k ∧
            k.vcomp j.left =
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p := by
  classical
  have : IsOpenImmersion ι := hιOpen
  -- Basic `StackPoints.ofObj` lemmas
  have hofObj_iso : ∀ {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
      {x y : Z.toSchPseudofunctor.obj (.mk (op T))}, Nonempty (x ≅ y) →
      ∀ s : T, StackPoints.ofObj x s = StackPoints.ofObj y s := by
    intro Z T x y ⟨e⟩ s
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Z.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
      ((Z.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e)
  have hofObj_map : ∀ {Z : StackInGroupoids.{u}} {T' T : Scheme.{u}} (g : T' ⟶ T)
      (x : Z.toSchPseudofunctor.obj (.mk (op T))) (s' : T'),
      StackPoints.ofObj ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) s' =
        StackPoints.ofObj x (g s') := by
    intro Z T' T g x s'
    let L := Spec (T'.residueField s')
    let c₁ : L ⟶ T' := T'.fromSpecResidueField s'
    let c₂ : Spec (T.residueField (g s')) ⟶ T := T.fromSpecResidueField (g s')
    let j : L ⟶ Spec (T.residueField (g s')) := Spec.map (g.residueFieldMap s')
    have hcomm : c₁ ≫ g = j ≫ c₂ :=
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s').symm
    refine Quot.sound ⟨L, ⟨T'.residueField s', Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 L, j, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫
      ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp g.op.toLoc c₁.op.toLoc)).symm.app x) ≪≫
      eqToIso (congrArg (fun (u : L ⟶ T) =>
        (Z.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj x) hcomm) ≪≫
      (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp c₂.op.toLoc j.op.toLoc)).app x
  have hofObj_ofScheme : ∀ {Z : StackInGroupoids.{u}} {T S' : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) Z) (h : S' ⟶ T) (s : S'),
      StackPoints.ofObj ((t.app (.mk (op S'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨h⟩⟩)) s =
        StackPoints.ofScheme t (h s) := by
    intro Z T S' t h s
    have hpt : (show (schemeStack T).toSchPseudofunctor.obj (.mk (op S')) from ⟨⟨h⟩⟩) =
        ((schemeStack T).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) := by
      apply pt_injective (P := yoneda.obj T)
      change h = h ≫ 𝟙 T
      exact (Category.comp_id h).symm
    have hiso : (t.app (.mk (op S'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨h⟩⟩) ≅
        (Z.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
      eqToIso (congrArg (t.app (.mk (op S'))).toFunctor.obj hpt) ≪≫
        (Cat.Hom.toNatIso (t.naturality h.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    exact (hofObj_iso ⟨hiso⟩ s).trans (hofObj_map h _ s)
  have hofObj_field : ∀ {Z : StackInGroupoids.{u}} {S' : Scheme.{u}} (hS' : IsSpecOfField S')
      (x : Z.toSchPseudofunctor.obj (.mk (op S'))) (s : S'),
      StackPoints.ofObj x s = Quot.mk _ ⟨S', hS', x⟩ := by
    intro Z S' hS' x s
    let L := Spec (S'.residueField s)
    refine Quot.sound ⟨L, ⟨S'.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 L, S'.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op L)))).app _
  have hdisc_sub : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (m₁ m₂ : x ⟶ y),
      m₁ = m₂ := by
    intro P b x y m₁ m₂
    cases b with | op b => exact Subsingleton.elim _ _
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G) (g : H.StrongTrans G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  -- Step 1: Define the open image `O = p(U₀) ⊆ |W|` and prove openness & density
  let p₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p
  let O : Set (StackPoints W.W.toStack) :=
    StackPoints.ofScheme p '' Set.range ι
  have hO_open : @IsOpen _ (StackPoints.instTopologicalSpace W.W.toStack) O := by
    change @IsOpen _
      (⨆ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack),
        TopologicalSpace.coinduced (StackPoints.ofScheme t) inferInstance) O
    rw [isOpen_iSup_iff]
    intro T
    rw [isOpen_iSup_iff]
    intro t
    rw [isOpen_coinduced]
    obtain ⟨R, hR⟩ := hpEt.2.2 T t
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Etale) (q := R.toBase)).mp hR
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    have : UniversallyOpen (yoneda.preimage (π.a ≫ R.toBase)) := UniversallyOpen.of_flat _
    rw [StackPoints.preimage_image_of_presentation p t R π (Set.range ι)]
    exact (yoneda.preimage (π.a ≫ R.toBase)).isOpenMap _
      (ι.isOpenEmbedding.isOpen_range.preimage (yoneda.preimage (π.a ≫ R.toSource)).continuous)
  have hU_nonempty : Nonempty U := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack))
    refine Quot.inductionOn w₀ ?_
    rintro ⟨S₀, hS₀, x₀⟩
    obtain ⟨K, hK, ⟨eS⟩⟩ := hS₀
    let : Field K := hK.toField
    let s₀ : S₀ := eS.inv (default : Spec (CommRingCat.of K))
    let t₀ : StackInGroupoids.Hom (schemeStack S₀) W.W.toStack :=
      (StackInGroupoids.yonedaEquiv S₀ W.W.toStack).inverse.obj x₀
    obtain ⟨R₀, hR₀⟩ := hpSurj.2.2 S₀ t₀
    obtain ⟨π₀, hπ₀⟩ := (holdsViaSome_iff_exists (P := @Surjective) (q := R₀.toBase)).mp hR₀
    obtain ⟨uπ, _⟩ := hπ₀.1 s₀
    exact ⟨(yoneda.preimage (π₀.a ≫ R₀.toSource)) uπ⟩
  have hO_nonempty : O.Nonempty := by
    obtain ⟨u⟩ := hU_nonempty
    obtain ⟨_, _, u₀, rfl⟩ := hιDense.inter_open_nonempty Set.univ isOpen_univ ⟨u, trivial⟩
    exact ⟨StackPoints.ofScheme p (ι u₀), ⟨ι u₀, ⟨u₀, rfl⟩, rfl⟩⟩
  have hO_dense : @Dense _ (StackPoints.instTopologicalSpace W.W.toStack) O := by
    let : TopologicalSpace (StackPoints W.W.toStack) :=
      StackPoints.instTopologicalSpace W.W.toStack
    have : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
    rw [dense_iff_inter_open]
    intro G hG hGne
    have hpre : IsPreirreducible (Set.univ : Set (StackPoints W.W.toStack)) :=
      PreirreducibleSpace.isPreirreducible_univ
    obtain ⟨x, -, hxG, hxO⟩ := hpre G O hG hO_open
      (by simpa using hGne) (by simpa using hO_nonempty)
    exact ⟨x, hxG, hxO⟩
  -- Step 2: Construct the full open substack `V` cut out by `O`
  let P_O : W.W.toStack.toSchPseudofunctor.ObjectProperty :=
    ⟨fun T x => ∀ s : T.as.unop, StackPoints.ofObj x s ∈ O⟩
  have hPO_iso : P_O.IsClosedUnderIsomorphisms := by
    refine ⟨fun T => ⟨fun {x y} e hx s => ?_⟩⟩
    rw [← hofObj_iso ⟨e⟩ s]
    exact hx s
  have hPO_map : P_O.IsClosedUnderMapObj := by
    refine ⟨fun {T T'} x hx g s' => ?_⟩
    change StackPoints.ofObj ((W.W.toStack.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.obj x) s' ∈ O
    rw [hofObj_map g.as.unop x s']
    exact hx (g.as.unop s')
  have hPO_local : HodgeAtoms.SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology P_O := by
    intro T x R hR hx s
    obtain ⟨T', g, hg, s', rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR s
    rw [← hofObj_map g x s']
    exact hx g hg s'
  have hPO_stack : P_O.fullsubcategory.IsStack Scheme.fppfTopology :=
    (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S' => W.W.toStack.isGroupoid S'.unop) P_O).mpr hPO_local
  let V_X : StackInGroupoids.{u} :=
    ⟨P_O.fullsubcategory, objectProperty_fullsubcategory_isGroupoid W.W.toStack P_O, hPO_stack⟩
  let V : StackOver B :=
    ⟨V_X, Pseudofunctor.StrongTrans.vcomp P_O.ι (W.W.toStackOver X).toBase⟩
  let j : StackOver.Hom V (W.W.toStackOver X) :=
    StackOver.Hom.mk' P_O.ι (fun _ _ => rfl)
  -- Step 3: `j.left` is a representable open immersion
  have h_rep_open_witness : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack),
      let Vset : Set T := (fun s : T => StackPoints.ofScheme t s) ⁻¹' O
      ∃ (hVopen : IsOpen Vset),
        let VT : T.Opens := ⟨Vset, hVopen⟩
        ∃ R : SpaceRep P_O.ι t,
          ∃ e : R.space ≅ yoneda.obj (VT : Scheme.{u}),
            e.inv ≫ R.toBase = yoneda.map VT.ι := by
    intro T t
    dsimp only
    have hVopen : IsOpen ((fun s : T => StackPoints.ofScheme t s) ⁻¹' O) := by
      have h1 : @IsOpen _
          (⨆ (U' : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U') W.W.toStack),
            TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance) O := hO_open
      rw [isOpen_iSup_iff] at h1
      have h2 := h1 T
      rw [isOpen_iSup_iff] at h2
      have h3 := h2 t
      rwa [isOpen_coinduced] at h3
    let VT : T.Opens := ⟨(fun s : T => StackPoints.ofScheme t s) ⁻¹' O, hVopen⟩
    refine ⟨hVopen, ?_⟩
    let mkV : ∀ {b : Scheme.{u}ᵒᵖ}, (unop b ⟶ (VT : Scheme.{u})) →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (VT : Scheme.{u}))).obj ⟨b⟩ :=
      fun {b} g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (unop b ⟶ (VT : Scheme.{u}))))
    let mkT : ∀ {b : Scheme.{u}ᵒᵖ}, (unop b ⟶ T) →
        (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      fun {b} g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (unop b ⟶ T)))
    have hmem : ∀ {b : Scheme.{u}ᵒᵖ} (g : unop b ⟶ (VT : Scheme.{u})),
        P_O.prop ⟨b⟩ ((t.app ⟨b⟩).toFunctor.obj (mkT (g ≫ VT.ι))) := by
      intro b g s
      cases b with | op b =>
      change StackPoints.ofObj ((t.app (.mk (op b))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b ⟶ T)) from ⟨⟨g ≫ VT.ι⟩⟩)) s ∈ O
      rw [hofObj_ofScheme t (g ≫ VT.ι) s]
      have hrange : (g ≫ VT.ι) s ∈ Set.range VT.ι := ⟨g s, rfl⟩
      rw [Scheme.Opens.range_ι] at hrange
      exact hrange
    let E (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (VT : Scheme.{u}))).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (P_O.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun g =>
          let h := pt (yoneda.obj (VT : Scheme.{u})) g ≫ VT.ι
          ⟨⟨(t.app ⟨b⟩).toFunctor.obj (mkT h), hmem (pt (yoneda.obj (VT : Scheme.{u})) g)⟩,
            mkT h, Iso.refl _⟩
        map := fun {g₁ g₂} m =>
          eqToHom (congrArg (fun g : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (VT : Scheme.{u}))).obj ⟨b⟩ =>
            let h := pt (yoneda.obj (VT : Scheme.{u})) g ≫ VT.ι
            (⟨⟨(t.app ⟨b⟩).toFunctor.obj (mkT h), hmem (pt (yoneda.obj (VT : Scheme.{u})) g)⟩,
              mkT h, Iso.refl _⟩ :
              Limits.CategoricalPullback (P_O.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))
            (pt_injective (P := yoneda.obj (VT : Scheme.{u})) (hom_eq (yoneda.obj (VT : Scheme.{u})) m)))
        map_id := fun _ => by simp
        map_comp := fun _ _ => by simp }
    have hE_equiv : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := by
      intro b
      have : (E b).Faithful := ⟨fun {g₁ g₂} m₁ m₂ _ => hdisc_sub m₁ m₂⟩
      have : (E b).Full := ⟨fun {g₁ g₂} φ => by
        have hcomp : pt (yoneda.obj (VT : Scheme.{u})) g₁ ≫ VT.ι =
            pt (yoneda.obj (VT : Scheme.{u})) g₂ ≫ VT.ι :=
          hom_eq (yoneda.obj T) φ.snd
        have heq_pt : pt (yoneda.obj (VT : Scheme.{u})) g₁ =
            pt (yoneda.obj (VT : Scheme.{u})) g₂ :=
          (cancel_mono VT.ι).mp hcomp
        have heq : g₁ = g₂ := pt_injective (P := yoneda.obj (VT : Scheme.{u})) heq_pt
        subst heq
        refine ⟨𝟙 g₁, ?_⟩
        apply Limits.CategoricalPullback.hom_ext
        · apply ObjectProperty.hom_ext
          have hw := φ.w
          have hsnd : φ.snd = 𝟙 _ := hdisc_sub _ _
          rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
          have hw' : φ.fst.hom = 𝟙 _ := by
            simp only [E, Iso.refl_hom] at hw
            erw [Category.comp_id] at hw
            exact hw
          refine Eq.trans ?_ hw'.symm
          simp [E]; rfl
        · exact hdisc_sub _ _⟩
      have : (E b).EssSurj := ⟨fun c => by
        cases b with | op b =>
        let h : b ⟶ T := pt (yoneda.obj T) c.snd
        have hth : P_O.prop ⟨op b⟩ ((t.app ⟨op b⟩).toFunctor.obj c.snd) :=
          haveI := hPO_iso.isClosedUnderIsomorphisms ⟨op b⟩
          (P_O.prop ⟨op b⟩).prop_of_iso c.iso c.fst.property
        have hrange : Set.range h ⊆ Set.range VT.ι := by
          rintro _ ⟨s, rfl⟩
          rw [Scheme.Opens.range_ι]
          have hcs : c.snd = mkT (b := op b) h := pt_injective (P := yoneda.obj T) rfl
          have hs := hth s
          rw [hcs] at hs
          change StackPoints.ofObj ((t.app (.mk (op b))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b ⟶ T)) from ⟨⟨h⟩⟩)) s ∈ O at hs
          rw [hofObj_ofScheme t h s] at hs
          exact hs
        let g : b ⟶ (VT : Scheme.{u}) := IsOpenImmersion.lift VT.ι h hrange
        have hg : g ≫ VT.ι = h := IsOpenImmersion.lift_fac VT.ι h hrange
        have hcs : mkT (b := op b) (g ≫ VT.ι) = c.snd :=
          pt_injective (P := yoneda.obj T) hg
        refine ⟨mkV (b := op b) g, ⟨Limits.CategoricalPullback.mkIso ?_ ?_ ?_⟩⟩
        · exact ObjectProperty.isoMk _
            (eqToIso (congrArg (t.app ⟨op b⟩).toFunctor.obj hcs) ≪≫ c.iso.symm)
        · exact eqToIso hcs
        · change (eqToHom (congrArg (t.app ⟨op b⟩).toFunctor.obj hcs) ≫ c.iso.inv) ≫
              c.iso.hom = 𝟙 _ ≫ (t.app ⟨op b⟩).toFunctor.map (eqToHom hcs)
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp, eqToHom_map]⟩
      exact { }
    have hnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (VT : Scheme.{u}))).map u.toLoc).toFunctor ⋙ E b' ≅
          E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P_O.ι t u := by
      intro b b' u
      refine NatIso.ofComponents (fun g => ?_) (fun {g₁ g₂} m => by
        have hm : g₁ = g₂ :=
          pt_injective (P := yoneda.obj (VT : Scheme.{u})) (hom_eq (yoneda.obj (VT : Scheme.{u})) m)
        subst hm
        have hm' : m = 𝟙 g₁ := hdisc_sub _ _
        subst hm'
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id])
      let g0 : unop b ⟶ (VT : Scheme.{u}) := pt (yoneda.obj (VT : Scheme.{u})) g
      have hassoc : mkT (b := b') ((u.unop ≫ g0) ≫ VT.ι) =
          ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (mkT (b := b) (g0 ≫ VT.ι)) :=
        pt_injective (P := yoneda.obj T) (Category.assoc u.unop g0 VT.ι)
      refine Limits.CategoricalPullback.mkIso ?_ ?_ ?_
      · exact ObjectProperty.isoMk _
          (eqToIso (congrArg (t.app ⟨b'⟩).toFunctor.obj hassoc) ≪≫
            (Cat.Hom.toNatIso (t.naturality u.toLoc)).app (mkT (b := b) (g0 ≫ VT.ι)))
      · exact eqToIso hassoc
      · change (eqToHom (congrArg (t.app ⟨b'⟩).toFunctor.obj hassoc) ≫
            (t.naturality u.toLoc).hom.toNatTrans.app (mkT (b := b) (g0 ≫ VT.ι))) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P_O.ι t u).obj ((E b).obj g)).iso.hom =
          𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (eqToHom hassoc)
        have hiso_tfp : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P_O.ι t u).obj ((E b).obj g)).iso.hom =
            (t.naturality u.toLoc).inv.toNatTrans.app (mkT (b := b) (g0 ≫ VT.ι)) := by
          rw [h2fp]
          change 𝟙 _ ≫ (W.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app (mkT (b := b) (g0 ≫ VT.ι)) = _
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
        rw [hiso_tfp]
        have hcancel : (t.naturality u.toLoc).hom.toNatTrans.app (mkT (b := b) (g0 ≫ VT.ι)) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app (mkT (b := b) (g0 ≫ VT.ι)) = 𝟙 _ :=
          ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app (mkT (b := b) (g0 ≫ VT.ι))).hom_inv_id
        exact (Category.assoc _ _ _).trans ((congrArg _ hcancel).trans
          ((Category.comp_id _).trans (by rw [Category.id_comp, eqToHom_map])))
    let R : SpaceRep P_O.ι t :=
      { space := yoneda.obj (VT : Scheme.{u})
        isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _
        equiv := E
        isEquivalence := hE_equiv
        naturality := hnat }
    refine ⟨R, Iso.refl _, ?_⟩
    ext b g
    simp [R, SpaceRep.toBase, E, pt]; rfl
  have h_rep_open :
      representableOpenImmersion W.W.toStack.toSchPseudofunctor V.X.toSchPseudofunctor j.left := by
    refine ⟨fun S' => V.X.isGroupoid S', fun S' => W.W.toStack.isGroupoid S', fun T t => ?_⟩
    obtain ⟨hVopen, R, e, he⟩ := h_rep_open_witness T t
    let VT : T.Opens := ⟨(fun s : T => StackPoints.ofScheme t s) ⁻¹' O, hVopen⟩
    refine ⟨R, VT, e, ?_⟩
    have hpre : yoneda.preimage (e.inv ≫ R.toBase) = VT.ι := by
      rw [he]
      exact yoneda.preimage_map VT.ι
    exact hpre.symm ▸ (inferInstance : IsOpenImmersion VT.ι)
  -- Step 4: `W` and `V` are DM, separated, and of finite type over `B`
  have hW_props := closedSubstack_inherits_stack_properties X W
  have hV_props : IsDeligneMumford V.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack V ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack V := by
    obtain ⟨hV_diag, hV_sep_of_alg⟩ :=
      @fullSubstack_diag_and_separated B (W.W.toStackOver X) P_O hPO_iso hPO_map hPO_stack hW_props.2.1
    obtain ⟨U₁, p₁, hEt₁, hSurj₁⟩ := hW_props.1.exists_etale_atlas
    obtain ⟨hV₀open, R₀, e₀, he₀⟩ := h_rep_open_witness U₁ p₁
    let V₀ : U₁.Opens := ⟨(fun s : U₁ => StackPoints.ofScheme p₁ s) ⁻¹' O, hV₀open⟩
    obtain ⟨pV, _, hrepV⟩ := @fullSubstack_pullback_atlas B (W.W.toStackOver X) P_O hPO_iso hPO_map
      hPO_stack U₁ V₀ p₁ V₀.ι R₀ e₀ he₀
    have hEtV : IsRepresentableWith (HoldsViaSome @Etale) pV := hrepV _ hEt₁
    have hSurjV : IsRepresentableWith (HoldsViaSome @Surjective) pV := hrepV _ hSurj₁
    have hAlgV : IsAlgebraicStack V.X :=
      ⟨hV_diag, ⟨{
        U := V₀
        map := pV
        isSmooth := ⟨hEtV.1, hEtV.2.1, fun T t => by
          obtain ⟨R, π, hπ⟩ := hEtV.2.2 T t
          exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
        isSurjective := hSurjV }⟩⟩
    have hdmV : IsDeligneMumford V.X := ⟨hAlgV, V₀, pV, hEtV, hSurjV⟩
    have hsepV : dmFiniteTypeProperStacks.IsSeparatedStack V := hV_sep_of_alg hAlgV
    obtain ⟨_, A, hqcA, hlftA⟩ := hW_props.2.2
    obtain ⟨hV₁open, R₁, e₁, he₁⟩ := h_rep_open_witness A.U A.map
    let V₁ : A.U.Opens := ⟨(fun s : A.U => StackPoints.ofScheme A.map s) ⁻¹' O, hV₁open⟩
    obtain ⟨pAV, hstrAV, hrepAV⟩ := @fullSubstack_pullback_atlas B (W.W.toStackOver X) P_O hPO_iso
      hPO_map hPO_stack A.U V₁ A.map V₁.ι R₁ e₁ he₁
    let AV : SmoothAtlas V.X.toSchPseudofunctor :=
      { U := V₁
        map := pAV
        isSmooth := hrepAV _ A.isSmooth
        isSurjective := hrepAV _ A.isSurjective }
    have hstrAV' : V.str ((pAV.app (.mk (op (V₁ : Scheme.{u})))).toFunctor.obj
        (show ULift.{u + 1} (Discrete ((V₁ : Scheme.{u}) ⟶ (V₁ : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩)) =
        V₁.ι ≫ (W.W.toStackOver X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := hstrAV
    have hNoethA : IsLocallyNoetherian A.U := by
      let fA : A.U ⟶ B := (W.W.toStackOver X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
      have : LocallyOfFiniteType fA := hlftA
      exact LocallyOfFiniteType.isLocallyNoetherian fA
    have hqcV₁ : QuasiCompact V₁.ι := inferInstance
    have hftV : dmFiniteTypeProperStacks.IsFiniteTypeStack V := by
      refine ⟨hAlgV, AV, ?_, ?_⟩
      · change QuasiCompact (V.str ((pAV.app (.mk (op (V₁ : Scheme.{u})))).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((V₁ : Scheme.{u}) ⟶ (V₁ : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩)))
        rw [hstrAV']
        have : QuasiCompact V₁.ι := hqcV₁
        have : QuasiCompact ((W.W.toStackOver X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hqcA
        infer_instance
      · change LocallyOfFiniteType (V.str ((pAV.app (.mk (op (V₁ : Scheme.{u})))).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((V₁ : Scheme.{u}) ⟶ (V₁ : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩)))
        rw [hstrAV']
        have : LocallyOfFiniteType V₁.ι := inferInstance
        have : LocallyOfFiniteType ((W.W.toStackOver X).str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hlftA
        infer_instance
    exact ⟨hdmV, hsepV, hftV⟩
  -- Step 5: Continuous map `f : |V| → |W|` with dense range `O`
  let f : StackPoints V.X → StackPoints W.W.toStack :=
    Quot.map (fun a => ⟨a.S, a.isSpecOfField, a.x.obj⟩) (by
      rintro a b ⟨L, hL, j₁, j₂, ⟨e⟩⟩
      exact ⟨L, hL, j₁, j₂, ⟨(P_O.prop _).ι.mapIso e⟩⟩)
  have hf_compat : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T (t.vcomp j.left) s :=
    fun _ _ _ => rfl
  have hf_cont : @Continuous _ _
      (StackPoints.instTopologicalSpace V.X)
      (StackPoints.instTopologicalSpace W.W.toStack) f := by
    let : TopologicalSpace (StackPoints V.X) := StackPoints.instTopologicalSpace V.X
    let : TopologicalSpace (StackPoints W.W.toStack) := StackPoints.instTopologicalSpace W.W.toStack
    rw [continuous_def]
    intro G hG
    change @IsOpen _
      (⨆ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X),
        TopologicalSpace.coinduced (StackPoints.ofScheme t) inferInstance) (f ⁻¹' G)
    rw [isOpen_iSup_iff]
    intro T
    rw [isOpen_iSup_iff]
    intro t
    rw [isOpen_coinduced]
    have h1 : @IsOpen _
        (⨆ (U' : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U') W.W.toStack),
          TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance) G := hG
    rw [isOpen_iSup_iff] at h1
    have h2 := h1 T
    rw [isOpen_iSup_iff] at h2
    have h3 := h2 (t.vcomp j.left)
    rw [isOpen_coinduced] at h3
    exact h3
  have hf_range : Set.range f = O := by
    ext w
    constructor
    · rintro ⟨q, rfl⟩
      refine Quot.inductionOn q ?_
      rintro ⟨S', hS', y⟩
      obtain ⟨K, hK, ⟨eS⟩⟩ := hS'
      let : Field K := hK.toField
      let s₀ : S' := eS.inv (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
      have hEq := hofObj_field (Z := W.W.toStack) ⟨K, hK, ⟨eS⟩⟩ y.obj s₀
      change Quot.mk _ ⟨S', ⟨K, hK, ⟨eS⟩⟩, y.obj⟩ ∈ O
      rw [← hEq]
      exact y.property s₀
    · intro hw
      revert hw
      refine Quot.inductionOn w ?_
      rintro ⟨S', hS', x⟩ hw
      have hx : P_O.prop (.mk (op S')) x := by
        intro s
        rw [hofObj_field hS' x s]
        exact hw
      exact ⟨Quot.mk _ ⟨S', hS', ⟨x, hx⟩⟩, rfl⟩
  have hf_dense :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      DenseRange f := by
    change @Dense _ (StackPoints.instTopologicalSpace W.W.toStack) (Set.range f)
    rw [hf_range]
    exact hO_dense
  -- Step 6: Lift `p₀ = ι ∘ p : U₀ ⟶ W` to `k : U₀ ⟶ V`, and show `k` is étale and surjective
  have hmem₀ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack U₀).toSchPseudofunctor.obj T),
      P_O.prop T ((p₀.app T).toFunctor.obj w) := by
    intro T w s
    cases T with | mk T =>
    cases T with | op T =>
    let m : T ⟶ U₀ := pt (yoneda.obj U₀) w
    have hw_eq : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).app (.mk (op T))).toFunctor.obj w =
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨m ≫ ι⟩⟩) := by
      rcases w with ⟨⟨w⟩⟩
      rfl
    change StackPoints.ofObj ((p.app (.mk (op T))).toFunctor.obj
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).app (.mk (op T))).toFunctor.obj w)) s ∈ O
    rw [hw_eq, hofObj_ofScheme p (m ≫ ι) s, Scheme.Hom.comp_apply]
    exact ⟨ι (m s), ⟨m s, rfl⟩, rfl⟩
  let k : StackInGroupoids.Hom (schemeStack U₀) V.X :=
    fullSubstackLift P_O hPO_stack p₀ hmem₀
  have hk_comp : k.vcomp j.left = p₀ :=
    fullSubstackLift_vcomp_ι P_O hPO_stack p₀ hmem₀
  -- Show `k` is representable étale and representable surjective via open subpresheaf of `U ×_W T`
  have hk_obj : ∀ (b : Scheme.{u}ᵒᵖ) (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b⟩).toFunctor.obj ((k.app ⟨b⟩).toFunctor.obj (schPt m₀)) =
        (p.app ⟨b⟩).toFunctor.obj (schPt (m₀ ≫ ι)) :=
    fun _ _ => rfl
  have hk_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (m₀ : b.unop ⟶ U₀),
      (P_O.ι.app ⟨b'⟩).toFunctor.map ((k.naturality u.toLoc).hom.toNatTrans.app (schPt m₀)) ≫
        (W.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hk_obj b m₀)) =
      eqToHom (hk_obj b' (u.unop ≫ m₀)) ≫
        (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
        (p.naturality u.toLoc).hom.toNatTrans.app (schPt (m₀ ≫ ι)) := by
    intro b b' u m₀
    rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id]
    have hmor : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).naturality u.toLoc).hom.toNatTrans.app
          (schPt m₀) =
        eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι)) :=
      hdisc_sub _ _
    have hp0 : (p₀.naturality u.toLoc).hom.toNatTrans.app (schPt m₀) =
        (p.app ⟨b'⟩).toFunctor.map (eqToHom (congrArg schPt (Category.assoc u.unop m₀ ι))) ≫
          (p.naturality u.toLoc).hom.toNatTrans.app (schPt (m₀ ≫ ι)) :=
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)) p u.toLoc (schPt m₀)).trans
        (by rw [hmor]; rfl)
    exact (Category.comp_id _).trans (hp0.trans (Category.id_comp _).symm)
  have hk_rep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X),
      ∃ R₀ : SpaceRep k t, HoldsViaSome @Etale R₀.toBase ∧ HoldsViaSome @Surjective R₀.toBase := by
    intro T t
    let tW : StackInGroupoids.Hom (schemeStack T) W.W.toStack := t.vcomp j.left
    obtain ⟨R, hR⟩ := hpEt.2.2 T tW
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Etale) (q := R.toBase)).mp hR
    exact openSubpresheaf_spaceRep P_O hPO_stack ι p k hk_obj hk_nat t R π hπ fun y =>
      ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).property y
  have hk_et : IsRepresentableWith (HoldsViaSome @Etale) k :=
    ⟨fun S' => (schemeStack U₀).isGroupoid S', fun S' => V.X.isGroupoid S', fun T t =>
      let ⟨R₀, hEt₀, _⟩ := hk_rep T t
      ⟨R₀, hEt₀⟩⟩
  have hk_surj : IsRepresentableWith (HoldsViaSome @Surjective) k :=
    ⟨fun S' => (schemeStack U₀).isGroupoid S', fun S' => V.X.isGroupoid S', fun T t =>
      let ⟨R₀, _, hSurj₀⟩ := hk_rep T t
      ⟨R₀, hSurj₀⟩⟩
  refine ⟨V, j, ⟨hW_props.1, hV_props.1, hW_props.2.1, hV_props.2.1,
    hW_props.2.2, hV_props.2.2, h_rep_open⟩,
    ⟨f, hf_cont, hf_compat, hf_dense⟩,
    ⟨k, hk_et, hk_surj, hk_comp⟩⟩

end HodgeAtoms.Stack.IntegralSubstack
