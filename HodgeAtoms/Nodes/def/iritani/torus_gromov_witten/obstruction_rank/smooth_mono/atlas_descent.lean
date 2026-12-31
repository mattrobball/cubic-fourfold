module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Presentation

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Every object of the small étale site of an algebraic space `X` is covered by an étale-surjective
morphism from a chart pulled back along an étale atlas `a : U ⟶ X`. -/
private theorem etaleAtlas_chart_cover_mono
    (X : AlgSpace.{u}) {U : Scheme.{u}} (a : yoneda.obj U ⟶ X.obj) (ha : EtaleAtlas a) :
    let p : AlgSpace.ofScheme.obj U ⟶ X := ObjectProperty.homMk a
    let pm : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U)) (ofAlgSpace X) := SpaceMap p
    let hp : IsRepresentableWith (HoldsViaSome @Etale) pm :=
      (isEtaleSpaceHom_iff p).1 (isEtaleSpaceHom_of_etaleAtlas p ha)
    ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor,
      ∃ (W' : AlgebraicSpaceEtaleObject (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor)
        (g : (etalePostcompFunctor pm hp).obj W' ⟶ W),
        Sieve.generate (Presieve.singleton g) ∈
          etaleTopology (ofAlgSpace X).toSchPseudofunctor W := by
  intro p pm hp W
  have hX := algebraicSpace_isDeligneMumford X
  let Z : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U, pm, hp⟩
  have hC_alg : IsAlgebraicSpace (chartFibrePresheaf W Z) :=
    chartFibrePresheaf_isAlgebraicSpace (ofAlgSpace X) hX W Z
  have hp1_et : IsEtaleSpaceHom
      (ObjectProperty.homMk (chartFibreFst W Z) : ⟨chartFibrePresheaf W Z, hC_alg⟩ ⟶ W.V) :=
    chartFibreFst_isEtale W Z hC_alg
  have hC_et : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf W Z, hC_alg⟩).toSchPseudofunctor ⟶
          (ofAlgSpace X).toSchPseudofunctor from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst W Z) ≫ W.v) :=
    compositionRepresentableEtale _ W.v ((isEtaleSpaceHom_iff _).1 hp1_et) W.isEtale
  let C : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    chartFibreObject hC_alg hC_et
  let p₁ : C ⟶ W := chartFibreProj₁ hC_alg hC_et
  let p₂ : C ⟶ Z := chartFibreProj₂ hC_alg hC_et
  have hp₂_et : IsEtaleSpaceHom p₂.φ := etaleSiteHom_isEtale (ofAlgSpace X) hX p₂
  let W' : AlgebraicSpaceEtaleObject (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor :=
    ⟨C.V, HodgeAtoms.Stack.ofPresheafHom p₂.φ.hom, (isEtaleSpaceHom_iff _).1 hp₂_et⟩
  have hsub : ∀ {T : Scheme.{u}ᵒᵖ} {x y : (ofAlgSpace X).toSchPseudofunctor.obj ⟨T⟩}
      (f₁ f₂ : x ⟶ y), f₁ = f₂ :=
    fun _ _ => Discrete.hom_eq
  let W'exp : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    ⟨W'.V, W'.v.vcomp pm, compositionRepresentableEtale W'.v pm W'.isEtale hp⟩
  let isoExp : W'exp ≅ C :=
    { hom := EtaleSiteHom.ofComponents (𝟙 C.V) (fun T x => (p₂.α T x).symm)
        (fun {_ _} _ _ => hsub _ _)
      inv := EtaleSiteHom.ofComponents (𝟙 C.V) (fun T x => p₂.α T x)
        (fun {_ _} _ _ => hsub _ _)
      hom_inv_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun _ _ => heq_of_eq (hsub _ _))
      inv_hom_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun _ _ => heq_of_eq (hsub _ _)) }
  let isoW' : (etalePostcompFunctor pm hp).obj W' ≅ C :=
    eqToIso (etalePostcompFunctor_obj pm hp W') ≪≫ isoExp
  let g : (etalePostcompFunctor pm hp).obj W' ⟶ W := isoW'.hom ≫ p₁
  refine ⟨W', g, Precoverage.generate_mem_toGrothendieck ⟨?_, ?_⟩⟩
  · rintro A f ⟨⟩
    exact etaleSiteHom_isEtale (ofAlgSpace X) hX g
  · intro x
    let wX : W.V.obj ⟶ X.obj :=
      { app := fun T => ↾fun z => pt X.obj (T := T.unop) ((W.v.app ⟨T⟩).toFunctor.obj ⟨⟨z⟩⟩)
        naturality := fun {T T'} u => by
          ext z
          exact hom_eq X.obj (T := T'.unop) ((W.v.naturality u.toLoc).hom.toNatTrans.app ⟨⟨z⟩⟩) }
    have hPB : IsPullback (chartFibreFst W Z) (chartFibreSnd W Z) wX a := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk (chartFibreFst W Z) (chartFibreSnd W Z) (by
          ext T z
          exact hom_eq X.obj (T := T.unop) z.iso.hom)) fun s => ?_)
      have hcomm : ∀ (T : Scheme.{u}ᵒᵖ) (y : s.pt.obj T),
          pt X.obj (T := T.unop) ((W.v.app ⟨T⟩).toFunctor.obj ⟨⟨s.fst.app T y⟩⟩) =
            a.app T (s.snd.app T y) :=
        fun T y => ConcreteCategory.congr_hom (NatTrans.congr_app s.condition T) y
      have hcf_ext : ∀ {T : Scheme.{u}ᵒᵖ} {x y : (chartFibrePresheaf W Z).obj T},
          x.fst.as = y.fst.as → x.snd.as = y.snd.as → x = y := by
        intro T x y h1 h2
        rcases x with ⟨⟨x1⟩, ⟨x2⟩, hx⟩
        rcases y with ⟨⟨y1⟩, ⟨y2⟩, hy⟩
        dsimp only at h1 h2
        subst h1; subst h2
        congr 1
        exact Iso.ext Discrete.hom_eq
      refine ⟨{
          app := fun T => ↾fun y =>
            { fst := Discrete.mk (s.fst.app T y)
              snd := Discrete.mk (s.snd.app T y)
              iso :=
                { hom := homOfEq X.obj (T := T.unop)
                    (M := (W.v.app ⟨T⟩).toFunctor.obj ⟨⟨s.fst.app T y⟩⟩)
                    (N := (Z.v.app ⟨T⟩).toFunctor.obj ⟨⟨s.snd.app T y⟩⟩) (hcomm T y)
                  inv := homOfEq X.obj (T := T.unop)
                    (M := (Z.v.app ⟨T⟩).toFunctor.obj ⟨⟨s.snd.app T y⟩⟩)
                    (N := (W.v.app ⟨T⟩).toFunctor.obj ⟨⟨s.fst.app T y⟩⟩) (hcomm T y).symm
                  hom_inv_id := Discrete.hom_eq
                  inv_hom_id := Discrete.hom_eq } }
          naturality := fun {T T'} u => by
            ext y
            exact hcf_ext
              (by
                change (s.pt.map u ≫ s.fst.app T') y = (s.fst.app T ≫ W.V.obj.map u) y
                exact ConcreteCategory.congr_hom (s.fst.naturality u) y)
              (by
                change (s.pt.map u ≫ s.snd.app T') y = (s.snd.app T ≫ Z.V.obj.map u) y
                exact ConcreteCategory.congr_hom (s.snd.naturality u) y) },
        rfl, rfl, fun {m} hm₁ hm₂ => ?_⟩
      ext T y
      exact hcf_ext
        (by
          change ((m ≫ (PullbackCone.mk (chartFibreFst W Z) (chartFibreSnd W Z) _).fst).app T) y =
            s.fst.app T y
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ T) y)
        (by
          change ((m ≫ (PullbackCone.mk (chartFibreFst W Z) (chartFibreSnd W Z) _).snd).app T) y =
            s.snd.app T y
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ T) y)
    obtain ⟨ptU, hptU⟩ := etale_atlas_points_surjective X a ha (Points.map wX x)
    obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hPB x (schemePoint U ptU) hptU.symm
    have hg_eq : g.φ.hom = isoW'.hom.φ.hom ≫ chartFibreFst W Z := rfl
    have hpt_comp : ∀ {F₁ F₂ F₃ : SchemePresheaf.{u}} (u₁ : F₁ ⟶ F₂) (u₂ : F₂ ⟶ F₃) (q : Points F₁),
        Points.map (u₁ ≫ u₂) q = Points.map u₂ (Points.map u₁ q) := by
      intro F₁ F₂ F₃ u₁ u₂ q
      induction q using Points.ind with
      | mk b => simp only [Points.map_mk]; rfl
    refine ⟨(etalePostcompFunctor pm hp).obj W', g, Presieve.singleton_self g,
      Points.map isoW'.inv.φ.hom z, ?_⟩
    rw [hg_eq]
    erw [← hpt_comp]
    have hinv : isoW'.inv.φ.hom ≫ isoW'.hom.φ.hom = 𝟙 C.V.obj := by
      have h1 : (isoW'.inv ≫ isoW'.hom).φ.hom = 𝟙 C.V.obj := by
        rw [isoW'.inv_hom_id]; rfl
      exact h1
    erw [← Category.assoc, hinv, Category.id_comp]
    exact hz

/-- Monomorphy of a morphism of sheaves of modules on the small étale site of an algebraic space
descends along an étale atlas. -/
theorem mono_of_etaleAtlas_dmModulePullback
    (X : AlgSpace.{u}) {U : Scheme.{u}} (a : yoneda.obj U ⟶ X.obj) (ha : EtaleAtlas a)
    {A B : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor))}
    (d : A ⟶ B)
    (hMono : Mono ((dmModulePullback
      (SpaceMap (ObjectProperty.homMk a : AlgSpace.ofScheme.obj U ⟶ X))
      (algebraicSpace_isDeligneMumford X)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))).map d)) :
    Mono d := by
  let p : AlgSpace.ofScheme.obj U ⟶ X := ObjectProperty.homMk a
  let pm : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U)) (ofAlgSpace X) := SpaceMap p
  have hp : IsRepresentableWith (HoldsViaSome @Etale) pm :=
    (isEtaleSpaceHom_iff p).1 (isEtaleSpaceHom_of_etaleAtlas p ha)
  have hX := algebraicSpace_isDeligneMumford X
  have hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
  let _ := etalePostcomp_isContinuous hX hU pm hp
  obtain ⟨ePB⟩ := etaleModulePullback_iso_pushforward hX hU pm hp
  refine ⟨fun {K} f₁ f₂ hf => ?_⟩
  have hEqPB : (dmModulePullback pm hX hU).map f₁ = (dmModulePullback pm hX hU).map f₂ := by
    apply (cancel_mono ((dmModulePullback pm hX hU).map d)).1
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  have hEqPB' : (Sheaf.modulePullback _ _
      (inducedEtaleRingedToposMorphism pm hX hU)).map f₁ =
      (Sheaf.modulePullback _ _
        (inducedEtaleRingedToposMorphism pm hX hU)).map f₂ := by
    rw [← dmModulePullback_def pm hX hU]
    exact hEqPB
  have hPush : (SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor pm hp)
      (etalePostcompRingCatIso hX hU pm hp).hom).map f₁ =
      (SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor pm hp)
        (etalePostcompRingCatIso hX hU pm hp).hom).map f₂ := by
    have h1 := ePB.hom.naturality f₁
    have h2 := ePB.hom.naturality f₂
    rw [hEqPB'] at h1
    exact (Iso.cancel_iso_hom_left (ePB.app K) _ _).mp (h1.symm.trans h2)
  apply SheafOfModules.hom_ext
  ext W x
  cases W with | op W =>
  obtain ⟨W', g, hcov⟩ := etaleAtlas_chart_cover_mono X a ha W
  have hsep := (isSheaf_iff_isSheaf_of_type _ _).1
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u + 1}) A.isSheaf)
  apply (hsep.isSeparated _ hcov).ext
  rintro C f ⟨B', hCB, r, ⟨⟩, rfl⟩
  have hn1 : f₁.val.app (op C) (K.val.map (hCB ≫ g).op x) =
      A.val.map (hCB ≫ g).op (f₁.val.app (op W) x) :=
    ConcreteCategory.congr_hom (f₁.val.naturality (hCB ≫ g).op) x
  have hn2 : f₂.val.app (op C) (K.val.map (hCB ≫ g).op x) =
      A.val.map (hCB ≫ g).op (f₂.val.app (op W) x) :=
    ConcreteCategory.congr_hom (f₂.val.naturality (hCB ≫ g).op) x
  have hkn1 : f₁.val.app (op C) (K.val.map hCB.op (K.val.map g.op x)) =
      A.val.map hCB.op (f₁.val.app (op ((etalePostcompFunctor pm hp).obj W')) (K.val.map g.op x)) :=
    ConcreteCategory.congr_hom (f₁.val.naturality hCB.op) (K.val.map g.op x)
  have hkn2 : f₂.val.app (op C) (K.val.map hCB.op (K.val.map g.op x)) =
      A.val.map hCB.op (f₂.val.app (op ((etalePostcompFunctor pm hp).obj W')) (K.val.map g.op x)) :=
    ConcreteCategory.congr_hom (f₂.val.naturality hCB.op) (K.val.map g.op x)
  have hKcomp : K.val.map (hCB ≫ g).op x = K.val.map hCB.op (K.val.map g.op x) := by
    rw [op_comp, K.val.map_comp]; rfl
  have hApp := congrArg (fun φ => φ.val.app (op W')) hPush
  have hOnW' : f₁.val.app (op ((etalePostcompFunctor pm hp).obj W')) (K.val.map g.op x) =
      f₂.val.app (op ((etalePostcompFunctor pm hp).obj W')) (K.val.map g.op x) :=
    ConcreteCategory.congr_hom hApp (K.val.map g.op x)
  change A.val.map (hCB ≫ g).op (f₁.val.app (op W) x) =
    A.val.map (hCB ≫ g).op (f₂.val.app (op W) x)
  exact hn1.symm.trans (by rw [hKcomp, hkn1, hOnW', ← hkn2, ← hKcomp, hn2])

/-- Given a smooth morphism `r : X ⟶ Y` and any morphism `s : Y ⟶ Z` of algebraic spaces, there is
a commuting scheme diagram `U --ψ--> V --χ--> W` with `ψ` smooth, étale atlases `a : U → X` and
`c : W → Z`, and a factorization `V --b₀--> Y ×_Z W` with `b₀` étale. -/
theorem exists_etaleAtlas_smooth_scheme_triple
    {X Y Z : AlgSpace.{u}} (r : X ⟶ Y) (s : Y ⟶ Z) (hr : smoothSpaceHom r) :
    ∃ (U V W : Scheme.{u}) (YW : AlgSpace.{u})
      (ψ : U ⟶ V) (χ : V ⟶ W) (_ : Smooth ψ)
      (a : yoneda.obj U ⟶ X.obj) (_ : EtaleAtlas a)
      (b : AlgSpace.ofScheme.obj V ⟶ Y)
      (c : yoneda.obj W ⟶ Z.obj)
      (pr1 : YW ⟶ Y) (pr2 : YW ⟶ AlgSpace.ofScheme.obj W)
      (_ : IsPullback pr1.hom pr2.hom s.hom c)
      (b₀ : AlgSpace.ofScheme.obj V ⟶ YW) (_ : IsEtaleSpaceHom b₀),
      (ObjectProperty.homMk a : AlgSpace.ofScheme.obj U ⟶ X) ≫ r = AlgSpace.ofScheme.map ψ ≫ b ∧
      b ≫ s = AlgSpace.ofScheme.map χ ≫ (ObjectProperty.homMk c : AlgSpace.ofScheme.obj W ⟶ Z) ∧
      b₀ ≫ pr1 = b ∧
      b₀ ≫ pr2 = AlgSpace.ofScheme.map χ := by
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    ⟨fun _ _ hf hg => by have := hf; have := hg; infer_instance⟩
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    ⟨fun _ _ hf hg => by have := hf; have := hg; infer_instance⟩
  -- Step 1: Choose an étale atlas `c : W ⟶ Z` and form `YW = Y ×_Z W`.
  obtain ⟨W, _, _, _, c, hcAtlas, _, _⟩ := Z.property.exists_presentation
  let Wsp : AlgSpace.{u} := AlgSpace.ofScheme.obj W
  let cSpace : Wsp ⟶ Z := ObjectProperty.homMk c
  let YW : AlgSpace.{u} := ⟨pullback s.hom c,
    isAlgebraicSpace_pullback s.hom c Y.property (.yoneda_obj W) Z.property⟩
  let pr1 : YW ⟶ Y := ObjectProperty.homMk (pullback.fst s.hom c)
  let pr2 : YW ⟶ Wsp := ObjectProperty.homMk (pullback.snd s.hom c)
  have hPBY : IsPullback pr1.hom pr2.hom s.hom c := IsPullback.of_hasPullback s.hom c
  -- Step 2: Choose an étale atlas `b₀ : V ⟶ YW`; let `b = b₀ ≫ pr1` and `χ : V ⟶ W`.
  obtain ⟨V, _, _, _, b₀_hom, hb₀Atlas, _, _⟩ := YW.property.exists_presentation
  let Vsp : AlgSpace.{u} := AlgSpace.ofScheme.obj V
  let b₀ : Vsp ⟶ YW := ObjectProperty.homMk b₀_hom
  have hb₀Et : IsEtaleSpaceHom b₀ := isEtaleSpaceHom_of_etaleAtlas b₀ hb₀Atlas
  let b : Vsp ⟶ Y := b₀ ≫ pr1
  let χ : V ⟶ W := yoneda.preimage (b₀_hom ≫ pr2.hom)
  have hχ_eq : yoneda.map χ = b₀_hom ≫ pr2.hom := Functor.map_preimage yoneda _
  have hb₀2 : b₀ ≫ pr2 = AlgSpace.ofScheme.map χ := by
    apply InducedCategory.hom_ext
    exact hχ_eq.symm
  have hsq2 : b ≫ s = AlgSpace.ofScheme.map χ ≫ cSpace := by
    apply InducedCategory.hom_ext
    change (b₀_hom ≫ pullback.fst s.hom c) ≫ s.hom = yoneda.map χ ≫ c
    rw [Category.assoc, pullback.condition, ← Category.assoc, hχ_eq]
    rfl
  have hpr1_et : MorphismProperty.presheaf @Etale pr1.hom :=
    (MorphismProperty.relative_isStableUnderBaseChange @Etale).of_isPullback hPBY.flip hcAtlas.etale
  have hpr1_surj : MorphismProperty.presheaf @Surjective pr1.hom :=
    (MorphismProperty.relative_isStableUnderBaseChange @Surjective).of_isPullback hPBY.flip hcAtlas.surjective
  have hbAtlas : EtaleAtlas b.hom :=
    ⟨(MorphismProperty.relative_isStableUnderComposition (P := @Etale) (F := yoneda)).comp_mem
        b₀_hom pr1.hom hb₀Atlas.etale hpr1_et,
     (MorphismProperty.relative_isStableUnderComposition (P := @Surjective) (F := yoneda)).comp_mem
        b₀_hom pr1.hom hb₀Atlas.surjective hpr1_surj⟩
  -- Step 3: Pull back `r : X ⟶ Y` along `b : V ⟶ Y` and choose an étale atlas `U ⟶ X ×_Y V`.
  let XV : AlgSpace.{u} := ⟨pullback r.hom b.hom,
    isAlgebraicSpace_pullback r.hom b.hom X.property (.yoneda_obj V) Y.property⟩
  let prX1 : XV ⟶ X := ObjectProperty.homMk (pullback.fst r.hom b.hom)
  let prX2 : XV ⟶ Vsp := ObjectProperty.homMk (pullback.snd r.hom b.hom)
  have hPBX : IsPullback prX1.hom prX2.hom r.hom b.hom := IsPullback.of_hasPullback r.hom b.hom
  obtain ⟨RX, hRXSm⟩ := ((isRepresentableWith_iff _).mp hr).2.2 V (SpaceMap b)
  have hRX_toX_comm : ∀ (T : Scheme.{u}ᵒᵖ) (y : RX.space.obj T),
      r.hom.app T (pt X.obj (T := T.unop) (RX.objOf y).fst) = b.hom.app T (RX.toBase.app T y) := by
    intro T y
    have h1 : r.hom.app T (pt X.obj (T := T.unop) (RX.objOf y).fst) =
        b.hom.app T (pt (yoneda.obj V) (T := T.unop) (RX.objOf y).snd) :=
      hom_eq Y.obj (T := T.unop) (RX.objOf y).iso.hom
    have h2 : pt (yoneda.obj V) (T := T.unop) (RX.objOf y).snd = RX.toBase.app T y :=
      RX.toBase_app T y
    exact h1.trans (congrArg (b.hom.app T) h2)
  let pX : RX.space ⟶ X.obj :=
    { app := fun T => ↾fun y => pt X.obj (T := T.unop) (RX.objOf y).fst
      naturality := fun {T T'} u => by
        ext y
        exact hom_eq X.obj (T := T'.unop) ((RX.naturality u).hom.app ⟨⟨y⟩⟩).fst }
  have hpX_comm : pX ≫ r.hom = RX.toBase ≫ b.hom := by
    ext T y; exact hRX_toX_comm T y
  let toXV : RX.space ⟶ XV.obj := pullback.lift pX RX.toBase hpX_comm
  have htoXV_iso : IsIso toXV := by
    have : ∀ T, IsIso (toXV.app T) := fun T => by
      rw [isIso_iff_bijective]
      constructor
      · intro y₁ y₂ hy
        have hfst : pt X.obj (T := T.unop) (RX.objOf y₁).fst =
            pt X.obj (T := T.unop) (RX.objOf y₂).fst := by
          have := congrArg (fun z => (pullback.fst r.hom b.hom).app T z) hy
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst pX RX.toBase hpX_comm) T) y₁
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst pX RX.toBase hpX_comm) T) y₂
          exact h1.symm.trans (this.trans h2)
        have hsnd : pt (yoneda.obj V) (T := T.unop) (RX.objOf y₁).snd =
            pt (yoneda.obj V) (T := T.unop) (RX.objOf y₂).snd := by
          have := congrArg (fun z => (pullback.snd r.hom b.hom).app T z) hy
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd pX RX.toBase hpX_comm) T) y₁
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd pX RX.toBase hpX_comm) T) y₂
          exact (RX.toBase_app T y₁).trans ((h1.symm.trans (this.trans h2)).trans (RX.toBase_app T y₂).symm)
        let isoObj : RX.objOf y₁ ≅ RX.objOf y₂ :=
          CategoricalPullback.mkIso
            { hom := homOfEq X.obj (T := T.unop) hfst
              inv := homOfEq X.obj (T := T.unop) hfst.symm
              hom_inv_id := Discrete.hom_eq
              inv_hom_id := Discrete.hom_eq }
            { hom := homOfEq (yoneda.obj V) (T := T.unop) hsnd
              inv := homOfEq (yoneda.obj V) (T := T.unop) hsnd.symm
              hom_inv_id := Discrete.hom_eq
              inv_hom_id := Discrete.hom_eq }
            Discrete.hom_eq
        rw [← RX.pointOf_objOf y₁, ← RX.pointOf_objOf y₂]
        exact RX.pointOf_eq_iff.2 ⟨isoObj⟩
      · intro z
        let u := (pullback.fst r.hom b.hom).app T z
        let t := (pullback.snd r.hom b.hom).app T z
        have heq : r.hom.app T u = b.hom.app T t :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := r.hom) (g := b.hom)) T) z
        let cp : CategoricalPullback ((SpaceMap r).app ⟨T⟩).toFunctor ((SpaceMap b).app ⟨T⟩).toFunctor :=
          { fst := ⟨⟨u⟩⟩
            snd := ⟨⟨t⟩⟩
            iso :=
              { hom := homOfEq Y.obj (T := T.unop)
                  (M := ((SpaceMap r).app ⟨T⟩).toFunctor.obj ⟨⟨u⟩⟩)
                  (N := ((SpaceMap b).app ⟨T⟩).toFunctor.obj ⟨⟨t⟩⟩) heq
                inv := homOfEq Y.obj (T := T.unop)
                  (M := ((SpaceMap b).app ⟨T⟩).toFunctor.obj ⟨⟨t⟩⟩)
                  (N := ((SpaceMap r).app ⟨T⟩).toFunctor.obj ⟨⟨u⟩⟩) heq.symm
                hom_inv_id := Discrete.hom_eq
                inv_hom_id := Discrete.hom_eq } }
        let y := RX.pointOf cp
        obtain ⟨hy⟩ := RX.objOf_pointOf_iso cp
        refine ⟨y, ?_⟩
        apply (yonedaEquiv (X := T.unop) (F := XV.obj)).symm.injective
        apply pullback.hom_ext
        · change yonedaEquiv.symm (toXV.app T y) ≫ pullback.fst r.hom b.hom =
            yonedaEquiv.symm z ≫ pullback.fst r.hom b.hom
          rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
          apply congrArg yonedaEquiv.symm
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst pX RX.toBase hpX_comm) T) y
          exact h1.trans (hom_eq X.obj (T := T.unop) hy.hom.fst)
        · change yonedaEquiv.symm (toXV.app T y) ≫ pullback.snd r.hom b.hom =
            yonedaEquiv.symm z ≫ pullback.snd r.hom b.hom
          rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
          apply congrArg yonedaEquiv.symm
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd pX RX.toBase hpX_comm) T) y
          exact h1.trans ((RX.toBase_app T y).symm.trans (hom_eq (yoneda.obj V) (T := T.unop) hy.hom.snd))
    exact NatIso.isIso_of_isIso_app toXV
  obtain ⟨πX, hπXSm⟩ := (holdsViaSome_iff_exists RX.toBase).mp hRXSm
  let U : Scheme.{u} := πX.U
  let ψ : U ⟶ V := yoneda.preimage (πX.a ≫ RX.toBase)
  have hψ_eq : yoneda.map ψ = πX.a ≫ RX.toBase := Functor.map_preimage yoneda _
  let aXV : yoneda.obj U ⟶ XV.obj := πX.a ≫ toXV
  have haXVAtlas : EtaleAtlas aXV := πX.isEtaleAtlas.comp_iso (asIso toXV)
  let a : yoneda.obj U ⟶ X.obj := aXV ≫ prX1.hom
  have hprX1_et : MorphismProperty.presheaf @Etale prX1.hom :=
    (MorphismProperty.relative_isStableUnderBaseChange @Etale).of_isPullback hPBX.flip hbAtlas.etale
  have hprX1_surj : MorphismProperty.presheaf @Surjective prX1.hom :=
    (MorphismProperty.relative_isStableUnderBaseChange @Surjective).of_isPullback hPBX.flip hbAtlas.surjective
  have haAtlas : EtaleAtlas a :=
    ⟨(MorphismProperty.relative_isStableUnderComposition (P := @Etale) (F := yoneda)).comp_mem
        aXV prX1.hom haXVAtlas.etale hprX1_et,
     (MorphismProperty.relative_isStableUnderComposition (P := @Surjective) (F := yoneda)).comp_mem
        aXV prX1.hom haXVAtlas.surjective hprX1_surj⟩
  have hsq1 : (ObjectProperty.homMk a : AlgSpace.ofScheme.obj U ⟶ X) ≫ r =
      AlgSpace.ofScheme.map ψ ≫ b := by
    apply InducedCategory.hom_ext
    change (πX.a ≫ toXV) ≫ pullback.fst r.hom b.hom ≫ r.hom = yoneda.map ψ ≫ b.hom
    rw [pullback.condition, ← Category.assoc, Category.assoc πX.a]
    exact congrArg (· ≫ b.hom)
      ((congrArg (πX.a ≫ ·) (pullback.lift_snd pX RX.toBase hpX_comm)).trans hψ_eq.symm)
  exact ⟨U, V, W, YW, ψ, χ, hπXSm, a, haAtlas, b, c, pr1, pr2, hPBY, b₀, hb₀Et,
    hsq1, hsq2, rfl, hb₀2⟩

end HodgeAtoms.Stack
