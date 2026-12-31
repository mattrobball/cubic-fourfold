module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Sites.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u
/-- The Yoneda correspondence is compatible with composition with a morphism of schemes. -/
theorem yonedaEquiv_map_comp_scheme {H : SchemePresheaf.{u}} {X Y : Scheme.{u}}
    (g : Y ⟶ X) (w : yoneda.obj X ⟶ H) :
    yonedaEquiv (yoneda.map g ≫ w) = H.map g.op (yonedaEquiv w) := by
  have h := ConcreteCategory.congr_hom (w.naturality g.op) (𝟙 X)
  simpa [yonedaEquiv] using h

/-- Let `k : G ⟶ F` be a monomorphism of algebraic spaces and `p : P ⟶ Z` an étale surjection of
schemes. A point of `F` over `Z` comes from `G` as soon as its restriction to `P` does. -/
theorem exists_lift_of_etale_surjective {F G : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F)
    (hG : IsAlgebraicSpace G) (k : G ⟶ F) [Mono k] {Z P : Scheme.{u}} (p : P ⟶ Z) [Etale p]
    [Surjective p] (v : yoneda.obj Z ⟶ F) (zP : yoneda.obj P ⟶ G)
    (hzP : zP ≫ k = yoneda.map p ≫ v) : ∃ z : yoneda.obj Z ⟶ G, z ≫ k = v := by
  have yonedaEquiv_map_comp : ∀ {H : SchemePresheaf.{u}} {X Y : Scheme.{u}}
      (g : Y ⟶ X) (w : yoneda.obj X ⟶ H),
      yonedaEquiv (yoneda.map g ≫ w) = H.map g.op (yonedaEquiv w) := yonedaEquiv_map_comp_scheme
  have hmem : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology Z := by
    have h1 : Presieve.singleton p ∈ Scheme.fppfPrecoverage Z :=
      Scheme.Hom.singleton_mem_fppfPrecoverage p
    exact Precoverage.generate_mem_toGrothendieck h1
  have hUnpack : ∀ {Y : Scheme.{u}} {g : Y ⟶ Z},
      Sieve.generate (Presieve.singleton p) g → ∃ h : Y ⟶ P, h ≫ p = g := by
    rintro Y g ⟨_, h, _, ⟨⟩, hh⟩
    exact ⟨h, hh⟩
  let sf : Presieve.FamilyOfElements G (Sieve.generate (Presieve.singleton p)).arrows :=
    fun Y g hg => (yoneda.map (hUnpack hg).choose ≫ zP).app (op Y) (𝟙 Y)
  have hsf_compat : sf.Compatible := by
    intro Y₁ Y₂ Y₀ g₁ g₂ f₁ f₂ h₁ h₂ hcomm
    let u₁ : Y₁ ⟶ P := (hUnpack h₁).choose
    have hu₁ : u₁ ≫ p = f₁ := (hUnpack h₁).choose_spec
    let u₂ : Y₂ ⟶ P := (hUnpack h₂).choose
    have hu₂ : u₂ ≫ p = f₂ := (hUnpack h₂).choose_spec
    have heq_hom : (yoneda.map (g₁ ≫ u₁) ≫ zP) ≫ k = (yoneda.map (g₂ ≫ u₂) ≫ zP) ≫ k := by
      rw [Category.assoc, hzP, Category.assoc, hzP, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, Category.assoc, hu₁, Category.assoc, hu₂, hcomm]
    have heq_G : yoneda.map (g₁ ≫ u₁) ≫ zP = yoneda.map (g₂ ≫ u₂) ≫ zP :=
      (cancel_mono k).mp heq_hom
    have h1 : G.map g₁.op (sf f₁ h₁) = yonedaEquiv (yoneda.map (g₁ ≫ u₁) ≫ zP) := by
      change G.map g₁.op (yonedaEquiv (yoneda.map u₁ ≫ zP)) = _
      rw [← yonedaEquiv_map_comp, ← Category.assoc, ← Functor.map_comp]
    have h2 : G.map g₂.op (sf f₂ h₂) = yonedaEquiv (yoneda.map (g₂ ≫ u₂) ≫ zP) := by
      change G.map g₂.op (yonedaEquiv (yoneda.map u₂ ≫ zP)) = _
      rw [← yonedaEquiv_map_comp, ← Category.assoc, ← Functor.map_comp]
    rw [h1, h2, heq_G]
  obtain ⟨xZ, hxZ, -⟩ :=
    ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology G).1 hG.isSheaf)
      (Sieve.generate (Presieve.singleton p)) hmem sf hsf_compat
  let z : yoneda.obj Z ⟶ G := yonedaEquiv.symm xZ
  have hzp_eq : yoneda.map p ≫ z = zP := by
    have hp_mem : Sieve.generate (Presieve.singleton p) p :=
      ⟨P, 𝟙 P, p, Presieve.singleton_self p, Category.id_comp p⟩
    have h1 : yonedaEquiv (yoneda.map p ≫ z) = sf p hp_mem := by
      rw [yonedaEquiv_map_comp]
      change G.map p.op (yonedaEquiv (yonedaEquiv.symm xZ)) = sf p hp_mem
      rw [Equiv.apply_symm_apply]
      exact hxZ p hp_mem
    have h2 : (yoneda.map (hUnpack hp_mem).choose ≫ zP) ≫ k = zP ≫ k := by
      rw [Category.assoc, hzP, ← Category.assoc, ← Functor.map_comp,
        (hUnpack hp_mem).choose_spec]
    have h3 : yoneda.map (hUnpack hp_mem).choose ≫ zP = zP := (cancel_mono k).mp h2
    apply yonedaEquiv.injective
    rw [h1]
    change yonedaEquiv (yoneda.map (hUnpack hp_mem).choose ≫ zP) = yonedaEquiv zP
    rw [h3]
  refine ⟨z, ?_⟩
  apply yonedaEquiv.injective
  apply ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).1 hF.isSheaf
    (Sieve.generate (Presieve.singleton p)) hmem).isSeparatedFor.ext
  intro Y g hg
  obtain ⟨h, rfl⟩ := hUnpack hg
  rw [← yonedaEquiv_map_comp, ← yonedaEquiv_map_comp]
  congr 1
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (yoneda.map p), hzp_eq, hzP,
    ← Category.assoc, ← Functor.map_comp]

/-- Let `k : G ⟶ F` be a monomorphism of algebraic spaces and `a : h_E ⟶ F` an étale atlas. If the
points of `E` whose image in `F` comes from `G` are the points of an open subset of `E`, then `k` is
an open immersion. -/
theorem presheafOpenImmersion_of_open_on_atlas {F G : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (hG : IsAlgebraicSpace G) (k : G ⟶ F) [Mono k]
    {E : Scheme.{u}} (a : yoneda.obj E ⟶ F) (ha_atlas : EtaleAtlas a) (U_open : E.Opens)
    (hE_iff : ∀ {Z : Scheme.{u}} (v : Z ⟶ E),
      (∃ z : yoneda.obj Z ⟶ G, z ≫ k = yoneda.map v ≫ a) ↔
        Set.range v.base ⊆ (U_open : Set E)) :
    (@IsOpenImmersion).presheaf k := by
  have hrep : ∀ {V : Scheme.{u}} (v : yoneda.obj V ⟶ F),
      ∃ (UV : V.Opens) (fU : yoneda.obj (UV : Scheme.{u}) ⟶ G),
        IsPullback fU (yoneda.map UV.ι) k v := by
    intro V v
    obtain ⟨V', p, u'_hom, hpbV⟩ := ha_atlas.etale.1 v
    have : Etale p := ha_atlas.etale.2 v u'_hom p hpbV
    have : Surjective p := ha_atlas.surjective.2 v u'_hom p hpbV
    let u' : V' ⟶ E := yoneda.preimage u'_hom
    have hu' : yoneda.map u' = u'_hom := yoneda.map_preimage _
    have hpbV_w : yoneda.map u' ≫ a = yoneda.map p ≫ v := by rw [hu']; exact hpbV.w
    let UV : V.Opens :=
      ⟨p.base '' (u'.base ⁻¹' (U_open : Set E)),
        (Scheme.Hom.isOpenMap p) _ (U_open.isOpen.preimage u'.continuous)⟩
    have hpreUV : p.base ⁻¹' (UV : Set V) = u'.base ⁻¹' (U_open : Set E) := by
      ext x
      constructor
      · rintro ⟨y, hy, hpxy⟩
        obtain ⟨w, hwx, hwy⟩ := Scheme.Pullback.exists_preimage_pullback x y hpxy.symm
        let kw := (Limits.pullback p p).fromSpecResidueField w
        let f₁ : Spec ((Limits.pullback p p).residueField w) ⟶ E :=
          kw ≫ Limits.pullback.fst p p ≫ u'
        let f₂ : Spec ((Limits.pullback p p).residueField w) ⟶ E :=
          kw ≫ Limits.pullback.snd p p ≫ u'
        have hEqF : yoneda.map f₁ ≫ a = yoneda.map f₂ ≫ a := by
          dsimp only [f₁, f₂]
          simp only [Functor.map_comp, Category.assoc, hpbV_w]
          rw [← Category.assoc (yoneda.map (Limits.pullback.fst p p)), ← Functor.map_comp,
            Limits.pullback.condition, Functor.map_comp, Category.assoc]
        have hf₂_range : Set.range f₂.base ⊆ (U_open : Set E) := by
          rintro _ ⟨t, rfl⟩
          have ht : kw t = w := by
            have hmem : kw t ∈ Set.range kw.base := ⟨t, rfl⟩
            rw [Scheme.range_fromSpecResidueField] at hmem
            exact hmem
          change u' (Limits.pullback.snd p p (kw t)) ∈ (U_open : Set E)
          rw [ht, hwy]
          exact hy
        obtain ⟨z, hz⟩ := (hE_iff f₂).mpr hf₂_range
        have hf₁_range : Set.range f₁.base ⊆ (U_open : Set E) :=
          (hE_iff f₁).mp ⟨z, hz.trans hEqF.symm⟩
        have hpt : u' x ∈ Set.range f₁.base := by
          obtain ⟨t, ht⟩ := (Scheme.range_fromSpecResidueField w).symm.subset rfl
          refine ⟨t, ?_⟩
          change u' (Limits.pullback.fst p p (kw t)) = u' x
          rw [ht, hwx]
        exact hf₁_range hpt
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hV_iff : ∀ {Z : Scheme.{u}} (g : Z ⟶ V),
        (∃ z : yoneda.obj Z ⟶ G, z ≫ k = yoneda.map g ≫ v) ↔
          Set.range g.base ⊆ (UV : Set V) := by
      intro Z g
      let P : Scheme.{u} := Limits.pullback g p
      let p₁ : P ⟶ Z := Limits.pullback.fst g p
      let p₂ : P ⟶ V' := Limits.pullback.snd g p
      have : Etale p₁ :=
        (inferInstance : MorphismProperty.IsStableUnderBaseChange @Etale).of_isPullback
          (IsPullback.of_hasPullback g p).flip inferInstance
      have : Surjective p₁ :=
        (inferInstance : MorphismProperty.IsStableUnderBaseChange @Surjective).of_isPullback
          (IsPullback.of_hasPullback g p).flip inferInstance
      have hcomm : yoneda.map p₁ ≫ yoneda.map g ≫ v = yoneda.map (p₂ ≫ u') ≫ a := by
        rw [Functor.map_comp, Category.assoc, hpbV_w, ← Category.assoc, ← Functor.map_comp,
          ← Category.assoc, ← Functor.map_comp, Limits.pullback.condition]
      constructor
      · rintro ⟨z, hz⟩
        have hliftP : ∃ zP : yoneda.obj P ⟶ G, zP ≫ k = yoneda.map (p₂ ≫ u') ≫ a :=
          ⟨yoneda.map p₁ ≫ z, by rw [Category.assoc, hz, hcomm]⟩
        have hrP : Set.range (p₂ ≫ u').base ⊆ (U_open : Set E) := (hE_iff (p₂ ≫ u')).mp hliftP
        rintro _ ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := p₁.surjective x
        have hy : p₂ y ∈ u'.base ⁻¹' (U_open : Set E) := hrP ⟨y, rfl⟩
        rw [← hpreUV, Set.mem_preimage] at hy
        have hpt : g (p₁ y) = p (p₂ y) := by
          rw [← Scheme.Hom.comp_apply, Limits.pullback.condition, Scheme.Hom.comp_apply]
        rwa [hpt]
      · intro hrange
        have hrP : Set.range (p₂ ≫ u').base ⊆ (U_open : Set E) := by
          rintro _ ⟨y, rfl⟩
          change p₂ y ∈ u'.base ⁻¹' (U_open : Set E)
          rw [← hpreUV, Set.mem_preimage]
          have hpt : p (p₂ y) = g (p₁ y) := by
            rw [← Scheme.Hom.comp_apply, ← Limits.pullback.condition, Scheme.Hom.comp_apply]
          rw [hpt]
          exact hrange ⟨p₁ y, rfl⟩
        obtain ⟨zP, hzP⟩ := (hE_iff (p₂ ≫ u')).mpr hrP
        exact exists_lift_of_etale_surjective hF hG k p₁ (yoneda.map g ≫ v) zP (hzP.trans hcomm.symm)
    obtain ⟨fU, hfU⟩ := (hV_iff UV.ι).mpr (by rw [UV.range_ι])
    refine ⟨UV, fU, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk fU (yoneda.map UV.ι) hfU) fun s => ?_)⟩
    have hs_range : ∀ {Z : Scheme.{u}} (x : s.pt.obj (op Z)),
        Set.range (s.snd.app (op Z) x).base ⊆ (UV : Set V) := by
      intro Z x
      let g : Z ⟶ V := s.snd.app (op Z) x
      refine (hV_iff g).mp ⟨yonedaEquiv.symm (s.fst.app (op Z) x), ?_⟩
      apply yonedaEquiv.injective
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op Z)) x
      simpa [g, yonedaEquiv] using h1
    let liftS : s.pt ⟶ yoneda.obj (UV : Scheme.{u}) :=
      { app := fun Z => TypeCat.ofHom fun x =>
          IsOpenImmersion.lift UV.ι (s.snd.app Z x) (by
            rw [UV.range_ι]; exact hs_range x)
        naturality := fun {Z₁ Z₂} ψ => by
          ext x
          change IsOpenImmersion.lift UV.ι (s.snd.app Z₂ (s.pt.map ψ x)) _ =
            ψ.unop ≫ IsOpenImmersion.lift UV.ι (s.snd.app Z₁ x) _
          rw [← cancel_mono UV.ι, IsOpenImmersion.lift_fac, Category.assoc,
            IsOpenImmersion.lift_fac]
          exact ConcreteCategory.congr_hom (s.snd.naturality ψ) x }
    have hlift_snd : liftS ≫ yoneda.map UV.ι = s.snd := by
      ext Z x
      exact IsOpenImmersion.lift_fac UV.ι (s.snd.app Z x) _
    have hlift_fst : liftS ≫ fU = s.fst := by
      rw [← cancel_mono k, Category.assoc, hfU, ← Category.assoc, hlift_snd]
      exact s.condition.symm
    refine ⟨liftS, hlift_fst, hlift_snd, fun {m'} _ hm₂ => ?_⟩
    have : Mono (yoneda.map UV.ι) := inferInstance
    rw [← cancel_mono (yoneda.map UV.ι), hlift_snd]
    exact hm₂
  refine ⟨fun V v => ?_, fun {V W'} v fst snd hpb => ?_⟩
  · obtain ⟨UV, fU, hpb⟩ := hrep v
    exact ⟨UV, UV.ι, fU, hpb⟩
  · obtain ⟨UV, fU, hpbU⟩ := hrep v
    let e : W' ≅ (UV : Scheme.{u}) := yoneda.preimageIso (hpb.isoIsPullback _ _ hpbU)
    have hcomm : e.hom ≫ UV.ι = snd := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]
      change yoneda.map (yoneda.preimage _) ≫ yoneda.map UV.ι = _
      rw [yoneda.map_preimage]
      exact hpb.isoIsPullback_hom_snd _ _ hpbU
    rw [← hcomm]
    exact inferInstance

/-- A monomorphism `k : G ⟶ F` of algebraic spaces over a scheme `T` which is locally of finite
presentation over `T` on some étale presentation and has the infinitesimal lifting property along
affine first-order thickenings is an open immersion of presheaves, provided `F` has an étale atlas
`a : h_E ⟶ F` with `E` locally of finite type over `T`. -/
theorem presheafOpenImmersion_of_mono_of_etaleAtlas
    {T : Scheme.{u}} {F G : SchemePresheaf.{u}} (pF : F ⟶ yoneda.obj T)
    (hF : IsAlgebraicSpace F) (hG : IsAlgebraicSpace G)
    {E : Scheme.{u}} (a : yoneda.obj E ⟶ F) (ha_atlas : EtaleAtlas a)
    (r : E ⟶ T) [LocallyOfFiniteType r] (hr : a ≫ pF = yoneda.map r)
    (k : G ⟶ F) [Mono k]
    (hLfp : HoldsViaSome @LocallyOfFinitePresentation (k ≫ pF))
    (hLift : ∀ {T₀ T' : Scheme.{u}} [IsAffine T'] (i : T₀ ⟶ T') [IsFirstOrderThickening i]
      (v : yoneda.obj T' ⟶ F),
      (∃ g : yoneda.obj T₀ ⟶ G, g ≫ k = yoneda.map i ≫ v) →
      ∃ l : yoneda.obj T' ⟶ G, l ≫ k = v) :
    (@IsOpenImmersion).presheaf k := by
  obtain ⟨πG, hπG_lfp⟩ := hLfp
  let fG : πG.U ⟶ T := yoneda.preimage (πG.a ≫ k ≫ pF)
  have hfG : yoneda.map fG = πG.a ≫ k ≫ pF := yoneda.map_preimage _
  have : LocallyOfFinitePresentation fG := hπG_lfp
  -- Pull back the atlas `a` along `πG.a ≫ k`.
  obtain ⟨W, pW₁, φ', hW'⟩ := ha_atlas.etale.1 (πG.a ≫ k)
  have : Etale pW₁ := ha_atlas.etale.2 (πG.a ≫ k) φ' pW₁ hW'
  let φ : W ⟶ E := yoneda.preimage φ'
  have hφ' : yoneda.map φ = φ' := yoneda.map_preimage _
  have hW : IsPullback (yoneda.map φ) (yoneda.map pW₁) a (πG.a ≫ k) := by rwa [hφ']
  have hWext : ∀ {Z : Scheme.{u}} {x y : Z ⟶ W}, x ≫ φ = y ≫ φ → x ≫ pW₁ = y ≫ pW₁ → x = y := by
    intro Z x y h1 h2
    apply Functor.map_injective yoneda
    apply hW.hom_ext
    · rw [← Functor.map_comp, h1, Functor.map_comp]
    · rw [← Functor.map_comp, h2, Functor.map_comp]
  have hφ_a : yoneda.map φ ≫ a = yoneda.map pW₁ ≫ πG.a ≫ k := hW.w
  have hφ_r : φ ≫ r = pW₁ ≫ fG := by
    apply Functor.map_injective yoneda
    rw [Functor.map_comp, Functor.map_comp, ← hr, ← Category.assoc, hφ_a, hfG]
    simp only [Category.assoc]
  have : LocallyOfFinitePresentation (φ ≫ r) := by
    rw [hφ_r]; infer_instance
  have : LocallyOfFinitePresentation φ := locallyOfFinitePresentation_of_comp φ r
  -- Step 2: Prove `FormallyEtale φ`, hence `Etale φ`.
  have : FormallyEtale φ := by
    refine ⟨fun {T₀ T'} _ i _ g h w => ?_⟩
    -- First lift `yoneda.map h ≫ a : yoneda.obj T' ⟶ F` to `G` via `hLift`.
    have hsqF : (yoneda.map g ≫ yoneda.map pW₁ ≫ πG.a) ≫ k =
        yoneda.map i ≫ (yoneda.map h ≫ a) := by
      rw [Category.assoc, Category.assoc, ← hφ_a, ← Category.assoc, ← Functor.map_comp, w,
        Functor.map_comp, Category.assoc]
    obtain ⟨lG, hlG⟩ := hLift i (yoneda.map h ≫ a) ⟨yoneda.map g ≫ yoneda.map pW₁ ≫ πG.a, hsqF⟩
    have hlG_i : yoneda.map i ≫ lG = yoneda.map g ≫ yoneda.map pW₁ ≫ πG.a := by
      rw [← cancel_mono k, Category.assoc, hlG, hsqF]
    -- Pull back the étale atlas `πG.a : yoneda.obj πG.U ⟶ G` along `lG`.
    obtain ⟨P, p₂, p₁_hom, hpbP⟩ := πG.isEtaleAtlas.etale.1 lG
    have : Etale p₂ := πG.isEtaleAtlas.etale.2 lG p₁_hom p₂ hpbP
    let p₁ : P ⟶ πG.U := yoneda.preimage p₁_hom
    have hp₁ : yoneda.map p₁ = p₁_hom := yoneda.map_preimage _
    have hpbP' : IsPullback (yoneda.map p₁) (yoneda.map p₂) πG.a lG := by
      rwa [hp₁]
    let s₀ : T₀ ⟶ P :=
      yoneda.preimage (hpbP'.lift (yoneda.map (g ≫ pW₁)) (yoneda.map i) (by
        rw [Functor.map_comp, Category.assoc, hlG_i]))
    have hs₀_p₁ : s₀ ≫ p₁ = g ≫ pW₁ := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]
      dsimp only [s₀]
      rw [yoneda.map_preimage, hpbP'.lift_fst]
    have hs₀_p₂ : s₀ ≫ p₂ = i := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]
      dsimp only [s₀]
      rw [yoneda.map_preimage, hpbP'.lift_snd]
    have : FormallyEtale p₂ := FormallyEtale.of_etale p₂
    obtain ⟨s, ⟨his, hsp₂⟩, hs_uniq⟩ :=
      FormallyEtale.existsUnique_lift (f := p₂) i s₀ (𝟙 T') (by rw [hs₀_p₂, Category.comp_id])
    have hcommW : yoneda.map h ≫ a = yoneda.map (s ≫ p₁) ≫ πG.a ≫ k := by
      calc yoneda.map h ≫ a = lG ≫ k := hlG.symm
        _ = (yoneda.map s ≫ yoneda.map p₂) ≫ lG ≫ k := by
            rw [← Functor.map_comp, hsp₂, yoneda.map_id, Category.id_comp]
        _ = yoneda.map s ≫ (yoneda.map p₁ ≫ πG.a) ≫ k := by
            rw [hpbP'.w, Category.assoc, Category.assoc]
        _ = yoneda.map (s ≫ p₁) ≫ πG.a ≫ k := by
            rw [Functor.map_comp, Category.assoc, Category.assoc]
    let l : T' ⟶ W := yoneda.preimage (hW.lift (yoneda.map h) (yoneda.map (s ≫ p₁)) hcommW)
    have hl_φ : l ≫ φ = h := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]
      dsimp only [l]
      rw [yoneda.map_preimage, hW.lift_fst]
    have hl_p : l ≫ pW₁ = s ≫ p₁ := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]
      dsimp only [l]
      rw [yoneda.map_preimage, hW.lift_snd]
    have hl_i : i ≫ l = g := by
      apply hWext
      · rw [Category.assoc, hl_φ, w]
      · rw [Category.assoc, hl_p, ← Category.assoc, his, hs₀_p₁]
    refine ⟨l, ⟨hl_i, hl_φ⟩, fun l' ⟨hl'_i, hl'_φ⟩ => ?_⟩
    have hl'_G : yoneda.map (l' ≫ pW₁) ≫ πG.a = lG := by
      rw [← cancel_mono k, Category.assoc, Functor.map_comp, Category.assoc, ← hφ_a,
        ← Category.assoc, ← Functor.map_comp, hl'_φ, hlG]
    let s' : T' ⟶ P :=
      yoneda.preimage (hpbP'.lift (yoneda.map (l' ≫ pW₁)) (yoneda.map (𝟙 T')) (by
        rw [hl'_G, yoneda.map_id, Category.id_comp]))
    have hs'_p₁ : s' ≫ p₁ = l' ≫ pW₁ := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]; dsimp only [s']; rw [yoneda.map_preimage, hpbP'.lift_fst]
    have hs'_p₂ : s' ≫ p₂ = 𝟙 T' := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]; dsimp only [s']; rw [yoneda.map_preimage, hpbP'.lift_snd]
    have his' : i ≫ s' = s₀ := by
      apply Functor.map_injective yoneda
      apply hpbP'.hom_ext
      · rw [Functor.map_comp, Category.assoc, ← Functor.map_comp, hs'_p₁, ← Functor.map_comp,
          ← Category.assoc, hl'_i, ← Functor.map_comp, hs₀_p₁]
      · rw [Functor.map_comp, Category.assoc, ← Functor.map_comp, hs'_p₂, ← Functor.map_comp,
          Category.comp_id, ← Functor.map_comp, hs₀_p₂]
    have hs'_eq : s' = s := hs_uniq s' ⟨his', hs'_p₂⟩
    apply hWext
    · rw [hl'_φ, hl_φ]
    · rw [hl_p, ← hs'_p₁, hs'_eq]
  have : Etale φ := TauCeti.AlgebraicGeometry.etale_of_formallyEtale φ
  -- Step 3: Open image `U_open = range φ ⊆ E` characterizes lifting on `E`.
  let U_open : E.Opens :=
    ⟨Set.range φ.base, by rw [← Set.image_univ]; exact (Scheme.Hom.isOpenMap φ) _ isOpen_univ⟩
  have hE_iff : ∀ {Z : Scheme.{u}} (v : Z ⟶ E),
      (∃ z : yoneda.obj Z ⟶ G, z ≫ k = yoneda.map v ≫ a) ↔
        Set.range v.base ⊆ (U_open : Set E) := by
    intro Z v
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨P, p₂, p₁_hom, hpbP⟩ := πG.isEtaleAtlas.etale.1 z
      have : Surjective p₂ := πG.isEtaleAtlas.surjective.2 z p₁_hom p₂ hpbP
      let p₁ : P ⟶ πG.U := yoneda.preimage p₁_hom
      have hp₁ : yoneda.map p₁ = p₁_hom := yoneda.map_preimage _
      have hcommW : yoneda.map (p₂ ≫ v) ≫ a = yoneda.map p₁ ≫ πG.a ≫ k := by
        rw [Functor.map_comp, Category.assoc, ← hz, ← Category.assoc, ← hpbP.w, hp₁,
          Category.assoc]
      let w : P ⟶ W := yoneda.preimage (hW.lift (yoneda.map (p₂ ≫ v)) (yoneda.map p₁) hcommW)
      have hwφ : w ≫ φ = p₂ ≫ v := by
        apply Functor.map_injective yoneda
        rw [Functor.map_comp]
        dsimp only [w]
        rw [yoneda.map_preimage, hW.lift_fst]
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := p₂.surjective x
      exact ⟨w y, by rw [← Scheme.Hom.comp_apply, hwφ, Scheme.Hom.comp_apply]⟩
    · intro hrange
      let P : Scheme.{u} := Limits.pullback φ v
      let p₁ : P ⟶ W := Limits.pullback.fst φ v
      let p₂ : P ⟶ Z := Limits.pullback.snd φ v
      have : Etale p₂ :=
        (inferInstance : MorphismProperty.IsStableUnderBaseChange @Etale).of_isPullback
          (IsPullback.of_hasPullback φ v) inferInstance
      have : Surjective p₂ := ⟨fun x => by
        obtain ⟨w, hw⟩ := hrange ⟨x, rfl⟩
        obtain ⟨y, -, hy₂⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
        exact ⟨y, hy₂⟩⟩
      refine exists_lift_of_etale_surjective hF hG k p₂ (yoneda.map v ≫ a)
        (yoneda.map (p₁ ≫ pW₁) ≫ πG.a) ?_
      rw [Functor.map_comp, Category.assoc, Category.assoc, ← hφ_a, ← Category.assoc,
        ← Functor.map_comp, Limits.pullback.condition, Functor.map_comp, Category.assoc]
  exact presheafOpenImmersion_of_open_on_atlas hF hG k a ha_atlas U_open hE_iff

end HodgeAtoms.Stack
