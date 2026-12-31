module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Presentation
import TauCeti.CategoryTheory.Sites.QuotientSheaf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.lft_affine_open_in_site

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u v w

/-- Sections of a sheaf that agree along a covering sieve are equal. -/
private theorem eq_of_sieve_mem {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C}
    {P : Cᵒᵖ ⥤ Type w} (hP : Presheaf.IsSheaf J P) {Y : C} {S : Sieve Y} (hS : S ∈ J Y)
    {s₁ s₂ : P.obj (op Y)}
    (h : ∀ ⦃Z : C⦄ ⦃f : Z ⟶ Y⦄, S.arrows f → P.map f.op s₁ = P.map f.op s₂) : s₁ = s₂ :=
  (((isSheaf_iff_isSheaf_of_type J P).1 hP).isSeparated S hS).ext h

/-- Sections of an fppf sheaf that agree along an fppf covering family are equal. -/
private theorem eq_of_fppf_family {F' : SchemePresheaf.{u}}
    (hF' : Presheaf.IsSheaf Scheme.fppfTopology F') {Y : Scheme.{u}} {ι : Type u}
    {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ Y}
    (hf : Presieve.ofArrows X f ∈ Scheme.fppfPrecoverage Y)
    {s₁ s₂ : F'.obj (op Y)} (h : ∀ i, F'.map (f i).op s₁ = F'.map (f i).op s₂) :
    s₁ = s₂ := by
  have hsep := (((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F').1 hF').isSeparated _
    (Precoverage.generate_mem_toGrothendieck hf))
  exact (Presieve.isSeparatedFor_iff_generate.2 hsep).ext (by rintro _ _ ⟨i⟩; exact h i)

/-- E1: the image of a chart point under `g` descends along `R ⇒ U`: its two pullbacks to `R`
agree, checked on affine opens of `R` lying in the big site. -/
private theorem map_fst_eq_map_snd_of_g (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F F' : SchemePresheaf.{u}}
    (hF' : Presheaf.IsSheaf Scheme.fppfTopology F')
    (q : F ⟶ yoneda.obj S) (q' : F' ⟶ yoneda.obj S)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (g : (spaceRestriction B S hS F q).toFunctor ⟶ (spaceRestriction B S hS F' q').toFunctor)
    {u : F.obj (op π.U)}
    (hu : u ∈ (spaceRestriction B S hS F q).obj
      (op (Stacks.AlgebraicGeometry.siteObject B S hS hπ (q.app (op π.U) u))))
    (hFu : F.map (π.isEtaleAtlas.relativelyRepresentable.fst' π.a).op u =
      F.map (π.isEtaleAtlas.relativelyRepresentable.snd π.a).op u) :
    F'.map (π.isEtaleAtlas.relativelyRepresentable.fst' π.a).op
        (g.app (op (Stacks.AlgebraicGeometry.siteObject B S hS hπ (q.app (op π.U) u))) ⟨u, hu⟩).1 =
      F'.map (π.isEtaleAtlas.relativelyRepresentable.snd π.a).op
        (g.app (op (Stacks.AlgebraicGeometry.siteObject B S hS hπ (q.app (op π.U) u))) ⟨u, hu⟩).1 := by
  set hr := π.isEtaleAtlas.relativelyRepresentable with hrdef
  set p₁ := hr.fst' π.a with hp₁
  set p₂ := hr.snd π.a with hp₂
  set XU := Stacks.AlgebraicGeometry.siteObject B S hS hπ (q.app (op π.U) u) with hXU
  have : Etale p₂ := π.isEtaleAtlas.etale_snd π.a
  have hW : ∀ r : hr.pullback π.a, ∃ W : (hr.pullback π.a).Opens,
      IsAffineOpen W ∧ r ∈ W ∧ B.Contains W :=
    fun r => exists_isAffineOpen_contains_of_locallyOfFiniteType B p₂ hπ r
  choose W hWa hWm hWc using hW
  have hcov : Presieve.ofArrows (fun r => ((W r) : Scheme.{u})) (fun r => (W r).ι) ∈
      Scheme.fppfPrecoverage (hr.pullback π.a) := by
    apply Scheme.zariskiPrecoverage_le_fppfPrecoverage
    refine (Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).2 ⟨fun x => ?_,
      fun i => inferInstance⟩
    refine ⟨x, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hWm x
  refine eq_of_fppf_family hF' hcov ?_
  intro r
  set XW := Stacks.AlgebraicGeometry.siteObject B S hS (hWc r) ((W r).ι ≫ p₁ ≫ q.app (op π.U) u) with hXW
  have hpq : p₁ ≫ q.app (op π.U) u = p₂ ≫ q.app (op π.U) u := by
    have h := congrArg (q.app (op (hr.pullback π.a))) hFu
    simpa [NatTrans.naturality_apply] using h
  let v₁ : XW ⟶ XU := Over.homMk (ObjectProperty.homMk ((W r).ι ≫ p₁)) (by
    apply ObjectProperty.hom_ext
    show ((W r).ι ≫ p₁) ≫ q.app (op π.U) u = (W r).ι ≫ p₁ ≫ q.app (op π.U) u
    simp only [Category.assoc])
  let v₂ : XW ⟶ XU := Over.homMk (ObjectProperty.homMk ((W r).ι ≫ p₂)) (by
    apply ObjectProperty.hom_ext
    show ((W r).ι ≫ p₂) ≫ q.app (op π.U) u = (W r).ι ≫ p₁ ≫ q.app (op π.U) u
    simp only [Category.assoc, hpq])
  have hv₁ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v₁ = (W r).ι ≫ p₁ := rfl
  have hv₂ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v₂ = (W r).ι ≫ p₂ := rfl
  have key₁ := congrArg Subtype.val (g.naturality_apply (op v₁) ⟨u, hu⟩)
  have key₂ := congrArg Subtype.val (g.naturality_apply (op v₂) ⟨u, hu⟩)
  simp only [Subfunctor.toFunctor_map] at key₁
  simp only [Subfunctor.toFunctor_map] at key₂
  have hx : (spaceRestriction B S hS F q).toFunctor.map (op v₁) ⟨u, hu⟩ =
      (spaceRestriction B S hS F q).toFunctor.map (op v₂) ⟨u, hu⟩ := by
    apply Subtype.ext
    show F.map ((W r).ι ≫ p₁).op u = F.map ((W r).ι ≫ p₂).op u
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    simp only [types_comp_apply]
    rw [hFu]
  calc F'.map ((W r).ι).op (F'.map p₁.op (g.app (op XU) ⟨u, hu⟩).1)
      = F'.map ((W r).ι ≫ p₁).op (g.app (op XU) ⟨u, hu⟩).1 := by simp
    _ = (g.app (op XW) ((spaceRestriction B S hS F q).toFunctor.map (op v₁) ⟨u, hu⟩)).1 :=
        key₁.symm
    _ = (g.app (op XW) ((spaceRestriction B S hS F q).toFunctor.map (op v₂) ⟨u, hu⟩)).1 := by
        rw [hx]
    _ = F'.map ((W r).ι ≫ p₂).op (g.app (op XU) ⟨u, hu⟩).1 := key₂
    _ = F'.map ((W r).ι).op (F'.map p₂.op (g.app (op XU) ⟨u, hu⟩).1) := by simp

/-- Two morphisms out of an fppf sheaf into an fppf sheaf that agree after an étale atlas are
equal: the atlas is fppf locally surjective, hence an epimorphism of sheaves. -/
private theorem eq_of_etaleAtlas_comp_eq {F F' : SchemePresheaf.{u}}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) (hF' : Presheaf.IsSheaf Scheme.fppfTopology F')
    {U : Scheme.{u}} {a : yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas a) (f₁ f₂ : F ⟶ F')
    (h : a ≫ f₁ = a ≫ f₂) : f₁ = f₂ := by
  have := Spaces.isLocallySurjective_atlasSheafHom hF ha
  let Φ := sheafCompose Scheme.fppfTopology uliftFunctor.{u + 1, u}
  let g₁ : (⟨F, hF⟩ : Sheaf Scheme.fppfTopology (Type u)) ⟶ ⟨F', hF'⟩ := ObjectProperty.homMk f₁
  let g₂ : (⟨F, hF⟩ : Sheaf Scheme.fppfTopology (Type u)) ⟶ ⟨F', hF'⟩ := ObjectProperty.homMk f₂
  have key : Spaces.atlasSheafHom hF a ≫ Φ.map g₁ = Spaces.atlasSheafHom hF a ≫ Φ.map g₂ := by
    apply ObjectProperty.hom_ext
    ext T ⟨x⟩
    have hx := congrArg (fun φ : yoneda.obj U ⟶ F' => φ.app T x) h
    simp only [NatTrans.comp_app, types_comp_apply] at hx
    change ULift.up (f₁.app T (a.app T x)) = ULift.up (f₂.app T (a.app T x))
    rw [hx]
  have h' := (cancel_epi _).1 key
  ext T x
  have := congrArg (fun φ => (φ.hom.app T (ULift.up x)).down) h'
  simpa [Φ, g₁, g₂] using this

/-- Uniqueness half: a morphism over `S` is determined by its values on the chart point, a section
over a scheme of `B`. -/
private theorem hom_eq_of_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F F' : SchemePresheaf.{u}}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hF' : Presheaf.IsSheaf Scheme.fppfTopology F')
    (q : F ⟶ yoneda.obj S) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (f₁ f₂ : F ⟶ F')
    (h : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (x : (spaceRestriction B S hS F q).toFunctor.obj X),
      f₁.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
        f₂.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) :
    f₁ = f₂ := by
  refine eq_of_etaleAtlas_comp_eq hF hF' π.isEtaleAtlas f₁ f₂ ?_
  let u : F.obj (op π.U) := yonedaEquiv π.a
  let X : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hπ (q.app (op π.U) u)
  have hx : u ∈ (spaceRestriction B S hS F q).obj (op X) :=
    (mem_spaceRestriction_iff B S hS F q (op X) u).2 rfl
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_comp]
  exact h (op X) ⟨u, hx⟩

/-- If `F` is an fppf sheaf over `S` with an étale
presentation by a scheme of `B` and `F'` is any fppf sheaf over `S`, every morphism
between their restrictions to the big fppf site of `S` comes from exactly one morphism `F ⟶ F'`
over `S`. One big site containing the presentation suffices. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_full"]
theorem existsUnique_hom_of_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F F' : SchemePresheaf.{u}}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hF' : Presheaf.IsSheaf Scheme.fppfTopology F')
    (q : F ⟶ yoneda.obj S) (q' : F' ⟶ yoneda.obj S)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (g : (spaceRestriction B S hS F q).toFunctor ⟶ (spaceRestriction B S hS F' q').toFunctor) :
    ∃! f : F ⟶ F', f ≫ q' = q ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (x : (spaceRestriction B S hS F q).toFunctor.obj X),
        (g.app X x).1 = f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 := by
  obtain ⟨f, hf⟩ : ∃ f : F ⟶ F', f ≫ q' = q ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (x : (spaceRestriction B S hS F q).toFunctor.obj X),
        (g.app X x).1 = f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 := by
    -- existence: descend the image of the chart point along `R ⇒ U` (see the node sketch)
    set hr := π.isEtaleAtlas.relativelyRepresentable with hrdef
    let u : F.obj (op π.U) := yonedaEquiv π.a
    let XU := Stacks.AlgebraicGeometry.siteObject B S hS hπ (q.app (op π.U) u)
    have hu : u ∈ (spaceRestriction B S hS F q).obj (op XU) :=
      (mem_spaceRestriction_iff B S hS F q (op XU) u).2 rfl
    have hFu : F.map (hr.fst' π.a).op u = F.map (hr.snd π.a).op u := by
      have hw : π.a.app (op (hr.pullback π.a)) (hr.fst' π.a) =
          π.a.app (op (hr.pullback π.a)) (hr.snd π.a) := by
        have h := congrArg yonedaEquiv (hr.isPullback' π.a).w
        simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using h
      have e1 := π.a.naturality_apply (hr.fst' π.a).op (𝟙 π.U)
      have e2 := π.a.naturality_apply (hr.snd π.a).op (𝟙 π.U)
      simp at e1 e2
      exact (e1.symm.trans hw).trans e2
    let t : F'.obj (op π.U) := (g.app (op XU) ⟨u, hu⟩).1
    have hE1 := map_fst_eq_map_snd_of_g B S hS hF' q q' π hπ g hu hFu
    let φ : Scheme.fppfTopology.uliftYoneda.{u + 1}.obj π.U ⟶
        Spaces.uliftSheaf hF' :=
      Spaces.atlasSheafHom hF' (yonedaEquiv.symm t)
    have hφ : Scheme.fppfTopology.uliftYoneda.{u + 1}.map (hr.fst' π.a) ≫ φ =
        Scheme.fppfTopology.uliftYoneda.{u + 1}.map (hr.snd π.a) ≫ φ := by
      show Scheme.fppfTopology.uliftYoneda.{u + 1}.map (hr.fst' π.a) ≫
          Spaces.atlasSheafHom hF' (yonedaEquiv.symm t) = _
      rw [Spaces.uliftYoneda_map_atlasSheafHom, Spaces.uliftYoneda_map_atlasSheafHom]
      congr 1
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      exact hE1
    let Φ : Spaces.uliftSheaf hF ⟶ Spaces.uliftSheaf hF' :=
      (Spaces.spacePresentation hF π.isEtaleAtlas).inv ≫
        TauCeti.CategoryTheory.quotientSheaf.desc φ hφ
    let f : F ⟶ F' :=
      { app := fun T => ↾fun (x : F.obj T) => (Φ.hom.app T (ULift.up x)).down
        naturality := by
          intro T T' j
          ext x
          have h := congrArg ULift.down (Φ.hom.naturality_apply j
            (ULift.up x : (Spaces.uliftSheaf hF).obj.obj T))
          simpa using h }
    have keym : Spaces.atlasSheafHom hF π.a ≫ Φ =
        Spaces.atlasSheafHom hF' (yonedaEquiv.symm t) := by
      show Spaces.atlasSheafHom hF π.a ≫
          ((Spaces.spacePresentation hF π.isEtaleAtlas).inv ≫
            TauCeti.CategoryTheory.quotientSheaf.desc φ hφ) = _
      rw [← Category.assoc, Spaces.atlasSheafHom_spacePresentation_inv,
        TauCeti.CategoryTheory.quotientSheaf.π_desc]
    have key : π.a ≫ f = yonedaEquiv.symm t := by
      have he : (Spaces.atlasSheafHom hF π.a).hom.app (op π.U)
          (ULift.up (𝟙 π.U)) = ULift.up u := by
        apply ULift.ext
        rw [Spaces.atlasSheafHom_hom_app_down]
        rfl
      have h2 := congrArg (fun ψ => ψ.hom.app (op π.U) (ULift.up (𝟙 π.U))) keym
      have hcomp : (Spaces.atlasSheafHom hF π.a ≫ Φ).hom.app (op π.U)
            (ULift.up (𝟙 π.U)) =
          Φ.hom.app (op π.U) ((Spaces.atlasSheafHom hF π.a).hom.app
            (op π.U) (ULift.up (𝟙 π.U))) := rfl
      have hR : ((Spaces.atlasSheafHom hF' (yonedaEquiv.symm t)).hom.app
          (op π.U) (ULift.up (𝟙 π.U))).down = t := by
        rw [Spaces.atlasSheafHom_hom_app_down]
        exact (yonedaEquiv_symm_app_apply t (op π.U) (𝟙 π.U)).trans (by simp)
      have hΦu : (Φ.hom.app (op π.U) (ULift.up u)).down = t := by
        rw [← he, ← hcomp, h2]; exact hR
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hΦu
    have hfq : f ≫ q' = q := by
      refine eq_of_etaleAtlas_comp_eq hF (F' := yoneda.obj S)
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology (yoneda.obj S)).2
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S)))
        π.isEtaleAtlas (f ≫ q') q ?_
      rw [← Category.assoc, key]
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (mem_spaceRestriction_iff B S hS F' q' (op XU) t).1 (g.app (op XU) ⟨u, hu⟩).2
    have hagree : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
        (x : (spaceRestriction B S hS F q).toFunctor.obj X),
        (g.app X x).1 = f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 := by
      intro X x
      have hcont : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsContinuous
          (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology.{u} :=
        bigFppfOver_toScheme_isContinuous_fppf B S hS
      have hsheafbig : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op ⋙ F') :=
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf _ _ _ hF'
      have hloc := Spaces.isLocallySurjective_atlasSheafHom hF π.isEtaleAtlas
      have hcovT : Presheaf.imageSieve (Spaces.atlasSheafHom hF π.a).hom
            (ULift.up x.1) ∈
          Scheme.fppfTopology ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop) :=
        Presheaf.imageSieve_mem _ _ _
      have hcoc := bigFppfOver_toScheme_isCocontinuous_fppf B S hS
      have hcovX := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).cover_lift
        (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology hcovT
      refine eq_of_sieve_mem hsheafbig hcovX ?_
      intro Y h hh
      have hh' : Presheaf.imageSieve (Spaces.atlasSheafHom hF π.a).hom
            (ULift.up x.1 : (Spaces.uliftSheaf hF).obj.obj
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h) := hh
      obtain ⟨t0, ht0⟩ := hh'
      obtain ⟨v⟩ := t0
      have hvF : F.map v.op u = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h).op x.1 := by
        have hdown := congrArg ULift.down ht0
        rw [Spaces.atlasSheafHom_hom_app_down, Spaces.uliftSheaf_map_down] at hdown
        have e := π.a.naturality_apply v.op (𝟙 π.U)
        simp at e
        exact e.symm.trans hdown
      have hvq : v ≫ q.app (op π.U) u = B.inclusion.map Y.hom := by
        have h1 := congrArg (q.app (op _)) hvF
        simp at h1
        rw [h1]
        show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ q.app _ x.1 = B.inclusion.map Y.hom
        have hxmem : q.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1 =
            B.inclusion.map X.unop.hom :=
          (mem_spaceRestriction_iff B S hS F q X x.1).1 x.2
        rw [hxmem]
        have hw := congrArg B.inclusion.map (Over.w h)
        simp only [Functor.map_comp] at hw
        exact hw
      let vOver : Y ⟶ XU := Over.homMk (ObjectProperty.homMk v) (by
        apply ObjectProperty.hom_ext
        show v ≫ q.app (op π.U) u = B.inclusion.map Y.hom
        exact hvq)
      have hvOver : (Over.Hom.left vOver).hom = v := rfl
      have keyh := congrArg Subtype.val (g.naturality_apply (op h) x)
      have keyv := congrArg Subtype.val (g.naturality_apply (op vOver) ⟨u, hu⟩)
      have hxYY : (spaceRestriction B S hS F q).toFunctor.map (op h) x =
          (spaceRestriction B S hS F q).toFunctor.map (op vOver) ⟨u, hu⟩ := by
        apply Subtype.ext
        show F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h).op x.1 = F.map v.op u
        exact hvF.symm
      have ht_eq : t = f.app (op π.U) u := by
        have h := congrArg yonedaEquiv key
        simpa [yonedaEquiv_comp] using h.symm
      calc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op ⋙ F').map h.op (g.app X x).1
          = (g.app (op Y) ((spaceRestriction B S hS F q).toFunctor.map (op h) x)).1 := by
            simpa using keyh.symm
        _ = (g.app (op Y)
              ((spaceRestriction B S hS F q).toFunctor.map (op vOver) ⟨u, hu⟩)).1 := by
            rw [hxYY]
        _ = F'.map v.op t := keyv
        _ = F'.map v.op (f.app (op π.U) u) :=
            congrArg (F'.map v.op) ht_eq
        _ = F'.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h).op
              (f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) := by
            have e1 := f.naturality_apply v.op u
            have e2 := f.naturality_apply ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h).op x.1
            rw [hvF] at e1
            exact e1.symm.trans e2
        _ = ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op ⋙ F').map h.op
              (f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)) x.1) := rfl
    exact ⟨f, hfq, hagree⟩
  refine ⟨f, hf, fun f' hf' => ?_⟩
  exact hom_eq_of_spaceRestriction B S hS hF hF' q π hπ f' f
    (fun X x => (hf'.2 X x).symm.trans (hf.2 X x))

end HodgeAtoms.Stack.StacksBridge
