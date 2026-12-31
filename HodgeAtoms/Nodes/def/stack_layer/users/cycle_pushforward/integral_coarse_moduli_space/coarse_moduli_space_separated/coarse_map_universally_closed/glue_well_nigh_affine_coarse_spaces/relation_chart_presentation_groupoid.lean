module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_scheme_data

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

universe u

/-- Finite locally free groupoid scheme attached to a finite, flat, locally finitely presented
scheme presentation `s : h_S → W'` of a stack in groupoids (Stacks Project, Tag 0DUS). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_presentation_groupoid"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPresentation_groupoid
    (W' : StackInGroupoids.{u}) (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) W')
    (hs : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p) :
    ∃ (B : Scheme.{u}) (G : Stacks.Groupoids.GroupoidScheme B) (eU : G.objects.left ≅ S),
      Stacks.Morphisms.IsFiniteLocallyFree G.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.target.left ∧
      ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
        Nonempty
          ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ∃ w : T ⟶ G.arrows.left,
          w ≫ G.source.left = u₁ ≫ eU.inv ∧ w ≫ G.target.left = u₂ ≫ eU.inv := by
  classical
  obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp⟩ := hs S s
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : Z ⟶ S, e.hom ≫ R.toSource = yoneda.map p₁ := by
    refine ⟨yonedaEquiv (e.hom ≫ R.toSource), ?_⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  have natW : ∀ {c c' : Scheme.{u}ᵒᵖ} (w : c ⟶ c') (z : R.space.obj c),
      (s.naturality w.toLoc).hom.toNatTrans.app ⟨⟨R.toSource.app c z⟩⟩ ≫
        (W'.toSchPseudofunctor.map w.toLoc).toFunctor.map ((R.equiv c).obj ⟨⟨z⟩⟩).iso.hom ≫
        (s.naturality w.toLoc).inv.toNatTrans.app ⟨⟨R.toBase.app c z⟩⟩ ≫
        (s.app ⟨c'⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj S) (X := c')
            (M := ⟨⟨(yoneda.obj S).map w (R.toBase.app c z)⟩⟩)
            (N := ⟨⟨R.toBase.app c' (R.space.map w z)⟩⟩)
            (by exact (NatTrans.naturality_apply R.toBase w z).symm)) =
      (s.app ⟨c'⟩).toFunctor.map
          (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj S) (X := c')
            (M := ⟨⟨(yoneda.obj S).map w (R.toSource.app c z)⟩⟩)
            (N := ⟨⟨R.toSource.app c' (R.space.map w z)⟩⟩)
            (by exact (NatTrans.naturality_apply R.toSource w z).symm)) ≫
        ((R.equiv c').obj ⟨⟨R.space.map w z⟩⟩).iso.hom := by
    intro c c' w z
    have hnat := ((R.naturality w).inv.app ⟨⟨z⟩⟩).w
    dsimp only [Functor.comp_obj, TauCeti.Stack.twoFiberProduct.map,
      TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom] at hnat
    have hnat0 := hnat.symm
    simp only [Category.assoc] at hnat0
    have hfst : ((R.naturality w).inv.app ⟨⟨z⟩⟩).fst =
        Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj S) (X := c')
          (M := ⟨⟨(yoneda.obj S).map w (R.toSource.app c z)⟩⟩)
          (N := ⟨⟨R.toSource.app c' (R.space.map w z)⟩⟩)
          (by exact (NatTrans.naturality_apply R.toSource w z).symm) := Discrete.hom_eq
    have hsnd : ((R.naturality w).inv.app ⟨⟨z⟩⟩).snd =
        Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj S) (X := c')
          (M := ⟨⟨(yoneda.obj S).map w (R.toBase.app c z)⟩⟩)
          (N := ⟨⟨R.toBase.app c' (R.space.map w z)⟩⟩)
          (by exact (NatTrans.naturality_apply R.toBase w z).symm) := Discrete.hom_eq
    rw [hfst, hsnd] at hnat0
    exact hnat0
  obtain ⟨lswap, hlswap_src, hlswap_tgt, hlswap⟩ :
      ∃ l : R.space ⟶ R.space,
        l ≫ R.toSource = R.toBase ∧ l ≫ R.toBase = R.toSource ∧
        ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
          Nonempty (R.objOf (l.app b x) ≅
            ⟨(R.objOf x).snd, (R.objOf x).fst, (R.objOf x).iso.symm⟩) := by
    let θ (c : Scheme.{u}ᵒᵖ) (z : R.space.obj c) :
        (s.app ⟨c⟩).toFunctor.obj ⟨⟨R.toBase.app c z⟩⟩ ≅
          (s.app ⟨c⟩).toFunctor.obj ⟨⟨R.toSource.app c z⟩⟩ :=
      ((R.equiv c).obj ⟨⟨z⟩⟩).iso.symm
    have hθ : ∀ {c c' : Scheme.{u}ᵒᵖ} (w : c ⟶ c') (z : R.space.obj c),
        ((s.naturality w.toLoc).hom.toNatTrans.app ⟨⟨R.toBase.app c z⟩⟩ ≫
            (W'.toSchPseudofunctor.map w.toLoc).toFunctor.map (θ c z).hom ≫
              (s.naturality w.toLoc).inv.toNatTrans.app ⟨⟨R.toSource.app c z⟩⟩) ≫
            (s.app ⟨c'⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj S) (X := c')
                (M := ⟨⟨(yoneda.obj S).map w (R.toSource.app c z)⟩⟩)
                (N := ⟨⟨R.toSource.app c' (R.space.map w z)⟩⟩)
                (NatTrans.naturality_apply R.toSource w z).symm) =
          (s.app ⟨c'⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj S) (X := c')
                (M := ⟨⟨(yoneda.obj S).map w (R.toBase.app c z)⟩⟩)
                (N := ⟨⟨R.toBase.app c' (R.space.map w z)⟩⟩)
                (NatTrans.naturality_apply R.toBase w z).symm) ≫
            (θ c' (R.space.map w z)).hom := by
      intro c c' w z
      have hnat' := natW w z
      dsimp only [θ, Iso.symm_hom]
      have hL : (W'.toSchPseudofunctor.map w.toLoc).toFunctor.map
            ((R.equiv c).obj ⟨⟨z⟩⟩).iso.inv ≫
            (W'.toSchPseudofunctor.map w.toLoc).toFunctor.map
              ((R.equiv c).obj ⟨⟨z⟩⟩).iso.hom =
            𝟙 ((W'.toSchPseudofunctor.map w.toLoc).toFunctor.obj
              ((s.app ⟨c⟩).toFunctor.obj ⟨⟨R.toBase.app c z⟩⟩)) :=
          ((W'.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso
            ((R.equiv c).obj ⟨⟨z⟩⟩).iso).inv_hom_id
      have ha_inv : (s.naturality w.toLoc).inv.toNatTrans.app ⟨⟨R.toSource.app c z⟩⟩ ≫
            (s.naturality w.toLoc).hom.toNatTrans.app ⟨⟨R.toSource.app c z⟩⟩ = 𝟙 _ := by
          simp [Cat.Hom₂.comp_app]
      have hb_hom : (s.naturality w.toLoc).hom.toNatTrans.app ⟨⟨R.toBase.app c z⟩⟩ ≫
            (s.naturality w.toLoc).inv.toNatTrans.app ⟨⟨R.toBase.app c z⟩⟩ = 𝟙 _ := by
          simp [Cat.Hom₂.comp_app]
      have hnat_inv := congrArg (fun k =>
          (s.naturality w.toLoc).hom.toNatTrans.app ⟨⟨R.toBase.app c z⟩⟩ ≫
            (W'.toSchPseudofunctor.map w.toLoc).toFunctor.map
              ((R.equiv c).obj ⟨⟨z⟩⟩).iso.inv ≫
            (s.naturality w.toLoc).inv.toNatTrans.app ⟨⟨R.toSource.app c z⟩⟩ ≫
            k ≫ ((R.equiv c').obj ⟨⟨R.space.map w z⟩⟩).iso.inv) hnat'
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        at hnat_inv
      rw [← Category.assoc ((s.naturality w.toLoc).inv.toNatTrans.app _), ha_inv,
        Category.id_comp,
        ← Category.assoc ((W'.toSchPseudofunctor.map w.toLoc).toFunctor.map _), hL,
        Category.id_comp,
        ← Category.assoc ((s.naturality w.toLoc).hom.toNatTrans.app _), hb_hom,
        Category.id_comp] at hnat_inv
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hnat_inv.symm
    obtain ⟨l, hl⟩ := SpaceRep.exists_lift
      (A := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S) R
      R.toBase R.toSource θ hθ
    have hsrc : l ≫ R.toSource = R.toBase := by
      ext c z
      obtain ⟨e⟩ := hl c z
      change R.toSource.app c (l.app c z) = R.toBase.app c z
      rw [SpaceRep.toSource_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
    have htgt : l ≫ R.toBase = R.toSource := by
      ext c z
      obtain ⟨e⟩ := hl c z
      change R.toBase.app c (l.app c z) = R.toSource.app c z
      rw [SpaceRep.toBase_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
    exact ⟨l, hsrc, htgt, fun b x => hl b x⟩
  have hlswapswap : lswap ≫ lswap = 𝟙 R.space := by
    ext c z
    have _ := R.isEquivalence c
    obtain ⟨e₁⟩ := hlswap c z
    obtain ⟨e₂⟩ := hlswap c (lswap.app c z)
    have ecomp : (R.equiv c).obj ⟨⟨lswap.app c (lswap.app c z)⟩⟩ ≅ (R.equiv c).obj ⟨⟨z⟩⟩ := by
      refine e₂ ≪≫ Limits.CategoricalPullback.mkIso
        (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.snd))
        (Pseudofunctor.ofPresheaf.isoMk (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.fst)) ?_
      have hw := e₁.hom.w
      simp only [Iso.symm_hom] at hw ⊢
      have he1_inv : (R.objOf (lswap.app c z)).iso.inv ≫
            (s.app ⟨c⟩).toFunctor.map e₁.hom.fst =
          (s.app ⟨c⟩).toFunctor.map e₁.hom.snd ≫ (R.objOf z).iso.hom := by
        have h := congrArg (fun k => (R.objOf (lswap.app c z)).iso.inv ≫ k ≫
          (R.objOf z).iso.hom) hw
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
        exact h
      have hfst : (Pseudofunctor.ofPresheaf.isoMk
          (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.snd)).hom = e₁.hom.snd := Discrete.hom_eq
      have hsnd : (Pseudofunctor.ofPresheaf.isoMk
          (Pseudofunctor.ofPresheaf.eq_of_hom e₁.hom.fst)).hom = e₁.hom.fst := Discrete.hom_eq
      rw [hfst, hsnd]
      exact he1_inv.symm
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R.equiv c).preimageIso ecomp).hom
  have htoZ : ∀ {A : Scheme.{u}} (y : R.space.obj (op A)),
      ∃ f : A ⟶ Z, ∀ {b : Scheme.{u}} (w : b ⟶ A),
        e.hom.app (op b) (w ≫ f) = R.space.map w.op y := by
    intro A y
    refine ⟨yonedaEquiv (yonedaEquiv.symm y ≫ e.inv), ?_⟩
    intro b w
    have hf : yoneda.map (yonedaEquiv (yonedaEquiv.symm y ≫ e.inv)) =
        yonedaEquiv.symm y ≫ e.inv := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map]
    calc e.hom.app (op b) (w ≫ yonedaEquiv (yonedaEquiv.symm y ≫ e.inv))
        = (yoneda.map w ≫ yonedaEquiv.symm y).app (op b) (𝟙 b) := by
          have step1 : e.hom.app (op b) (w ≫ yonedaEquiv (yonedaEquiv.symm y ≫ e.inv)) =
              (yoneda.map (w ≫ yonedaEquiv (yonedaEquiv.symm y ≫ e.inv)) ≫ e.hom).app
                (op b) (𝟙 b) := by
            simp
          rw [step1, yoneda.map_comp, hf]
          simp [Category.assoc]
      _ = R.space.map w.op y := by
          rw [yonedaEquiv_symm_naturality_left]
          simp [yonedaEquiv_symm_app_apply]
  have hsrcPt : ∀ {A b : Scheme.{u}} (f : A ⟶ Z) (w : b ⟶ A),
      R.toSource.app (op b) (e.hom.app (op b) (w ≫ f)) = w ≫ f ≫ p₁ := by
    intro A b f w
    have h1 : R.toSource.app (op b) (e.hom.app (op b) (w ≫ f)) =
        (e.hom ≫ R.toSource).app (op b) (w ≫ f) := rfl
    rw [h1, hp₁]
    simp
  have htgtPt : ∀ {A b : Scheme.{u}} (f : A ⟶ Z) (w : b ⟶ A),
      R.toBase.app (op b) (e.hom.app (op b) (w ≫ f)) = w ≫ f ≫ p := by
    intro A b f w
    have h1 : R.toBase.app (op b) (e.hom.app (op b) (w ≫ f)) =
        (e.hom ≫ R.toBase).app (op b) (w ≫ f) := rfl
    rw [h1, hp]
    simp
  obtain ⟨invZ, hinvZ₀⟩ := htoZ (lswap.app (op Z) (e.hom.app (op Z) (𝟙 Z)))
  have hinvZ : ∀ {b : Scheme.{u}} (w : b ⟶ Z),
      e.hom.app (op b) (w ≫ invZ) = lswap.app (op b) (e.hom.app (op b) w) := by
    intro b w
    rw [hinvZ₀ w, ← NatTrans.naturality_apply lswap w.op,
      ← NatTrans.naturality_apply e.hom w.op]
    simp
  have ePoint_inj : ∀ {b : Scheme.{u}} {x y : b ⟶ Z},
      e.hom.app (op b) x = e.hom.app (op b) y → x = y := by
    intro b x y hxy
    have h2 := congrArg (ConcreteCategory.hom (e.inv.app (op b))) hxy
    simpa using h2
  have scheme_eq : ∀ {A T : Scheme.{u}} {g h : A ⟶ T},
      (∀ {b : Scheme.{u}} (v : b ⟶ A), v ≫ g = v ≫ h) → g = h := by
    intro A T g h hgh
    have h1 := hgh (𝟙 A)
    simpa using h1
  have heqZ : ∀ {A : Scheme.{u}} {g h : A ⟶ Z},
      (∀ {b : Scheme.{u}} (v : b ⟶ A),
        e.hom.app (op b) (v ≫ g) = e.hom.app (op b) (v ≫ h)) → g = h :=
    fun hgh => scheme_eq (fun v => ePoint_inj (hgh v))
  have hswap2 : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      lswap.app b (lswap.app b x) = x := by
    intro b x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hlswapswap b) x
    simpa using h
  have hinv_comp : invZ ≫ invZ = 𝟙 Z := by
    apply heqZ
    intro b v
    rw [← Category.assoc, hinvZ, hinvZ, hswap2]
    simp
  haveI : IsIso invZ := ⟨invZ, hinv_comp, hinv_comp⟩
  have hinv_p : invZ ≫ p = p₁ := by
    apply scheme_eq
    intro b v
    rw [← htgtPt, hinvZ]
    have h2 : R.toBase.app (op b) (lswap.app (op b) (e.hom.app (op b) v)) =
        R.toSource.app (op b) (e.hom.app (op b) v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hlswap_tgt (op b)) _
    rw [h2]
    have h3 := hsrcPt (𝟙 Z) v
    simpa using h3
  have hfinS : IsFinite p₁ := by rw [← hinv_p]; infer_instance
  have hflatS : Flat p₁ := by rw [← hinv_p]; infer_instance
  have hlfpS : LocallyOfFinitePresentation p₁ := by rw [← hinv_p]; infer_instance
  obtain ⟨B, G, eU, eR, hfin_src_G, hfin_tgt_G, hsource_eq, htarget_eq, hrep⟩ :=
    finiteGroupoid_scheme_data W' S s R Z e p₁ p hp₁ hp hfinS hfin hflatS hflat hlfpS hlfp
  refine ⟨B, G, eU, hfin_src_G, hfin_tgt_G, fun T u₁ u₂ hiso => ?_⟩
  obtain ⟨wR, hw1, hw2⟩ := hrep T u₁ u₂ hiso
  refine ⟨wR ≫ eR.inv, ?_, ?_⟩
  · have hsrc : eR.inv ≫ G.source.left = p₁ ≫ eU.inv := by
      calc eR.inv ≫ G.source.left
          = eR.inv ≫ (G.source.left ≫ eU.hom) ≫ eU.inv := by simp [Category.assoc]
        _ = p₁ ≫ eU.inv := by rw [← hsource_eq]; simp [Category.assoc]
    rw [Category.assoc, hsrc, ← Category.assoc, hw1]
  · have htgt2 : eR.inv ≫ G.target.left = p ≫ eU.inv := by
      calc eR.inv ≫ G.target.left
          = eR.inv ≫ (G.target.left ≫ eU.hom) ≫ eU.inv := by simp [Category.assoc]
        _ = p ≫ eU.inv := by rw [← htarget_eq]; simp [Category.assoc]
    rw [Category.assoc, htgt2, ← Category.assoc, hw2]

end HodgeAtoms.Stack
