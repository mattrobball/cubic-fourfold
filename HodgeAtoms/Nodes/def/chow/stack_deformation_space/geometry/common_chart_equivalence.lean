module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful
import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism `F : X ⟶ Y` of stacks over `Z` with a common chart over a smooth atlas of `Z` is an
equivalence: if `a : h_V ⟶ X` is the pullback of the atlas to `X` and `a ≫ F` is its pullback to
`Y`, then `F` is an equivalence on every fibre. -/
@[blueprint "stack_equivalence_of_common_chart"]
theorem isEquivalence_of_common_chart {S : Scheme.{u}} {X Y : StackInGroupoids.{u}}
    (Z : StackOver S) (F : StackInGroupoids.Hom X Y) (pY : StackInGroupoids.Hom Y Z.X)
    (A : SmoothAtlas Z.X.toSchPseudofunctor) {V : Scheme.{u}} (g : V ⟶ A.U)
    (a : StackInGroupoids.Hom (schemeStack V) X)
    (cellX : @Iso ((schemeStack V).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp (F.vcomp pY)) ((schemeStackMap g).vcomp A.map))
    (cellY : @Iso ((schemeStack V).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((a.vcomp F).vcomp pY) ((schemeStackMap g).vcomp A.map))
    (hcell : ∀ (T : Scheme.{u}) (x : (schemeStack V).toSchPseudofunctor.obj (.mk (op T))),
      HEq ((cellX.hom.as.app (.mk (op T))).toNatTrans.app x)
        ((cellY.hom.as.app (.mk (op T))).toNatTrans.app x))
    (hX : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (F.vcomp pY) A.map a
      (schemeStackMap g) cellX).app ⟨b⟩).toFunctor.IsEquivalence)
    (hY : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} pY A.map
      (a.vcomp F) (schemeStackMap g) cellY).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∀ b : Scheme.{u}ᵒᵖ, (F.app ⟨b⟩).toFunctor.IsEquivalence := by
  have hdisc : ∀ {T : Scheme.{u}} (U : Scheme.{u})
      {o o' : (schemeStack T).toSchPseudofunctor.obj (.mk (op U))} (m n : o ⟶ o'), m = n := by
    intro T U o o' m n
    exact @Subsingleton.elim (o.down ⟶ o'.down) _ m n
  have hobj : ∀ {T U : Scheme.{u}} {v v' : U ⟶ T}
      (_ : (show (schemeStack T).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨v⟩⟩) ⟶ ⟨⟨v'⟩⟩),
        v = v' := by
    intro T U v v' m
    exact Discrete.eq_of_hom m
  -- a chart point for an object of `X` whose image in `Z` lifts to the atlas
  have hchartX : ∀ (U : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op U))) (s : U ⟶ A.U)
      (α : ((F.vcomp pY).app (.mk (op U))).toFunctor.obj x ≅
        (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨s⟩⟩),
      ∃ (v : U ⟶ V) (e : (a.app (.mk (op U))).toFunctor.obj ⟨⟨v⟩⟩ ≅ x) (hv : v ≫ g = s),
        ((F.vcomp pY).app (.mk (op U))).toFunctor.map e.hom ≫ α.hom =
          (cellX.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ ≫
            eqToHom (congrArg (fun m => (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨m⟩⟩) hv) := by
    intro U x s α
    have := hX (op U)
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (F.vcomp pY) A.map a
      (schemeStackMap g) cellX
    let Q : Limits.CategoricalPullback ((F.vcomp pY).app (.mk (op U))).toFunctor
        (A.map.app (.mk (op U))).toFunctor := ⟨x, ⟨⟨s⟩⟩, α⟩
    let w := (L.app (.mk (op U))).toFunctor.objPreimage Q
    let i : (L.app (.mk (op U))).toFunctor.obj ⟨⟨w.down.as⟩⟩ ≅ Q :=
      (L.app (.mk (op U))).toFunctor.objObjPreimageIso Q
    have hv : w.down.as ≫ g = s := hobj i.hom.snd
    refine ⟨w.down.as, (Limits.CategoricalPullback.π₁ _ _).mapIso i, hv, ?_⟩
    have hsnd : i.hom.snd = eqToHom (congrArg (fun m => (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨m⟩⟩)) hv) := hdisc U _ _
    have h := i.hom.w
    rw [hsnd] at h
    erw [eqToHom_map] at h
    exact h
  -- the images in `Y` of two chart points agree only if the chart points do
  have hchartY : ∀ (U : Scheme.{u}) (v v' : U ⟶ V) (hv : v ≫ g = v' ≫ g)
      (m : (F.app (.mk (op U))).toFunctor.obj ((a.app (.mk (op U))).toFunctor.obj ⟨⟨v⟩⟩) ⟶
        (F.app (.mk (op U))).toFunctor.obj ((a.app (.mk (op U))).toFunctor.obj ⟨⟨v'⟩⟩))
      (_ : (pY.app (.mk (op U))).toFunctor.map m ≫
          (cellY.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v'⟩⟩ =
        (cellY.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ ≫
          eqToHom (congrArg (fun m => (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨m⟩⟩) hv)),
      ∃ h : v = v', m = eqToHom (congrArg (fun w => (F.app (.mk (op U))).toFunctor.obj
        ((a.app (.mk (op U))).toFunctor.obj ⟨⟨w⟩⟩)) h) := by
    intro U v v' hv m hm
    have := hY (op U)
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} pY A.map (a.vcomp F)
      (schemeStackMap g) cellY
    let n : (L.app (.mk (op U))).toFunctor.obj ⟨⟨v⟩⟩ ⟶ (L.app (.mk (op U))).toFunctor.obj ⟨⟨v'⟩⟩ :=
      { fst := m
        snd := eqToHom (congrArg (fun m => (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨m⟩⟩)) hv)
        w := by
          change (pY.app (.mk (op U))).toFunctor.map m ≫
              (cellY.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v'⟩⟩ =
            (cellY.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ ≫
              (A.map.app (.mk (op U))).toFunctor.map (eqToHom _)
          erw [eqToHom_map]
          exact hm }
    obtain ⟨k, hk⟩ := (L.app (.mk (op U))).toFunctor.map_surjective n
    have h : v = v' := hobj k
    subst h
    refine ⟨rfl, ?_⟩
    have hk1 : k = 𝟙 _ := hdisc U _ _
    rw [hk1] at hk
    have h3 := ((L.app (.mk (op U))).toFunctor.map_id _).symm.trans hk
    exact (congrArg (fun f => f.fst) h3).symm
  -- the two cells agree
  have hcellYX : ∀ (U : Scheme.{u}) (v : U ⟶ V),
      (cellY.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ =
        (cellX.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ := fun U v =>
    (eq_of_heq (hcell U _)).symm
  have hfull : ∀ (U : Scheme.{u}) (x x' : X.toSchPseudofunctor.obj (.mk (op U))) (s : U ⟶ A.U)
      (α : ((F.vcomp pY).app (.mk (op U))).toFunctor.obj x ≅
        (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨s⟩⟩)
      (z : (F.app (.mk (op U))).toFunctor.obj x ⟶ (F.app (.mk (op U))).toFunctor.obj x'),
      ∃ y : x ⟶ x', (F.app (.mk (op U))).toFunctor.map y = z := by
    intro U x x' s α z
    have := Y.isGroupoid U
    obtain ⟨v, e, hv, he⟩ := hchartX U x s α
    let α' : ((F.vcomp pY).app (.mk (op U))).toFunctor.obj x' ≅
        (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨s⟩⟩ :=
      (pY.app (.mk (op U))).toFunctor.mapIso (asIso z).symm ≪≫ α
    obtain ⟨v', e', hv', he'⟩ := hchartX U x' s α'
    have hvv : v ≫ g = v' ≫ g := hv.trans hv'.symm
    let m := (F.app (.mk (op U))).toFunctor.map e.hom ≫ z ≫
      (F.app (.mk (op U))).toFunctor.map e'.inv
    have hm : (pY.app (.mk (op U))).toFunctor.map m ≫
          (cellY.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v'⟩⟩ =
        (cellY.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ ≫
          eqToHom (congrArg (fun m => (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨m⟩⟩) hvv) := by
      have hc' : (cellX.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v'⟩⟩ =
          (pY.app (.mk (op U))).toFunctor.map ((F.app (.mk (op U))).toFunctor.map e'.hom) ≫
            (pY.app (.mk (op U))).toFunctor.map (inv z) ≫ α.hom ≫
            eqToHom (congrArg (fun m => (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨m⟩⟩)
              hv').symm := by
        have h1 : (pY.app (.mk (op U))).toFunctor.map ((F.app (.mk (op U))).toFunctor.map e'.hom) ≫
              (pY.app (.mk (op U))).toFunctor.map (inv z) ≫ α.hom =
            (cellX.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v'⟩⟩ ≫
              eqToHom (congrArg (fun m => (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨m⟩⟩) hv') := he'
        have hg1 : ∀ {C : Type (u + 1)} [Category.{u} C] {P Q R S' T : C} (A₁ : P ⟶ Q)
            (B₁ : Q ⟶ R) (A₂ : R ⟶ S') (c : P ⟶ T) (h : T = S'),
            A₁ ≫ B₁ ≫ A₂ = c ≫ eqToHom h → c = A₁ ≫ B₁ ≫ A₂ ≫ eqToHom h.symm := by
          intro C _ P Q R S' T A₁ B₁ A₂ c h hh
          subst h
          rw [eqToHom_refl, Category.comp_id] at hh
          rw [← hh, eqToHom_refl, Category.comp_id]
        exact hg1 _ _ _ _ _ h1
      have h0 : (pY.app (.mk (op U))).toFunctor.map ((F.app (.mk (op U))).toFunctor.map e.hom) ≫
            α.hom = (cellX.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ ≫
            eqToHom (congrArg (fun m => (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨m⟩⟩) hv) := he
      have h2 : (pY.app (.mk (op U))).toFunctor.map m ≫
            (pY.app (.mk (op U))).toFunctor.map ((F.app (.mk (op U))).toFunctor.map e'.hom) ≫
            (pY.app (.mk (op U))).toFunctor.map (inv z) =
          (pY.app (.mk (op U))).toFunctor.map ((F.app (.mk (op U))).toFunctor.map e.hom) := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        simp only [m, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp, IsIso.hom_inv_id, Category.comp_id]
      rw [hcellYX, hcellYX, hc']
      change (pY.app (.mk (op U))).toFunctor.map m ≫ _ = _
      have hg2 : ∀ {C : Type (u + 1)} [Category.{u} C] {P Q R S' T W' M : C} (m₁ : P ⟶ Q)
          (f₁ : Q ⟶ R) (b₁ : R ⟶ S') (α₁ : S' ⟶ T) (e₁ : P ⟶ S') (c : P ⟶ M) (h : M = T)
          (k : T = W') (_ : m₁ ≫ f₁ ≫ b₁ = e₁) (_ : e₁ ≫ α₁ = c ≫ eqToHom h),
          m₁ ≫ f₁ ≫ b₁ ≫ α₁ ≫ eqToHom k = c ≫ eqToHom (h.trans k) := by
        intro C _ P Q R S' T W' M m₁ f₁ b₁ α₁ e₁ c h k h₁ h₂
        subst h k
        simp only [eqToHom_refl, Category.comp_id] at h₂ ⊢
        rw [← h₂, ← h₁]
        simp only [Category.assoc]
      exact hg2 _ _ _ _ _ _ _ _ h2 h0
    obtain ⟨h, hmm⟩ := hchartY U v v' hvv m hm
    subst h
    rw [eqToHom_refl] at hmm
    refine ⟨e.inv ≫ e'.hom, ?_⟩
    have h1 : (F.app (.mk (op U))).toFunctor.map e.hom ≫ z ≫
        (F.app (.mk (op U))).toFunctor.map e'.inv = 𝟙 _ := hmm
    calc (F.app (.mk (op U))).toFunctor.map (e.inv ≫ e'.hom)
        = (F.app (.mk (op U))).toFunctor.map e.inv ≫
            ((F.app (.mk (op U))).toFunctor.map e.hom ≫ z ≫
              (F.app (.mk (op U))).toFunctor.map e'.inv) ≫
            (F.app (.mk (op U))).toFunctor.map e'.hom := by
          rw [h1, Category.id_comp, Functor.map_comp]
      _ = z := by
          simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have hfaith : ∀ (U : Scheme.{u}) (x x' : X.toSchPseudofunctor.obj (.mk (op U))) (s : U ⟶ A.U)
      (α : ((F.vcomp pY).app (.mk (op U))).toFunctor.obj x ≅
        (A.map.app (.mk (op U))).toFunctor.obj ⟨⟨s⟩⟩) (y y' : x ⟶ x'),
      (F.app (.mk (op U))).toFunctor.map y = (F.app (.mk (op U))).toFunctor.map y' → y = y' := by
    intro U x x' s α y y' hy
    have := X.isGroupoid U
    obtain ⟨v, e, hv, he⟩ := hchartX U x s α
    let ψ := e.hom ≫ y ≫ inv y' ≫ e.inv
    have hψ : (F.app (.mk (op U))).toFunctor.map ψ = 𝟙 _ := by
      simp only [ψ, Functor.map_comp]
      rw [hy, ← Functor.map_comp_assoc _ y' (inv y'), IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id]
    have := hX (op U)
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (F.vcomp pY) A.map a
      (schemeStackMap g) cellX
    let n : (L.app (.mk (op U))).toFunctor.obj ⟨⟨v⟩⟩ ⟶ (L.app (.mk (op U))).toFunctor.obj ⟨⟨v⟩⟩ :=
      { fst := ψ
        snd := 𝟙 _
        w := by
          change (pY.app (.mk (op U))).toFunctor.map ((F.app (.mk (op U))).toFunctor.map ψ) ≫
              (cellX.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ =
            (cellX.hom.as.app (.mk (op U))).toNatTrans.app ⟨⟨v⟩⟩ ≫
              (A.map.app (.mk (op U))).toFunctor.map (𝟙 _)
          rw [hψ, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
    obtain ⟨k, hk⟩ := (L.app (.mk (op U))).toFunctor.map_surjective n
    have hk1 : k = 𝟙 _ := hdisc U _ _
    rw [hk1] at hk
    have h3 := ((L.app (.mk (op U))).toFunctor.map_id _).symm.trans hk
    have hψ1 : ψ = 𝟙 _ := (congrArg (fun f => f.fst) h3).symm
    have h1 := congrArg (fun f => e.inv ≫ f ≫ e.hom) hψ1
    simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      Category.id_comp] at h1
    rwa [IsIso.comp_inv_eq, Category.id_comp] at h1
  -- a covering sieve on which objects of `Z` lift to the atlas
  have hcover : ∀ (U : Scheme.{u}) (z : Z.X.toSchPseudofunctor.obj (.mk (op U))),
      ∃ R ∈ Scheme.fppfTopology U, ∀ ⦃W : Scheme.{u}⦄ (f : W ⟶ U), R f →
        ∃ s : W ⟶ A.U, Nonempty ((Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z ≅
          (A.map.app (.mk (op W))).toFunctor.obj ⟨⟨s⟩⟩) := by
    intro U z
    obtain ⟨cov, e, s, ε, het, hsurj⟩ := StacksBridge.atlasLift_exists A z
    refine ⟨Sieve.generate (Presieve.singleton e), ?_, ?_⟩
    · have hR : Presieve.singleton e ∈ Scheme.fppfPrecoverage U := by
        refine ⟨?_, ?_⟩
        · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
          intro p
          obtain ⟨q, hq⟩ := e.surjective p
          exact ⟨cov, e, Presieve.singleton_self e, q, hq⟩
        · intro W f hf
          cases hf
          exact ⟨inferInstance, inferInstance⟩
      exact Precoverage.generate_mem_toGrothendieck hR
    · rintro W f ⟨W', h, e', he', rfl⟩
      cases he'
      refine ⟨h ≫ s, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapComp e.op.toLoc h.op.toLoc)).app z ≪≫
        (Z.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso ε.symm ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality h.op.toLoc)).app ⟨⟨s⟩⟩).symm
  have hcoverX : ∀ (U : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op U))),
      ∃ R ∈ Scheme.fppfTopology U, ∀ ⦃W : Scheme.{u}⦄ (f : W ⟶ U), R f →
        ∃ s : W ⟶ A.U, Nonempty (((F.vcomp pY).app (.mk (op W))).toFunctor.obj
            ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≅
          (A.map.app (.mk (op W))).toFunctor.obj ⟨⟨s⟩⟩) := by
    intro U x
    obtain ⟨R, hR, h⟩ := hcover U (((F.vcomp pY).app (.mk (op U))).toFunctor.obj x)
    refine ⟨R, hR, fun W f hf => ?_⟩
    obtain ⟨s, ⟨i⟩⟩ := h f hf
    exact ⟨s, ⟨(Cat.Hom.toNatIso ((F.vcomp pY).naturality f.op.toLoc)).app x ≪≫ i⟩⟩
  have : Pseudofunctor.StrongTrans.IsLocallyFull F Scheme.fppfTopology := by
    refine ⟨fun {U M N} z => ?_⟩
    obtain ⟨R, hR, h⟩ := hcoverX U M
    refine ⟨R, hR, fun W f hf => ?_⟩
    obtain ⟨s, ⟨α⟩⟩ := h f hf
    obtain ⟨y, hy⟩ := hfull W _ ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj N) s α
      ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).hom.app M ≫
        (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.map z ≫
        (Cat.Hom.toNatIso (F.naturality f.op.toLoc)).inv.app N)
    refine ⟨y, ?_⟩
    rw [Pseudofunctor.StrongTrans.mapPullHom_def, hy]
    change (Cat.Hom.toNatIso (F.naturality f.op.toLoc)).inv.app M ≫
      ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).hom.app M ≫
        (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.map z ≫
        (Cat.Hom.toNatIso (F.naturality f.op.toLoc)).inv.app N) ≫
      (Cat.Hom.toNatIso (F.naturality f.op.toLoc)).hom.app N = _
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have : Pseudofunctor.StrongTrans.IsLocallyFaithful F Scheme.fppfTopology := by
    refine ⟨fun {U M N} y y' hy => ?_⟩
    obtain ⟨R, hR, h⟩ := hcoverX U M
    refine ⟨R, hR, fun W f hf => ?_⟩
    obtain ⟨s, ⟨α⟩⟩ := h f hf
    refine hfaith W _ _ s α _ _ ?_
    have h1 := (Cat.Hom.toNatIso (F.naturality f.op.toLoc)).hom.naturality y
    have h2 := (Cat.Hom.toNatIso (F.naturality f.op.toLoc)).hom.naturality y'
    apply (cancel_mono ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).hom.app N)).mp
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun m => (Cat.Hom.toNatIso (F.naturality f.op.toLoc)).hom.app M ≫
      (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.map m) hy
  have : Pseudofunctor.StrongTrans.IsLocallyEssSurj F Scheme.fppfTopology := by
    refine ⟨fun {U} y => ?_⟩
    obtain ⟨R, hR, h⟩ := hcover U ((pY.app (.mk (op U))).toFunctor.obj y)
    refine ⟨R, hR, fun W f hf => ?_⟩
    obtain ⟨s, ⟨i⟩⟩ := h f hf
    have := hY (op W)
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} pY A.map (a.vcomp F)
      (schemeStackMap g) cellY
    let Q : Limits.CategoricalPullback (pY.app (.mk (op W))).toFunctor
        (A.map.app (.mk (op W))).toFunctor :=
      ⟨(Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y, ⟨⟨s⟩⟩,
        (Cat.Hom.toNatIso (pY.naturality f.op.toLoc)).app y ≪≫ i⟩
    let w := (L.app (.mk (op W))).toFunctor.objPreimage Q
    exact ⟨(a.app (.mk (op W))).toFunctor.obj w,
      ⟨(Limits.CategoricalPullback.π₁ _ _).mapIso
        ((L.app (.mk (op W))).toFunctor.objObjPreimageIso Q)⟩⟩
  have := X.isStack
  have := Y.isStack
  have hfib : ∀ U : Scheme.{u}, (F.app (.mk (op U))).toFunctor.FullyFaithful := by
    intro U
    have hF : (F.app (.mk (op U))).toFunctor.Full ∧ (F.app (.mk (op U))).toFunctor.Faithful := by
      let I := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
      have : ∀ b, (I.app b).toFunctor.Full := fun b => by
        change (Functor.id _).Full
        infer_instance
      have : ∀ b, (I.app b).toFunctor.Faithful := fun b => by
        change (Functor.id _).Faithful
        infer_instance
      constructor
      · refine ⟨fun {M N} z => ?_⟩
        let w := Pseudofunctor.StrongTrans.liftHom F Scheme.fppfTopology I z
        exact ⟨w, (Pseudofunctor.StrongTrans.liftHom_map I Scheme.fppfTopology F w).symm.trans
          (Pseudofunctor.StrongTrans.liftHom_liftHom F Scheme.fppfTopology I z)⟩
      · refine ⟨fun {M N} y y' h => ?_⟩
        have key : ∀ q : M ⟶ N, Pseudofunctor.StrongTrans.liftHom F Scheme.fppfTopology I
            ((F.app (.mk (op U))).toFunctor.map q) = q := fun q =>
          Pseudofunctor.StrongTrans.liftHom_map F Scheme.fppfTopology I q
        rw [← key y, ← key y', h]
    have := hF.1
    have := hF.2
    exact Functor.FullyFaithful.ofFullyFaithful _
  exact fun b => Pseudofunctor.StrongTrans.isEquivalence_of_isLocallyEssSurj
    (J := Scheme.fppfTopology) F hfib b.unop

end HodgeAtoms.Stack
