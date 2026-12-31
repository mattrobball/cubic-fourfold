module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.geometric_fibers
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Monomorphism
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry Stacks.Groupoids
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge
universe u v w

/-- A natural injective family of maps into `E` induces a monomorphism from `F`. -/
theorem mono_of_natural_injective {C : Type v} [Category.{w} C] {F E : C}
    (eta : ∀ W : C, (W ⟶ F) → (W ⟶ E))
    (hnat : ∀ {V W : C} (g : V ⟶ W) (phi : W ⟶ F), g ≫ eta W phi = eta V (g ≫ phi))
    (hinj : ∀ W : C, Function.Injective (eta W)) : Mono (eta F (𝟙 F)) := by
  refine ⟨?_⟩
  intro Z a b hab
  apply hinj Z
  have ha := (hnat a (𝟙 F)).symm
  have hb := (hnat b (𝟙 F)).symm
  simp only [Category.comp_id] at ha hb
  rw [ha, hb]
  exact hab
/-- The appCompIso bridge for a scheme-stack map, at the level of homomorphisms. -/
theorem appCompIso_vcomp_schemeStackMap {S : Scheme.{u}} {G : GroupoidScheme S}
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    {K : Type u} [Field K] (v : Spec (CommRingCat.of K) ⟶ G.objects.left)
    {X Z : Scheme.{u}} (g : Z ⟶ X) (p : X ⟶ Spec (CommRingCat.of K))
    (hobjX : ((schemeStackMap v).app ⟨op X⟩).toFunctor.obj (mapObj p) =
      mapObj (p ≫ v))
    (hobjZ : ((schemeStackMap v).app ⟨op Z⟩).toFunctor.obj (mapObj (g ≫ p)) =
      mapObj (g ≫ (p ≫ v))) :
    appCompIso ((schemeStackMap v).vcomp c) g p ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX))) =
      eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≪≫
        appCompIso c g (p ≫ v) := by
  have h1 : ∀ x, ((((schemeStackMap v).vcomp c).naturality g.op.toLoc).hom.toNatTrans).app x =
      (c.app (.mk (op Z))).toFunctor.map
        ((((schemeStackMap v).naturality g.op.toLoc).hom.toNatTrans).app x) ≫
      (c.naturality g.op.toLoc).hom.toNatTrans.app
        (((schemeStackMap v).app (.mk (op X))).toFunctor.obj x) := by
    intro x
    simp [Pseudofunctor.StrongTrans.vcomp]
    change 𝟙 _ ≫ (c.app (.mk (op Z))).toFunctor.map
        ((((schemeStackMap v).naturality g.op.toLoc).hom.toNatTrans).app x) ≫
      (c.naturality g.op.toLoc).hom.toNatTrans.app
        (((schemeStackMap v).app (.mk (op X))).toFunctor.obj x) ≫ 𝟙 _ = _
    rw [Category.id_comp]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have hαeq : ((schemeStackMap v).app ⟨op Z⟩).toFunctor.obj
        (((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (mapObj p)) =
      ((schemeStack G.objects.left).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        (((schemeStackMap v).app ⟨op X⟩).toFunctor.obj (mapObj p)) := by
    rw [schemeStack_map_toLoc_mapObj, hobjX, schemeStack_map_toLoc_mapObj]
    change ((schemeStackMap v).app ⟨op Z⟩).toFunctor.obj (mapObj (g ≫ p)) =
      mapObj (g ≫ (p ≫ v))
    rw [hobjZ]
  have hαnat : ((schemeStackMap v).naturality g.op.toLoc).hom.toNatTrans.app (mapObj p) =
      eqToHom hαeq := rfl
  have hnat := (c.naturality g.op.toLoc).hom.toNatTrans.naturality (eqToHom hobjX)
  have hψ : (Q.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (eqToHom (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)) =
      (c.app ⟨op X⟩ ≫ Q.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (eqToHom hobjX) := by
    simp [Functor.map_comp, eqToHom_map]
  have hφ : ((schemeStack G.objects.left).toSchPseudofunctor.map g.op.toLoc ≫
        c.app ⟨op Z⟩).toFunctor.map (eqToHom hobjX) =
      eqToHom (congrArg (((schemeStack G.objects.left).toSchPseudofunctor.map g.op.toLoc ≫
        c.app ⟨op Z⟩).toFunctor.obj) hobjX) :=
    eqToHom_map _ hobjX
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, appCompIso_hom, eqToIso]
  rw [h1, hαnat]
  simp only [eqToHom_map] at ⊢
  change (eqToHom (congrArg (c.app ⟨op Z⟩).toFunctor.obj
        (congrArg ((schemeStackMap v).app ⟨op Z⟩).toFunctor.obj
          (schemeStack_map_toLoc_mapObj g.op p))).symm ≫
      eqToHom (congrArg (c.app ⟨op Z⟩).toFunctor.obj hαeq) ≫
      (c.naturality g.op.toLoc).hom.toNatTrans.app
        (((schemeStackMap v).app ⟨op X⟩).toFunctor.obj (mapObj p))) ≫
      (Q.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (eqToHom (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)) =
    eqToHom (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≫
      eqToHom (congrArg (c.app ⟨op Z⟩).toFunctor.obj
        (schemeStack_map_toLoc_mapObj g.op (p ≫ v))).symm ≫
      (c.naturality g.op.toLoc).hom.toNatTrans.app (mapObj (p ≫ v))
  rw [Category.assoc, Category.assoc, hψ, ← hnat]
  simp only [← Functor.map_comp, hφ, eqToHom_trans_assoc]
/-- Restricting an isomorphism along a scheme map commutes with applying `c` on points
over a scheme stack. -/
theorem transpIso_vcomp_schemeStackMap {S : Scheme.{u}} {G : GroupoidScheme S}
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    {K : Type u} [Field K] (v : Spec (CommRingCat.of K) ⟶ G.objects.left)
    {X Z : Scheme.{u}} (g : Z ⟶ X) (p : X ⟶ Spec (CommRingCat.of K))
    (hobjX : ((schemeStackMap v).app ⟨op X⟩).toFunctor.obj (mapObj p) =
      mapObj (p ≫ v))
    (hobjZ : ((schemeStackMap v).app ⟨op Z⟩).toFunctor.obj (mapObj (g ≫ p)) =
      mapObj (g ≫ (p ≫ v)))
    (e : (c.app ⟨op X⟩).toFunctor.obj (mapObj (p ≫ v)) ≅
      (c.app ⟨op X⟩).toFunctor.obj (mapObj (p ≫ v))) :
    transpIso (α := (schemeStackMap v).vcomp c) (β := (schemeStackMap v).vcomp c) g
        (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX) ≪≫ e ≪≫
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)).symm) =
      eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≪≫
        transpIso (α := c) (β := c) (p := p ≫ v) (q := p ≫ v) g e ≪≫
        (eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ)).symm := by
  have happgp := appCompIso_vcomp_schemeStackMap c v g p hobjX hobjZ
  have hsymm : (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
        (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)).symm) ≪≫
      (appCompIso ((schemeStackMap v).vcomp c) g p).symm =
      (appCompIso c g (p ≫ v)).symm ≪≫
        (eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ)).symm := by
    have hh2 := congrArg Iso.inv happgp
    simp only [Iso.trans_inv, Functor.mapIso_inv, eqToIso] at hh2
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, eqToIso]
    exact hh2
  have stepA : appCompIso ((schemeStackMap v).vcomp c) g p ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX) ≪≫ e ≪≫
            (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)).symm)) ≪≫
        (appCompIso ((schemeStackMap v).vcomp c) g p).symm =
      appCompIso ((schemeStackMap v).vcomp c) g p ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX))) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso e) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)).symm) ≪≫
        (appCompIso ((schemeStackMap v).vcomp c) g p).symm := by
    exact Eq.trans (congrArg (fun i : _ ≅ _ => appCompIso ((schemeStackMap v).vcomp c) g p ≪≫ i ≪≫
        (appCompIso ((schemeStackMap v).vcomp c) g p).symm)
      (Eq.trans (Functor.mapIso_trans _ _ _)
        (congrArg (fun i : _ ≅ _ => (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX))) ≪≫ i)
          (Functor.mapIso_trans _ _ _))))
      (Eq.trans (congrArg (fun i : _ ≅ _ => appCompIso ((schemeStackMap v).vcomp c) g p ≪≫ i)
        (Iso.trans_assoc _ _ _))
        (congrArg (fun i : _ ≅ _ => appCompIso ((schemeStackMap v).vcomp c) g p ≪≫
          (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
            (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX))) ≪≫ i)
          (Iso.trans_assoc _ _ _)))
  have stepB : appCompIso ((schemeStackMap v).vcomp c) g p ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX))) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso e) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)).symm) ≪≫
        (appCompIso ((schemeStackMap v).vcomp c) g p).symm =
      ((eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≪≫
          appCompIso c g (p ≫ v)) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso e) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)).symm) ≪≫
        (appCompIso ((schemeStackMap v).vcomp c) g p).symm) :=
    Eq.trans (Iso.trans_assoc _ _ _).symm (congrArg (· ≪≫ _) happgp)
  have stepC : ((eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≪≫
          appCompIso c g (p ≫ v)) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso e) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso
          (eqToIso (congrArg (c.app ⟨op X⟩).toFunctor.obj hobjX)).symm) ≪≫
        (appCompIso ((schemeStackMap v).vcomp c) g p).symm) =
      eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≪≫
        appCompIso c g (p ≫ v) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso e) ≪≫
        (appCompIso c g (p ≫ v)).symm ≪≫
        (eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ)).symm :=
    Eq.trans (Iso.trans_assoc _ _ _)
      (congrArg (fun i => eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≪≫
        appCompIso c g (p ≫ v) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso e) ≪≫ i) hsymm)
  have stepD : eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ) ≪≫
        appCompIso c g (p ≫ v) ≪≫
        (((Q.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso e) ≪≫
        (appCompIso c g (p ≫ v)).symm ≪≫
        (eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ)).symm =
      (eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ)) ≪≫
        transpIso (α := c) (β := c) (p := p ≫ v) (q := p ≫ v) g e ≪≫
        (eqToIso (congrArg (c.app ⟨op Z⟩).toFunctor.obj hobjZ)).symm := by
    simp only [transpIso_eq]
    rw [Iso.trans_assoc, Iso.trans_assoc] <;> rfl
  exact Eq.trans (transpIso_eq g _) (Eq.trans stepA (Eq.trans stepB (Eq.trans stepC stepD)))


/-- The transported automorphism family is injective. -/
theorem alphaOf_injective {S : Scheme.{u}} {G : GroupoidScheme S}
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    {K : Type u} [Field K] (v : Spec (CommRingCat.of K) ⟶ G.objects.left)
    (ψOf : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      Over.mk (W.hom ≫ v) ⟶ stabilizer G)
    (hψleft : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (ψOf φ).left = φ.left ≫ pullback.fst (stabilizer G).hom v)
    (arrowOf : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)), W.left ⟶ G.arrows.left)
    (harrow : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      arrowOf φ = (stabilizerArrowHom G (ψOf φ)).left)
    (r : ∀ {W : Scheme.{u}} {x y : W ⟶ G.objects.left},
      ((c.app ⟨op W⟩).toFunctor.obj (mapObj x) ≅
        (c.app ⟨op W⟩).toFunctor.obj (mapObj y)) → (W ⟶ G.arrows.left))
    (eOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)) ≅
        (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)))
    (heOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)), r (eOf W φ) = arrowOf φ)
    (hC : ∀ (W : Over (Spec (CommRingCat.of K))),
      (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) = (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)))
    (αOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅ (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))
    (hαOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      αOf W φ = eqToIso (hC W) ≪≫ eOf W φ ≪≫ (eqToIso (hC W)).symm) :
    ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ1 φ2 : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      αOf W φ1 = αOf W φ2 → φ1 = φ2 := by
  intro W φ1 φ2 hα
  have he : eOf W φ1 = eOf W φ2 := by
    have hh := congrArg (fun i => (eqToIso (hC W)).symm ≪≫ i ≪≫ eqToIso (hC W)) hα
    rw [hαOf W φ1, hαOf W φ2] at hh
    simpa using hh
  have harr : arrowOf φ1 = arrowOf φ2 :=
    ((heOf W φ1).symm.trans ((congrArg r he).trans (heOf W φ2)))
  have harr2 : (stabilizerArrowHom G (ψOf φ1)).left =
      (stabilizerArrowHom G (ψOf φ2)).left := by
    rw [← harrow φ1, ← harrow φ2]; exact harr
  have hψ : ψOf φ1 = ψOf φ2 :=
    stabilizerArrowHom_injective G (Over.OverMorphism.ext harr2)
  have hfst : φ1.left ≫ pullback.fst (stabilizer G).hom v =
      φ2.left ≫ pullback.fst (stabilizer G).hom v := by
    have hh := congrArg Over.Hom.left hψ
    rwa [hψleft, hψleft] at hh
  have φ1w : φ1.left ≫ pullback.snd (stabilizer G).hom v = W.hom := φ1.w
  have φ2w : φ2.left ≫ pullback.snd (stabilizer G).hom v = W.hom := φ2.w
  exact Over.OverMorphism.ext (pullback.hom_ext hfst (φ1w.trans φ2w.symm))

/-- The transported automorphism family is natural for restriction along scheme maps. -/
theorem alphaOf_natural {S : Scheme.{u}} {G : GroupoidScheme S}
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    {K : Type u} [Field K] (v : Spec (CommRingCat.of K) ⟶ G.objects.left)
    (hobj : ∀ (W : Over (Spec (CommRingCat.of K))),
      ((schemeStackMap v).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) =
        mapObj (W.hom ≫ v))
    (r : ∀ {W : Scheme.{u}} {x y : W ⟶ G.objects.left},
      ((c.app ⟨op W⟩).toFunctor.obj (mapObj x) ≅
        (c.app ⟨op W⟩).toFunctor.obj (mapObj y)) → (W ⟶ G.arrows.left))
    (hrinj : ∀ {W : Scheme.{u}} {x y : W ⟶ G.objects.left},
      Function.Injective (r (x := x) (y := y)))
    (hrnat : ∀ {W W' : Scheme.{u}} (f : W' ⟶ W) {x y : W ⟶ G.objects.left}
      (e : (c.app ⟨op W⟩).toFunctor.obj (mapObj x) ≅
        (c.app ⟨op W⟩).toFunctor.obj (mapObj y)),
      f ≫ r e = r (transpIso (α := c) (β := c) f e))
    (eOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)) ≅
        (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)))
    (arrowOf : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)), W.left ⟶ G.arrows.left)
    (heOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)), r (eOf W φ) = arrowOf φ)
    (hC : ∀ (W : Over (Spec (CommRingCat.of K))),
      (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) = (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)))
    (hCeq : ∀ (W : Over (Spec (CommRingCat.of K))),
      hC W = congrArg (c.app ⟨op W.left⟩).toFunctor.obj (hobj W))
    (αOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅ (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))
    (hαOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      αOf W φ = eqToIso (hC W) ≪≫ eOf W φ ≪≫ (eqToIso (hC W)).symm)
    (arrowNat : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)) {Zval : Scheme.{u}}
      (g : Zval ⟶ W.left),
      arrowOf ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ) = g ≫ arrowOf φ) :
    ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)) {Zval : Scheme.{u}}
      (g : Zval ⟶ W.left),
      αOf (Over.mk (g ≫ W.hom)) ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ) =
        transpIso (α := (schemeStackMap v).vcomp c) (β := (schemeStackMap v).vcomp c) g
          (αOf W φ) := by
  intro W φ Zval g
  have e1 : eOf (Over.mk (g ≫ W.hom))
        ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ) =
      transpIso (α := c) (β := c) (p := W.hom ≫ v) (q := W.hom ≫ v) g (eOf W φ) := by
    apply hrinj
    exact ((heOf _ _).trans (arrowNat φ g)).trans
      ((congrArg (g ≫ ·) (heOf W φ).symm).trans (hrnat g (eOf W φ)))
  calc αOf (Over.mk (g ≫ W.hom)) ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ)
      = eqToIso (hC (Over.mk (g ≫ W.hom))) ≪≫
          eOf (Over.mk (g ≫ W.hom)) ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ) ≪≫
          (eqToIso (hC (Over.mk (g ≫ W.hom)))).symm := hαOf _ _
    _ = eqToIso (hC (Over.mk (g ≫ W.hom))) ≪≫
          transpIso (α := c) (β := c) (p := W.hom ≫ v) (q := W.hom ≫ v) g (eOf W φ) ≪≫
          (eqToIso (hC (Over.mk (g ≫ W.hom)))).symm :=
        congrArg (fun i => eqToIso (hC (Over.mk (g ≫ W.hom))) ≪≫ i ≪≫
          (eqToIso (hC (Over.mk (g ≫ W.hom)))).symm) e1
    _ = transpIso (α := (schemeStackMap v).vcomp c) (β := (schemeStackMap v).vcomp c) g
          (αOf W φ) :=
        (transpIso_vcomp_schemeStackMap c v g W.hom (hobj (Over.mk W.hom))
            (hobj (Over.mk (g ≫ W.hom))) (eOf W φ)).symm.trans
          (congrArg (transpIso (α := (schemeStackMap v).vcomp c)
            (β := (schemeStackMap v).vcomp c) (p := W.hom) (q := W.hom) g) (hαOf W φ).symm)

/-- Naturality of the composed family into the finite scheme. -/
theorem eta_natural {S : Scheme.{u}} {G : GroupoidScheme S}
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    {K : Type u} [Field K] (v : Spec (CommRingCat.of K) ⟶ G.objects.left)
    {E : Over (Spec (CommRingCat.of K))}
    (β : ∀ W : Over (Spec (CommRingCat.of K)),
      ((((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅
        (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) → (W ⟶ E))
    (hβnat : ∀ (W : Over (Spec (CommRingCat.of K))) {V : Scheme.{u}} (g : V ⟶ W.left)
      (i : (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅
        (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)),
      (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
        β (Over.mk (g ≫ W.hom))
          (transpIso (α := (schemeStackMap v).vcomp c) (β := (schemeStackMap v).vcomp c)
            (p := W.hom) (q := W.hom) g i))
    (αOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅ (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))
    (αnat : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)) {Zval : Scheme.{u}}
      (g : Zval ⟶ W.left),
      αOf (Over.mk (g ≫ W.hom)) ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ) =
        transpIso (α := (schemeStackMap v).vcomp c) (β := (schemeStackMap v).vcomp c) g
          (αOf W φ)) :
    ∀ {V W : Over (Spec (CommRingCat.of K))} (g : V ⟶ W)
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      g ≫ β W (αOf W φ) = β V (αOf V (g ≫ φ)) := by
  intro V W g φ
  have key : ∀ {Vl : Scheme.{u}} (Vh : Vl ⟶ Spec (CommRingCat.of K)) (l : Vl ⟶ W.left)
      (hl : l ≫ W.hom = Vh),
      (Over.homMk l hl : Over.mk Vh ⟶ W) ≫ β W (αOf W φ) =
        β (Over.mk Vh) (αOf (Over.mk Vh) ((Over.homMk l hl : Over.mk Vh ⟶ W) ≫ φ)) := by
    intro Vl Vh l hl
    subst hl
    exact (hβnat W l (αOf W φ)).trans (congrArg (β (Over.mk (l ≫ W.hom))) (αnat φ l).symm)
  exact key V.hom g.left (Over.w g)

/-- One geometric fiber of the stabilizer is locally quasi-finite under the finite
family hypothesis at that point. -/
theorem locallyQuasiFinite_pullback_snd_of_finite_families {S : Scheme.{u}} (G : GroupoidScheme S)
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    (sq : IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left) c c)
    [LocallyOfFiniteType (stabilizer G).hom] [QuasiCompact (stabilizer G).hom]
    {K : Type u} [Field K] [IsAlgClosed K] (v : Spec (CommRingCat.of K) ⟶ G.objects.left)
    {E : Over (Spec (CommRingCat.of K))} [IsFinite E.hom]
    (β : ∀ W : Over (Spec (CommRingCat.of K)),
      ((((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅
        (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) → (W ⟶ E))
    (hβinj : ∀ W : Over (Spec (CommRingCat.of K)), Function.Injective (β W))
    (hβnat : ∀ (W : Over (Spec (CommRingCat.of K))) {V : Scheme.{u}} (g : V ⟶ W.left)
      (i : (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅
        (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)),
      (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
        β (Over.mk (g ≫ W.hom))
          (transpIso (α := (schemeStackMap v).vcomp c) (β := (schemeStackMap v).vcomp c)
            (p := W.hom) (q := W.hom) g i)) :
    LocallyQuasiFinite (pullback.snd (stabilizer G).hom v) := by
  obtain ⟨r, -, hrinj, hrsurj, hrnat⟩ :=
    exists_arrow_parametrization G.source.left G.target.left c sq
  have hpt : ∀ {T : Scheme.{u}} {d : Scheme.{u}ᵒᵖ} (w : d.unop ⟶ T),
      schemePt w = mapObj w := by
    intro T d w
    rw [schemePt_eq_mk, mapObj_eq]
  have hobj : ∀ (W : Over (Spec (CommRingCat.of K))),
      ((schemeStackMap v).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) =
        mapObj (W.hom ≫ v) := by
    intro W
    have hh := schemeStackMap_obj_schemePt v (op W.left) W.hom
    rw [hpt, hpt] at hh
    exact hh
  let hC : ∀ (W : Over (Spec (CommRingCat.of K))),
      (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) =
        (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)) :=
    fun W => congrArg (c.app ⟨op W.left⟩).toFunctor.obj (hobj W)
  let ψOf : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      Over.mk (W.hom ≫ v) ⟶ stabilizer G :=
    fun {W} φ => Over.homMk (φ.left ≫ pullback.fst (stabilizer G).hom v) (by
      have φw : φ.left ≫ pullback.snd (stabilizer G).hom v = W.hom := φ.w
      rw [Category.assoc, pullback.condition, ← Category.assoc, φw]
      rfl)
  let arrowOf : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)), W.left ⟶ G.arrows.left :=
    fun {W} φ => (stabilizerArrowHom G (ψOf φ)).left
  have arrowOf_source : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      arrowOf φ ≫ G.source.left = W.hom ≫ v := by
    intro W φ
    have hh := congrArg Over.Hom.left (stabilizerArrowHom_source G (ψOf φ))
    show (stabilizerArrowHom G (ψOf φ)).left ≫ G.source.left = W.hom ≫ v
    simpa using hh
  have arrowOf_target : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      arrowOf φ ≫ G.target.left = W.hom ≫ v := by
    intro W φ
    have hh := congrArg Over.Hom.left (stabilizerArrowHom_target G (ψOf φ))
    show (stabilizerArrowHom G (ψOf φ)).left ≫ G.target.left = W.hom ≫ v
    simpa using hh
  have hex : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      ∃ e : (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)) ≅
          (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)),
        r e = arrowOf φ :=
    fun W φ => hrsurj (arrowOf φ) (arrowOf_source φ) (arrowOf_target φ)
  let eOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)) ≅
        (c.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ v)) :=
    fun W φ => Classical.choose (hex W φ)
  have heOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)), r (eOf W φ) = arrowOf φ :=
    fun W φ => Classical.choose_spec (hex W φ)
  let αOf : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) ≅
        (((schemeStackMap v).vcomp c).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) :=
    fun W φ => eqToIso (hC W) ≪≫ eOf W φ ≪≫ (eqToIso (hC W)).symm
  have arrowNat : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)) {Zval : Scheme.{u}}
      (g : Zval ⟶ W.left),
      arrowOf ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ) = g ≫ arrowOf φ := by
    intro W φ Zval g
    show ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ).left ≫
        pullback.fst (stabilizer G).hom v ≫ stabilizerArrow G =
      g ≫ ((φ.left ≫ pullback.fst (stabilizer G).hom v) ≫ stabilizerArrow G)
    simp only [Over.comp_left, Category.assoc]
    rw [show (Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W).left = g from rfl]
  have αinj : ∀ (W : Over (Spec (CommRingCat.of K)))
      (φ1 φ2 : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      αOf W φ1 = αOf W φ2 → φ1 = φ2 :=
    alphaOf_injective c v ψOf (fun φ => rfl) arrowOf (fun φ => rfl) r eOf heOf hC αOf
      (fun W φ => rfl)
  have αnat : ∀ {W : Over (Spec (CommRingCat.of K))}
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)) {Zval : Scheme.{u}}
      (g : Zval ⟶ W.left),
      αOf (Over.mk (g ≫ W.hom)) ((Over.homMk g (by rfl) : Over.mk (g ≫ W.hom) ⟶ W) ≫ φ) =
        transpIso (α := (schemeStackMap v).vcomp c) (β := (schemeStackMap v).vcomp c) g
          (αOf W φ) :=
    alphaOf_natural c v hobj r @hrinj hrnat eOf arrowOf heOf hC (fun W => rfl) αOf
      (fun W φ => rfl) arrowNat
  have ηnat : ∀ {V W : Over (Spec (CommRingCat.of K))} (g : V ⟶ W)
      (φ : W ⟶ Over.mk (pullback.snd (stabilizer G).hom v)),
      g ≫ β W (αOf W φ) = β V (αOf V (g ≫ φ)) :=
    eta_natural c v β hβnat αOf αnat
  have ηinj : ∀ (W : Over (Spec (CommRingCat.of K))),
      Function.Injective (fun φ => β W (αOf W φ)) := by
    intro W φ1 φ2 hh
    exact αinj W φ1 φ2 (hβinj W hh)
  haveI hmono : Mono (β (Over.mk (pullback.snd (stabilizer G).hom v))
      (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
        (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))) :=
    mono_of_natural_injective _ ηnat ηinj
  haveI hmonoL : Mono (β (Over.mk (pullback.snd (stabilizer G).hom v))
      (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
        (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).left :=
    inferInstance
  have hLOFTcomp : LocallyOfFiniteType ((β (Over.mk (pullback.snd (stabilizer G).hom v))
      (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
        (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).left ≫ E.hom) := by
    have h1 : LocallyOfFiniteType (pullback.snd (stabilizer G).hom v) := inferInstance
    have h2 : (β (Over.mk (pullback.snd (stabilizer G).hom v))
        (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
          (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).left ≫ E.hom =
        pullback.snd (stabilizer G).hom v :=
      (β (Over.mk (pullback.snd (stabilizer G).hom v))
        (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
          (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).w
    exact h2.symm ▸ h1
  haveI := hLOFTcomp
  have hLOFT : LocallyOfFiniteType (β (Over.mk (pullback.snd (stabilizer G).hom v))
      (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
        (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).left :=
    locallyOfFiniteType_of_comp _ E.hom
  haveI := hLOFT
  have hmLQF : LocallyQuasiFinite (β (Over.mk (pullback.snd (stabilizer G).hom v))
      (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
        (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).left :=
    (isSeparated_and_locallyQuasiFinite_of_mono _).2
  have hfin_eq : pullback.snd (stabilizer G).hom v =
      (β (Over.mk (pullback.snd (stabilizer G).hom v))
        (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
          (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).left ≫ E.hom :=
    (β (Over.mk (pullback.snd (stabilizer G).hom v))
      (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
        (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).w.symm
  exact hfin_eq.symm ▸ inferInstanceAs (LocallyQuasiFinite
    ((β (Over.mk (pullback.snd (stabilizer G).hom v))
      (αOf (Over.mk (pullback.snd (stabilizer G).hom v))
        (𝟙 (Over.mk (pullback.snd (stabilizer G).hom v))))).left ≫ E.hom))

/-- A groupoid presenting a chart of a stack has locally quasi-finite stabilizer if the
automorphisms of every geometric point of the chart are points of a finite scheme. -/
theorem locallyQuasiFinite_stabilizer_of_finite_families {S : Scheme.{u}} (G : GroupoidScheme S)
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack G.objects.left) Q)
    (sq : IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left) c c)
    [LocallyOfFiniteType (stabilizer G).hom] [QuasiCompact (stabilizer G).hom]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (v : Spec (CommRingCat.of K) ⟶ G.objects.left),
      let cv := (schemeStackMap v).vcomp c
      let C := fun W : Over (Spec (CommRingCat.of K)) =>
        (cv.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
      ∃ (E : Over (Spec (CommRingCat.of K))) (_ : IsFinite E.hom)
        (β : ∀ W : Over (Spec (CommRingCat.of K)), (C W ≅ C W) → (W ⟶ E)),
        (∀ W, Function.Injective (β W)) ∧
        ∀ (W : Over (Spec (CommRingCat.of K))) {V : Scheme.{u}} (g : V ⟶ W.left) (i : C W ≅ C W),
          (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
            β (Over.mk (g ≫ W.hom)) (transpIso (α := cv) (β := cv) (p := W.hom) (q := W.hom) g i)) :
    LocallyQuasiFinite (stabilizer G).hom := by
  apply locallyQuasiFinite_of_geometric_fibers (stabilizer G).hom
  intro K _ _ v
  obtain ⟨E, hEfin, β, hβinj, hβnat⟩ := h K v
  haveI := hEfin
  exact locallyQuasiFinite_pullback_snd_of_finite_families G c sq v β hβinj hβnat

end HodgeAtoms.Stack






