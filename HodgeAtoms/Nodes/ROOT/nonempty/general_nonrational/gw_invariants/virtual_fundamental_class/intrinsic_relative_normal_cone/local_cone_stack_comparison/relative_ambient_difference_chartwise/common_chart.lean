module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_comp_iso_of_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chartwise.common_chart.composite_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chartwise.common_chart.eq_to_hom_cancel

/-! # A common flat chart of two charts of a map to a stack -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- The scheme-stack map induced by a scheme morphism sends the point of a scheme map to its
composite with that morphism. -/
private theorem schemeStackMapAppObjMk {S S' : Scheme.{0}} (φ : S ⟶ S')
    {b : Scheme.{0}ᵒᵖ} (ψ : b.unop ⟶ S) :
    ((schemeStackMap φ).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ψ)) =
      ULift.up (Discrete.mk (ψ ≫ φ)) := by
  have h := schemeStackMap_app_obj_point (φ := φ) (b := b) (ψ := ψ)
  dsimp only [Pseudofunctor.ofPresheaf.objEquiv] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The point of the representing space given by the value of a map into the 2-fibre product at
the identity restricts to the values of that map. -/
theorem SpaceRep.objOf_map_pointOf_app_iso
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T K L : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    (x : (schemeStack K).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)) (w : L ⟶ K) :
    Nonempty (R.objOf (b := op L) (R.space.map w.op (R.pointOf (b := op K)
        ((x.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 K)))))) ≅
      (x.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk w))) := by
  obtain ⟨e⟩ := R.objOf_pointOf_iso (b := op K)
    ((x.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 K))))
  let z := R.pointOf (b := op K) ((x.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 K))))
  have n1 : R.objOf (b := op L) (R.space.map w.op z) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w.op).obj (R.objOf (b := op K) z) :=
    (R.naturality w.op).app (ULift.up (Discrete.mk z))
  have n2 := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w.op).mapIso e
  have n3 := (Cat.Hom.toNatIso (x.naturality w.op.toLoc)).app (ULift.up (Discrete.mk (𝟙 K)))
  have hw : ((schemeStack K).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 K))) = ULift.up (Discrete.mk w) := by
    apply ULift.ext
    apply Discrete.ext
    exact Category.comp_id w
  exact ⟨n1 ≪≫ n2 ≪≫ n3.symm ≪≫ eqToIso (congrArg (x.app ⟨op L⟩).toFunctor.obj hw)⟩

/-- A morphism in a fibre of a scheme stack identifies the two scheme maps. -/
private theorem schemeStack_as_eq {T : Scheme.{0}} {b : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {x y : (SS T).obj b} (u : x ⟶ y) : x.down.as = y.down.as :=
  Discrete.eq_of_hom (X := x.down) (Y := y.down) u

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Two charts of a flat map over two smooth charts of the base admit, around a test scheme
with two lifts that agree on a closed part, a common chart flat over both, together with the
two lifts to it. -/
theorem exists_flat_common_chart
    {S : StackInGroupoids.{0}} {P Va Vb Qa Qb Y Z : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor)
    (va : SS Va ⟶ S.toSchPseudofunctor) (vb : SS Vb ⟶ S.toSchPseudofunctor)
    (hva : IsRepresentableWith (HoldsViaSome @Smooth) va)
    (ra : Qa ⟶ P) (sa : Qa ⟶ Va)
    (comma : (show SS Qa ⟶ SS P from schemeStackMap ra) ≫ p ≅
      (show SS Qa ⟶ SS Va from schemeStackMap sa) ≫ va)
    (rb : Qb ⟶ P) (sb : Qb ⟶ Vb)
    (commb : (show SS Qb ⟶ SS P from schemeStackMap rb) ≫ p ≅
      (show SS Qb ⟶ SS Vb from schemeStackMap sb) ≫ vb)
    [Flat ra] [Flat rb]
    (f₀a f₁a : Y ⟶ Qa) (f₀b f₁b : Y ⟶ Qb) (kaY : Y ⟶ Va) (kbY : Y ⟶ Vb)
    (hsa₀ : f₀a ≫ sa = kaY) (hsa₁ : f₁a ≫ sa = kaY)
    (hsb₀ : f₀b ≫ sb = kbY) (hsb₁ : f₁b ≫ sb = kbY)
    (hr₀ : f₀a ≫ ra = f₀b ≫ rb) (hr₁ : f₁a ≫ ra = f₁b ≫ rb)
    (γY : (show SS Y ⟶ SS Va from schemeStackMap kaY) ≫ va ≅
      (show SS Y ⟶ SS Vb from schemeStackMap kbY) ≫ vb)
    (h₀ : ∀ (b : Scheme.{0}) (t : b ⟶ Y),
      ∃ (e₁ : (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ra).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₀a)))) =
          (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap rb).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₀b)))))
        (e₂ : (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sa).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₀a)))) =
          (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap kaY).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))))
        (e₃ : (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap kbY).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) =
          (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sb).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₀b))))),
        eqToHom e₁ ≫ (commb.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ f₀b))) =
          (comma.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ f₀a))) ≫
            eqToHom e₂ ≫ (γY.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk t)) ≫
            eqToHom e₃)
    (h₁ : ∀ (b : Scheme.{0}) (t : b ⟶ Y),
      ∃ (e₁ : (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ra).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₁a)))) =
          (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap rb).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₁b)))))
        (e₂ : (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sa).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₁a)))) =
          (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap kaY).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))))
        (e₃ : (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap kbY).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk t))) =
          (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sb).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ f₁b))))),
        eqToHom e₁ ≫ (commb.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ f₁b))) =
          (comma.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ f₁a))) ≫
            eqToHom e₂ ≫ (γY.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk t)) ≫
            eqToHom e₃)
    {Z : Scheme.{0}} (j : Z ⟶ Y) (hja : j ≫ f₀a = j ≫ f₁a) (hjb : j ≫ f₀b = j ≫ f₁b) (z : Z) :
    ∃ (Vc Qc D : Scheme.{0}) (_ : IsAffine Vc) (_ : IsAffine Qc) (_ : IsAffine D)
      (sc : Qc ⟶ Vc) (φa : Qc ⟶ Qa) (φb : Qc ⟶ Qb) (_ : Flat φa) (_ : Flat φb)
      (ka : Vc ⟶ Va) (kb : Vc ⟶ Vb)
      (_ : φa ≫ sa = sc ≫ ka) (_ : φb ≫ sb = sc ≫ kb) (_ : φa ≫ ra = φb ≫ rb)
      (γ : (show SS Vc ⟶ SS Va from schemeStackMap ka) ≫ va ≅
        (show SS Vc ⟶ SS Vb from schemeStackMap kb) ≫ vb)
      (_ : ∀ (b : Scheme.{0}) (t : b ⟶ Qc),
        ∃ (e₁ : (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ra).app ⟨op b⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t ≫ φa)))) =
            (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap rb).app ⟨op b⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t ≫ φb)))))
          (e₂ : (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sa).app ⟨op b⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t ≫ φa)))) =
            (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ka).app ⟨op b⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t ≫ sc)))))
          (e₃ : (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap kb).app ⟨op b⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t ≫ sc)))) =
            (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sb).app ⟨op b⟩).toFunctor.obj
              (ULift.up (Discrete.mk (t ≫ φb))))),
          eqToHom e₁ ≫ (commb.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ φb))) =
            (comma.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ φa))) ≫
              eqToHom e₂ ≫
              (γ.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ sc))) ≫
              eqToHom e₃)
      (d : D ⟶ Y) (_ : Etale d) (g₀ g₁ : D ⟶ Qc),
      g₀ ≫ φa = d ≫ f₀a ∧ g₀ ≫ φb = d ≫ f₀b ∧ g₁ ≫ φa = d ≫ f₁a ∧ g₁ ≫ φb = d ≫ f₁b ∧
      g₀ ≫ sc = g₁ ≫ sc ∧
      (∀ (T : Scheme.{0}) (t : T ⟶ D) (h : T ⟶ Z), t ≫ d = h ≫ j → t ≫ g₀ = t ≫ g₁) ∧
      j z ∈ Set.range ⇑d := by
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff va).mp hva).2.2 Vb vb
  obtain ⟨U, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let pr1 : pullback ra rb ⟶ Qa := pullback.fst ra rb
  let pr2 : pullback ra rb ⟶ Qb := pullback.snd ra rb
  have hpr : pr1 ≫ ra = pr2 ≫ rb := pullback.condition
  have hssm : ∀ {S S' : Scheme.{0}} (φ : S ⟶ S') {b : Scheme.{0}ᵒᵖ} (ψ : b.unop ⟶ S),
      ((schemeStackMap φ).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ψ)) =
        ULift.up (Discrete.mk (ψ ≫ φ)) := by
    intro S S' φ b ψ
    have h := schemeStackMap_app_obj_point (φ := φ) (b := b) (ψ := ψ)
    dsimp only [Pseudofunctor.ofPresheaf.objEquiv] at h
    exact h
  let γab : (show SS (pullback ra rb) ⟶ SS Va from schemeStackMap (pr1 ≫ sa)) ≫ va ≅
      (show SS (pullback ra rb) ⟶ SS Vb from schemeStackMap (pr2 ≫ sb)) ≫ vb :=
    compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr
  let xab : (schemeStack (pullback ra rb)).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{1, 0} va vb) :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} va vb (schemeStackMap (pr1 ≫ sa))
      (schemeStackMap (pr2 ≫ sb)) γab
  let m := R.pointOf (b := op (pullback ra rb))
    ((xab.app ⟨op (pullback ra rb)⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 (pullback ra rb)))))
  let mm : yoneda.obj (pullback ra rb) ⟶ R.space := yonedaEquiv.symm m
  let H := ha.relativelyRepresentable
  let q : H.pullback mm ⟶ pullback ra rb := H.snd mm
  let g : H.pullback mm ⟶ U := H.fst' mm
  have hq : Etale q := ha.etale_snd mm
  have hqs : Surjective q := ha.surjective_snd mm
  have hQ : yoneda.map g ≫ a = yoneda.map q ≫ mm := (H.isPullback' mm).w
  have hpt : ∀ (L : Scheme.{0}) (w : L ⟶ H.pullback mm),
      a.app (op L) (w ≫ g) = R.space.map (w ≫ q).op m := by
    intro L w
    exact congrArg (fun e => e.app (op L) w) hQ
  have hobj : ∀ (L : Scheme.{0}) (w : L ⟶ H.pullback mm),
      Nonempty (R.objOf (b := op L) (a.app (op L) (w ≫ g)) ≅
        (xab.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (w ≫ q)))) := by
    intro L w
    rw [hpt L w]
    exact R.objOf_map_pointOf_app_iso xab (w ≫ q)
  let F₀ : Y ⟶ pullback ra rb := pullback.lift f₀a f₀b hr₀
  let F₁ : Y ⟶ pullback ra rb := pullback.lift f₁a f₁b hr₁
  have hxab : Nonempty ((xab.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk F₀)) ≅
      (xab.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk F₁))) := by
    obtain ⟨e₁, e₂, e₃, h₀eq⟩ := h₀ Y (𝟙 Y)
    obtain ⟨e₁', e₂', e₃', h₁eq⟩ := h₁ Y (𝟙 Y)
    have hfst : ((xab.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk F₀))).fst =
        ((xab.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk F₁))).fst := by
      dsimp only [xab]
      rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
        TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
        TauCeti.Stack.twoFiberProduct.liftApp_obj_fst]
      rw [hssm (pr1 ≫ sa) (b := op Y) (ψ := F₀), hssm (pr1 ≫ sa) (b := op Y) (ψ := F₁)]
      have hm : F₀ ≫ (pr1 ≫ sa) = F₁ ≫ (pr1 ≫ sa) := by
        simp only [F₀, F₁, pr1, ← Category.assoc, pullback.lift_fst, hsa₀, hsa₁]
      exact congrArg (fun m => ULift.up (Discrete.mk m)) hm
    have hsnd : ((xab.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk F₀))).snd =
        ((xab.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk F₁))).snd := by
      dsimp only [xab]
      rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
        TauCeti.Stack.twoFiberProduct.liftApp_obj_snd,
        TauCeti.Stack.twoFiberProduct.liftApp_obj_snd]
      rw [hssm (pr2 ≫ sb) (b := op Y) (ψ := F₀), hssm (pr2 ≫ sb) (b := op Y) (ψ := F₁)]
      have hm : F₀ ≫ (pr2 ≫ sb) = F₁ ≫ (pr2 ≫ sb) := by
        simp only [F₀, F₁, pr2, ← Category.assoc, pullback.lift_snd, hsb₀, hsb₁]
      exact congrArg (fun m => ULift.up (Discrete.mk m)) hm
    refine ⟨CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd) ?_⟩
    change (va.app ⟨op Y⟩).toFunctor.map (eqToIso hfst).hom ≫
          (γab.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk F₁)) =
        (γab.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk F₀)) ≫
          (vb.app ⟨op Y⟩).toFunctor.map (eqToIso hsnd).hom
    dsimp only [γab]
    have comma_iso : ∀ (X : (SS Qa).obj ⟨op Y⟩),
        IsIso ((comma.hom.as.app ⟨op Y⟩).toNatTrans.app X) := by
      intro X
      refine ⟨(comma.inv.as.app ⟨op Y⟩).toNatTrans.app X, ?_, ?_⟩
      · have h := congrArg (fun Γ => (Γ.as.app ⟨op Y⟩).toNatTrans.app X)
          comma.hom_inv_id
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app,
          CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at h
        exact h
      · have h := congrArg (fun Γ => (Γ.as.app ⟨op Y⟩).toNatTrans.app X)
          comma.inv_hom_id
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app,
          CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at h
        exact h
    have nat_eqToHom : ∀ {D : Type 1} [Category.{0, 1} D] {E : Type 1} [Category.{0, 1} E]
        {F G : D ⥤ E} (η : F ⟶ G) {X Y' : D} (h : X = Y'),
        η.app X ≫ eqToHom (congrArg G.obj h) =
          eqToHom (congrArg F.obj h) ≫ η.app Y' := by
      intro D _ E _ F G η X Y' h
      have hnat := η.naturality (eqToHom h)
      simpa only [CategoryTheory.eqToHom_map] using hnat.symm
    let Fc := (((show SS Qa ⟶ SS P from schemeStackMap ra) ≫ p).app ⟨op Y⟩).toFunctor
    let Gc := (((show SS Qa ⟶ SS Va from schemeStackMap sa) ≫ va).app ⟨op Y⟩).toFunctor
    let Fb := (((show SS Qb ⟶ SS P from schemeStackMap rb) ≫ p).app ⟨op Y⟩).toFunctor
    let Gb := (((show SS Qb ⟶ SS Vb from schemeStackMap sb) ≫ vb).app ⟨op Y⟩).toFunctor
    obtain ⟨k₁, k₂, k₃, hF₀⟩ :=
      compositeCell_value p va vb ra sa comma rb sb commb pr1 pr2 hpr Y F₀
    obtain ⟨k₁', k₂', k₃', hF₁⟩ :=
      compositeCell_value p va vb ra sa comma rb sb commb pr1 pr2 hpr Y F₁
    have hmap1 : (𝟙 Y ≫ f₀a) = (F₀ ≫ pr1) := by
      simp only [Category.id_comp, F₀, pr1, pullback.lift_fst]
    have hmap2 : (𝟙 Y ≫ f₀b) = (F₀ ≫ pr2) := by
      simp only [Category.id_comp, F₀, pr2, pullback.lift_snd]
    let hz1 := congrArg (fun m => ULift.up (Discrete.mk m)) hmap1
    let hz2 := congrArg (fun m => ULift.up (Discrete.mk m)) hmap2
    have hc0 := nat_eqToHom (η := (comma.hom.as.app ⟨op Y⟩).toNatTrans) hz1
    have hb0 := nat_eqToHom (η := (commb.hom.as.app ⟨op Y⟩).toNatTrans) hz2
    have hc0_move :
        (comma.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (F₀ ≫ pr1))) =
          eqToHom (congrArg Fc.obj hz1).symm ≫
            (comma.hom.as.app ⟨op Y⟩).toNatTrans.app
              (ULift.up (Discrete.mk (𝟙 Y ≫ f₀a))) ≫
            eqToHom (congrArg Gc.obj hz1) := by
      have h := congrArg (fun f => eqToHom (congrArg Fc.obj hz1).symm ≫ f) hc0.symm
      simpa only [CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_refl, Category.id_comp] using h
    have hb0_move :
        (commb.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (F₀ ≫ pr2))) =
          eqToHom (congrArg Fb.obj hz2).symm ≫
            (commb.hom.as.app ⟨op Y⟩).toNatTrans.app
              (ULift.up (Discrete.mk (𝟙 Y ≫ f₀b))) ≫
            eqToHom (congrArg Gb.obj hz2) := by
      have h := congrArg (fun f => eqToHom (congrArg Fb.obj hz2).symm ≫ f) hb0.symm
      simpa only [CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_refl, Category.id_comp] using h
    rw [hc0_move, hb0_move] at hF₀
    have hF₀' := congrArg (fun f =>
      eqToHom (congrArg Fc.obj hz1) ≫ f ≫
        eqToHom (congrArg Gb.obj hz2).symm) hF₀
    simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
      CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
      Category.id_comp, Category.comp_id] at hF₀'
    have hmap3 : (𝟙 Y ≫ f₁a) = (F₁ ≫ pr1) := by
      simp only [Category.id_comp, F₁, pr1, pullback.lift_fst]
    have hmap4 : (𝟙 Y ≫ f₁b) = (F₁ ≫ pr2) := by
      simp only [Category.id_comp, F₁, pr2, pullback.lift_snd]
    let hz3 := congrArg (fun m => ULift.up (Discrete.mk m)) hmap3
    let hz4 := congrArg (fun m => ULift.up (Discrete.mk m)) hmap4
    have hc1 := nat_eqToHom (η := (comma.hom.as.app ⟨op Y⟩).toNatTrans) hz3
    have hb1 := nat_eqToHom (η := (commb.hom.as.app ⟨op Y⟩).toNatTrans) hz4
    have hc1_move :
        (comma.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁ ≫ pr1))) =
          eqToHom (congrArg Fc.obj hz3).symm ≫
            (comma.hom.as.app ⟨op Y⟩).toNatTrans.app
              (ULift.up (Discrete.mk (𝟙 Y ≫ f₁a))) ≫
            eqToHom (congrArg Gc.obj hz3) := by
      have h := congrArg (fun f => eqToHom (congrArg Fc.obj hz3).symm ≫ f) hc1.symm
      simpa only [CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_refl, Category.id_comp] using h
    have hb1_move :
        (commb.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (F₁ ≫ pr2))) =
          eqToHom (congrArg Fb.obj hz4).symm ≫
            (commb.hom.as.app ⟨op Y⟩).toNatTrans.app
              (ULift.up (Discrete.mk (𝟙 Y ≫ f₁b))) ≫
            eqToHom (congrArg Gb.obj hz4) := by
      have h := congrArg (fun f => eqToHom (congrArg Fb.obj hz4).symm ≫ f) hb1.symm
      simpa only [CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_refl, Category.id_comp] using h
    rw [hc1_move, hb1_move] at hF₁
    have hF₁' := congrArg (fun f =>
      eqToHom (congrArg Fc.obj hz3) ≫ f ≫
        eqToHom (congrArg Gb.obj hz4).symm) hF₁
    simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
      CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
      Category.id_comp, Category.comp_id] at hF₁'
    have hcomp₀ := by
      haveI := comma_iso (ULift.up (Discrete.mk f₀a))
      exact eqToHom_cancel_of_iso
        (u := (commb.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 Y ≫ f₀b))))
        (v := (comma.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 Y ≫ f₀a))))
        (x := (γY.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 Y))))
        (x' := ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
          ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk F₀)))
        h₀eq hF₀'
    have hcomp₁ := by
      haveI := comma_iso (ULift.up (Discrete.mk f₁a))
      exact eqToHom_cancel_of_iso
        (u := (commb.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 Y ≫ f₁b))))
        (v := (comma.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 Y ≫ f₁a))))
        (x := (γY.hom.as.app ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 Y))))
        (x' := ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
          ⟨op Y⟩).toNatTrans.app (ULift.up (Discrete.mk F₁)))
        h₁eq hF₁'
    rw [hcomp₀, hcomp₁]
    simp only [CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_map]
    simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_trans]
  have hF : yoneda.map F₀ ≫ mm = yoneda.map F₁ ≫ mm := by
    apply yonedaEquiv.injective
    have hn : ∀ F : Y ⟶ pullback ra rb, R.space.map F.op m =
        R.pointOf (b := op Y) ((xab.app ⟨op Y⟩).toFunctor.obj (ULift.up (Discrete.mk F))) := by
      intro F
      rw [← R.pointOf_objOf (b := op Y) (R.space.map F.op m), R.pointOf_eq_iff]
      exact R.objOf_map_pointOf_app_iso xab F
    have hm : ∀ F : Y ⟶ pullback ra rb,
        yonedaEquiv (yoneda.map F ≫ mm) = R.space.map F.op m := by
      intro F
      rw [← yonedaEquiv_naturality]
      exact congrArg _ (yonedaEquiv.apply_symm_apply m)
    rw [hm, hm, hn, hn, R.pointOf_eq_iff]
    exact hxab
  let Qm := H.pullback mm
  let D₀ := pullback F₀ q
  let G₀ : D₀ ⟶ Qm := pullback.snd F₀ q
  let π₀ : D₀ ⟶ Y := pullback.fst F₀ q
  have hπ : π₀ ≫ F₀ = G₀ ≫ q := pullback.condition
  have hlift : yoneda.map (G₀ ≫ g) ≫ a = yoneda.map (π₀ ≫ F₁) ≫ mm := by
    rw [Functor.map_comp, Category.assoc, hQ, ← Category.assoc, ← Functor.map_comp, ← hπ,
      Functor.map_comp, Category.assoc, hF, Functor.map_comp, Category.assoc]
  let G₁ : D₀ ⟶ Qm := H.lift' (G₀ ≫ g) (π₀ ≫ F₁) hlift
  have hG₁q : G₁ ≫ q = π₀ ≫ F₁ := H.lift'_snd _ _ hlift
  have hG₁g : G₁ ≫ g = G₀ ≫ g := H.lift'_fst _ _ hlift
  -- the two lifts agree over the closed part
  have hjF : j ≫ F₀ = j ≫ F₁ := by
    apply pullback.hom_ext
    · simpa only [F₀, F₁, Category.assoc, pullback.lift_fst] using hja
    · simpa only [F₀, F₁, Category.assoc, pullback.lift_snd] using hjb
  have hclosed : ∀ (T : Scheme.{0}) (t : T ⟶ D₀) (h : T ⟶ Z), t ≫ π₀ = h ≫ j →
      t ≫ G₀ = t ≫ G₁ := by
    intro T t h hth
    have h1 : (t ≫ G₀) ≫ g = (t ≫ G₁) ≫ g := by rw [Category.assoc, Category.assoc, hG₁g]
    have h2 : (t ≫ G₀) ≫ q = (t ≫ G₁) ≫ q := by
      rw [Category.assoc, Category.assoc, hG₁q, ← hπ, ← Category.assoc, ← Category.assoc,
        hth, Category.assoc, Category.assoc, hjF]
    apply yoneda.map_injective
    exact (H.isPullback' mm).hom_ext
      (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ h1)
      (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ h2)
  obtain ⟨qq, hqq⟩ := hqs.surj (F₀ (j z))
  obtain ⟨d₀, hd₀, hd₀'⟩ := Scheme.Pullback.exists_preimage_pullback (f := F₀) (g := q)
    (j z) qq hqq.symm
  obtain ⟨w, hw, hw'⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := π₀)
    z d₀ hd₀.symm
  have hG : G₀ d₀ = G₁ d₀ := by
    have h := hclosed _ (pullback.snd j π₀) (pullback.fst j π₀) pullback.condition.symm
    have h' := congrArg (fun m : pullback j π₀ ⟶ Qm => m w) h
    simpa only [Scheme.Hom.comp_apply, hw'] using h'
  obtain ⟨Vc, hVc, hxVc, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := U) (U := ⊤) (x := g (G₀ d₀)) (by simp)
  obtain ⟨Qc, hQc, hxQc, hQcVc⟩ := exists_isAffineOpen_mem_and_subset
    (X := Qm) (U := g ⁻¹ᵁ Vc) (x := G₀ d₀) hxVc
  obtain ⟨D, hD, hxD, hDsub⟩ := exists_isAffineOpen_mem_and_subset
    (X := D₀) (U := G₀ ⁻¹ᵁ Qc ⊓ G₁ ⁻¹ᵁ Qc) (x := d₀)
    ⟨hxQc, show G₁ d₀ ∈ Qc by rw [← hG]; exact hxQc⟩
  let sc : Qc.toScheme ⟶ Vc.toScheme := g.resLE Vc Qc hQcVc
  let ι : Qc.toScheme ⟶ Qm := Qc.ι
  let φa : Qc.toScheme ⟶ Qa := ι ≫ q ≫ pr1
  let φb : Qc.toScheme ⟶ Qb := ι ≫ q ≫ pr2
  have hsc : sc ≫ Vc.ι = ι ≫ g := g.resLE_comp_ι _
  let g₀ : D.toScheme ⟶ Qc.toScheme := G₀.resLE Qc D (fun _ h => (hDsub h).1)
  let g₁ : D.toScheme ⟶ Qc.toScheme := G₁.resLE Qc D (fun _ h => (hDsub h).2)
  have hg₀ : g₀ ≫ ι = D.ι ≫ G₀ := G₀.resLE_comp_ι _
  have hg₁ : g₁ ≫ ι = D.ι ≫ G₁ := G₁.resLE_comp_ι _
  have hfa : Flat φa := by
    have : Flat pr1 := MorphismProperty.pullback_fst (P := @Flat) ra rb inferInstance
    dsimp only [φa, ι]
    infer_instance
  have hfb : Flat φb := by
    have : Flat pr2 := MorphismProperty.pullback_snd (P := @Flat) ra rb inferInstance
    dsimp only [φb, ι]
    infer_instance
  have hr : φa ≫ ra = φb ≫ rb := by
    simp only [φa, φb, Category.assoc, hpr]
  -- the chart of the fibre product of the two base charts
  let xc : (schemeStack Vc.toScheme).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{1, 0} va vb) :=
    (show (schemeStack Vc.toScheme).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space from
      ofPresheafHom (yoneda.map Vc.ι) ≫
        ofPresheafHom a) ≫ R.bicategoricalEquivalence.hom
  obtain ⟨ka, ⟨er⟩⟩ := exists_schemeStackMap_iso (U := Vc.toScheme) (S := Va)
    (xc ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} va vb)
  obtain ⟨kb, ⟨es⟩⟩ := exists_schemeStackMap_iso (U := Vc.toScheme) (S := Vb)
    (xc ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} va vb)
  let γ : (show SS Vc.toScheme ⟶ SS Va from schemeStackMap ka) ≫ va ≅
      (show SS Vc.toScheme ⟶ SS Vb from schemeStackMap kb) ≫ vb :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er.symm va ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) xc
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} va vb) va ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) xc
        (TauCeti.Stack.twoFiberProduct.iso.{1, 0} va vb) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) xc
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} va vb) vb).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) es vb
  have hxc : ∀ (b : Scheme.{0}) (t : b ⟶ Qc.toScheme),
      Nonempty ((xc.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ sc))) ≅
        (xab.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ ι ≫ q)))) := by
    intro b t
    have h1 : (xc.app ⟨op b⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ sc))) =
        R.objOf (b := op b) (a.app (op b) ((t ≫ sc) ≫ Vc.ι)) := by
      rfl
    have h2 : (t ≫ sc) ≫ Vc.ι = (t ≫ ι) ≫ g := by
      rw [Category.assoc, hsc, Category.assoc]
    rw [h1, h2, show t ≫ ι ≫ q = (t ≫ ι) ≫ q by rw [Category.assoc]]
    exact hobj b (t ≫ ι)
  have hsqa : φa ≫ sa = sc ≫ ka := by
    obtain ⟨e⟩ := hxc Qc.toScheme (𝟙 _)
    have h1 := schemeStack_as_eq ((er.hom.as.app ⟨op Qc.toScheme⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 _ ≫ sc))))
    have h2 := schemeStack_as_eq e.hom.fst
    have h3 := congrArg (fun x => x.down.as) (schemeStackMap_app_obj_point ka
      (b := op Qc.toScheme) (𝟙 _ ≫ sc))
    have h4 := congrArg (fun x => x.down.as) (schemeStackMap_app_obj_point (pr1 ≫ sa)
      (b := op Qc.toScheme) (𝟙 _ ≫ ι ≫ q))
    have h5 := h4.symm.trans (h2.symm.trans (h1.trans h3))
    change (𝟙 _ ≫ ι ≫ q) ≫ pr1 ≫ sa = (𝟙 _ ≫ sc) ≫ ka at h5
    simpa only [φa, Category.id_comp, Category.assoc] using h5
  have hsqb : φb ≫ sb = sc ≫ kb := by
    obtain ⟨e⟩ := hxc Qc.toScheme (𝟙 _)
    have h1 := schemeStack_as_eq ((es.hom.as.app ⟨op Qc.toScheme⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 _ ≫ sc))))
    have h2 := schemeStack_as_eq e.hom.snd
    have h3 := congrArg (fun x => x.down.as) (schemeStackMap_app_obj_point kb
      (b := op Qc.toScheme) (𝟙 _ ≫ sc))
    have h4 := congrArg (fun x => x.down.as) (schemeStackMap_app_obj_point (pr2 ≫ sb)
      (b := op Qc.toScheme) (𝟙 _ ≫ ι ≫ q))
    have h5 := h4.symm.trans (h2.symm.trans (h1.trans h3))
    change (𝟙 _ ≫ ι ≫ q) ≫ pr2 ≫ sb = (𝟙 _ ≫ sc) ≫ kb at h5
    simpa only [φb, Category.id_comp, Category.assoc] using h5
  have hcell : ∀ (b : Scheme.{0}) (t : b ⟶ Qc.toScheme),
      ∃ (e₁ : (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ra).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ φa)))) =
          (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap rb).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ φb)))))
        (e₂ : (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sa).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ φa)))) =
          (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ka).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ sc)))))
        (e₃ : (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap kb).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ sc)))) =
          (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sb).app ⟨op b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (t ≫ φb))))),
        eqToHom e₁ ≫ (commb.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ φb))) =
          (comma.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ φa))) ≫
            eqToHom e₂ ≫
            (γ.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ sc))) ≫
            eqToHom e₃ := by
    intro b t
    let z : (SS Vc.toScheme).obj ⟨op b⟩ := ULift.up (Discrete.mk (t ≫ sc))
    obtain ⟨e⟩ := hxc b t
    have hxabF : ((xab.app ⟨op b⟩).toFunctor.obj
        (ULift.up (Discrete.mk (t ≫ ι ≫ q)))).iso.hom =
        ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
          ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) := by
      dsimp only [xab]
      change (TauCeti.Stack.twoFiberProduct.liftIso va vb
        (schemeStackMap (pr1 ≫ sa)) (schemeStackMap (pr2 ≫ sb)) γab
        ⟨op b⟩ (ULift.up (Discrete.mk (t ≫ ι ≫ q)))).hom =
        (γab.hom.as.app ⟨op b⟩).toNatTrans.app
          (ULift.up (Discrete.mk (t ≫ ι ≫ q)))
      rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
    have hw' : (va.app ⟨op b⟩).toFunctor.map e.hom.fst ≫
        ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
          ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) =
        ((xc.app ⟨op b⟩).toFunctor.obj z).iso.hom ≫
          (vb.app ⟨op b⟩).toFunctor.map e.hom.snd := by
      have hw := e.hom.w
      simpa only [hxabF] using hw
    have nat_eqToHom : ∀ {D : Type 1} [Category.{0, 1} D] {E : Type 1} [Category.{0, 1} E]
        {F G : D ⥤ E} (η : F ⟶ G) {X Y' : D} (h : X = Y'),
        η.app X ≫ eqToHom (congrArg G.obj h) =
          eqToHom (congrArg F.obj h) ≫ η.app Y' := by
      intro D _ E _ F G η X Y' h
      have hnat := η.naturality (eqToHom h)
      simpa only [CategoryTheory.eqToHom_map] using hnat.symm
    let Fc := (((show SS Qa ⟶ SS P from schemeStackMap ra) ≫ p).app ⟨op b⟩).toFunctor
    let Gc := (((show SS Qa ⟶ SS Va from schemeStackMap sa) ≫ va).app ⟨op b⟩).toFunctor
    let Fb := (((show SS Qb ⟶ SS P from schemeStackMap rb) ≫ p).app ⟨op b⟩).toFunctor
    let Gb := (((show SS Qb ⟶ SS Vb from schemeStackMap sb) ≫ vb).app ⟨op b⟩).toFunctor
    obtain ⟨k₁, k₂, k₃, hFraw⟩ :=
      compositeCell_value p va vb ra sa comma rb sb commb pr1 pr2 hpr b (t ≫ ι ≫ q)
    have hma : (t ≫ ι ≫ q) ≫ pr1 = t ≫ φa := by
      simp only [φa, Category.assoc]
    have hmb : (t ≫ ι ≫ q) ≫ pr2 = t ≫ φb := by
      simp only [φb, Category.assoc]
    let hza := congrArg (fun m => ULift.up (Discrete.mk m)) hma
    let hzb := congrArg (fun m => ULift.up (Discrete.mk m)) hmb
    have hca := nat_eqToHom (η := (comma.hom.as.app ⟨op b⟩).toNatTrans) hza
    have hcb := nat_eqToHom (η := (commb.hom.as.app ⟨op b⟩).toNatTrans) hzb
    have hc_move :
        (comma.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk ((t ≫ ι ≫ q) ≫ pr1))) =
          eqToHom (congrArg Fc.obj hza) ≫
            (comma.hom.as.app ⟨op b⟩).toNatTrans.app
              (ULift.up (Discrete.mk (t ≫ φa))) ≫
            eqToHom (congrArg Gc.obj hza).symm := by
      have h := congrArg (fun f => f ≫ eqToHom (congrArg Gc.obj hza).symm) hca
      simpa only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
        Category.id_comp, Category.comp_id] using h
    have hb_move :
        (commb.hom.as.app ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk ((t ≫ ι ≫ q) ≫ pr2))) =
          eqToHom (congrArg Fb.obj hzb) ≫
            (commb.hom.as.app ⟨op b⟩).toNatTrans.app
              (ULift.up (Discrete.mk (t ≫ φb))) ≫
            eqToHom (congrArg Gb.obj hzb).symm := by
      have h := congrArg (fun f => f ≫ eqToHom (congrArg Gb.obj hzb).symm) hcb
      simpa only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
        Category.id_comp, Category.comp_id] using h
    rw [hc_move, hb_move] at hFraw
    have hF := congrArg (fun f =>
      eqToHom (congrArg Fc.obj hza).symm ≫ f ≫
        eqToHom (congrArg Gb.obj hzb)) hFraw
    simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
      CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
      Category.id_comp, Category.comp_id] at hF
    have comp_eqToHom_self : ∀ {A B : (S.toSchPseudofunctor).obj ⟨op b⟩}
        (f : A ⟶ B) (h : B = B), f ≫ eqToHom h = f := by
      intro A B f h
      rw [CategoryTheory.eqToHom_refl, Category.comp_id]
    have eqToHom_self_comp : ∀ {A B : (S.toSchPseudofunctor).obj ⟨op b⟩}
        (h : A = A) (f : A ⟶ B), eqToHom h ≫ f = f := by
      intro A B h f
      rw [CategoryTheory.eqToHom_refl, Category.id_comp]
    have hγ_simpl :
        (γ.hom.as.app ⟨op b⟩).toNatTrans.app z =
          (va.app ⟨op b⟩).toFunctor.map
              ((er.symm.hom.as.app ⟨op b⟩).toNatTrans.app z) ≫
            ((xc.app ⟨op b⟩).toFunctor.obj z).iso.hom ≫
            (vb.app ⟨op b⟩).toFunctor.map
              ((es.hom.as.app ⟨op b⟩).toNatTrans.app z) := by
      simp only [γ, Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app]
      simp only [Cat.Hom.toNatTrans_comp, CategoryTheory.NatTrans.comp_app]
      simp only [Cat.whiskerRight_app, Cat.whiskerLeft_app,
        CategoryTheory.Cat.associator_hom_app, CategoryTheory.Cat.associator_inv_app,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        CategoryTheory.eqToHom_app, CategoryTheory.eqToHom_map]
      simp only [eqToHom_self_comp, comp_eqToHom_self, Category.id_comp, Category.comp_id]
    haveI : IsDiscrete ((SS Va).obj ⟨op b⟩) := by
      dsimp only [schemeStack]
      infer_instance
    haveI : IsDiscrete ((SS Vb).obj ⟨op b⟩) := by
      dsimp only [schemeStack]
      infer_instance
    have map_va : ∀ {A B : (SS Va).obj ⟨op b⟩} (f : A ⟶ B),
        (va.app ⟨op b⟩).toFunctor.map f =
          eqToHom (congrArg (va.app ⟨op b⟩).toFunctor.obj (IsDiscrete.eq_of_hom f)) :=
      fun f => CategoryTheory.Functor.map_eq_eqToHom_of_isDiscrete _ f
    have map_vb : ∀ {A B : (SS Vb).obj ⟨op b⟩} (f : A ⟶ B),
        (vb.app ⟨op b⟩).toFunctor.map f =
          eqToHom (congrArg (vb.app ⟨op b⟩).toFunctor.obj (IsDiscrete.eq_of_hom f)) :=
      fun f => CategoryTheory.Functor.map_eq_eqToHom_of_isDiscrete _ f
    let her := IsDiscrete.eq_of_hom ((er.symm.hom.as.app ⟨op b⟩).toNatTrans.app z)
    let hes := IsDiscrete.eq_of_hom ((es.hom.as.app ⟨op b⟩).toNatTrans.app z)
    let ha := IsDiscrete.eq_of_hom e.hom.fst
    let hb := IsDiscrete.eq_of_hom e.hom.snd
    let herV := congrArg (va.app ⟨op b⟩).toFunctor.obj her
    let hesV := congrArg (vb.app ⟨op b⟩).toFunctor.obj hes
    let haV := congrArg (va.app ⟨op b⟩).toFunctor.obj ha
    let hbV := congrArg (vb.app ⟨op b⟩).toFunctor.obj hb
    have hw'' : eqToHom haV ≫
        ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
          ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) =
        ((xc.app ⟨op b⟩).toFunctor.obj z).iso.hom ≫
          eqToHom hbV := by
      simpa only [map_va, map_vb, herV, hesV, haV, hbV, ha, hb] using hw'
    have hxc_eq : ((xc.app ⟨op b⟩).toFunctor.obj z).iso.hom =
        eqToHom haV ≫
          ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
            ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) ≫
          eqToHom hbV.symm := by
      have h := congrArg (fun f => f ≫ eqToHom hbV.symm) hw''
      simpa only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
        Category.id_comp, Category.comp_id] using h.symm
    have hγcomp :
        (γ.hom.as.app ⟨op b⟩).toNatTrans.app z =
          eqToHom (herV.trans haV) ≫
            ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
              ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) ≫
            eqToHom (hbV.symm.trans hesV) := by
      calc
        (γ.hom.as.app ⟨op b⟩).toNatTrans.app z
            = (va.app ⟨op b⟩).toFunctor.map
                ((er.symm.hom.as.app ⟨op b⟩).toNatTrans.app z) ≫
              ((xc.app ⟨op b⟩).toFunctor.obj z).iso.hom ≫
              (vb.app ⟨op b⟩).toFunctor.map
                ((es.hom.as.app ⟨op b⟩).toNatTrans.app z) := hγ_simpl
        _ = eqToHom herV ≫ ((xc.app ⟨op b⟩).toFunctor.obj z).iso.hom ≫
              eqToHom hesV := by
              rw [map_va, map_vb]
        _ = eqToHom herV ≫
              (eqToHom haV ≫
                ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
                  ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) ≫
                eqToHom hbV.symm) ≫ eqToHom hesV := by
              rw [hxc_eq]
        _ = (eqToHom herV ≫ eqToHom haV) ≫
              ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
                ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) ≫
              (eqToHom hbV.symm ≫ eqToHom hesV) := by
              simp only [Category.assoc]
        _ = eqToHom (herV.trans haV) ≫
              ((compositeCell p va vb ra sa comma rb sb commb pr1 pr2 hpr).hom.as.app
                ⟨op b⟩).toNatTrans.app (ULift.up (Discrete.mk (t ≫ ι ≫ q))) ≫
              eqToHom (hbV.symm.trans hesV) := by
              rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans]
    have he₁ : (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ra).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (t ≫ φa)))) =
        (p.app ⟨op b⟩).toFunctor.obj (((schemeStackMap rb).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (t ≫ φb)))) := by
      rw [hssm ra (b := op b) (ψ := t ≫ φa), hssm rb (b := op b) (ψ := t ≫ φb)]
      have hm : (t ≫ φa) ≫ ra = (t ≫ φb) ≫ rb := by
        calc (t ≫ φa) ≫ ra = t ≫ (φa ≫ ra) := Category.assoc _ _ _
          _ = t ≫ (φb ≫ rb) := by rw [hr]
          _ = (t ≫ φb) ≫ rb := (Category.assoc _ _ _).symm
      exact congrArg (fun m => (p.app ⟨op b⟩).toFunctor.obj
        (ULift.up (Discrete.mk m))) hm
    have he₂ : (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sa).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (t ≫ φa)))) =
        (va.app ⟨op b⟩).toFunctor.obj (((schemeStackMap ka).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (t ≫ sc)))) := by
      rw [hssm sa (b := op b) (ψ := t ≫ φa), hssm ka (b := op b) (ψ := t ≫ sc)]
      have hm : (t ≫ φa) ≫ sa = (t ≫ sc) ≫ ka := by
        calc (t ≫ φa) ≫ sa = t ≫ (φa ≫ sa) := Category.assoc _ _ _
          _ = t ≫ (sc ≫ ka) := by rw [hsqa]
          _ = (t ≫ sc) ≫ ka := (Category.assoc _ _ _).symm
      exact congrArg (fun m => (va.app ⟨op b⟩).toFunctor.obj
        (ULift.up (Discrete.mk m))) hm
    have he₃ : (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap kb).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (t ≫ sc)))) =
        (vb.app ⟨op b⟩).toFunctor.obj (((schemeStackMap sb).app ⟨op b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (t ≫ φb)))) := by
      rw [hssm kb (b := op b) (ψ := t ≫ sc), hssm sb (b := op b) (ψ := t ≫ φb)]
      have hm : (t ≫ sc) ≫ kb = (t ≫ φb) ≫ sb := by
        calc (t ≫ sc) ≫ kb = t ≫ (sc ≫ kb) := Category.assoc _ _ _
          _ = t ≫ (φb ≫ sb) := by rw [← hsqb]
          _ = (t ≫ φb) ≫ sb := (Category.assoc _ _ _).symm
      exact congrArg (fun m => (vb.app ⟨op b⟩).toFunctor.obj
        (ULift.up (Discrete.mk m))) hm
    refine ⟨he₁, he₂, he₃, ?_⟩
    rw [hγcomp]
    simp only [Category.assoc]
    simp only [CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_trans]
    simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [show eqToHom he₁ = eqToHom k₁ from
      congrArg eqToHom (Subsingleton.elim he₁ k₁)]
    exact hF
  refine ⟨Vc.toScheme, Qc.toScheme, D.toScheme, hVc, hQc, hD, sc, φa, φb, hfa, hfb, ka, kb,
    hsqa, hsqb, hr, γ, hcell, D.ι ≫ π₀, ?_, g₀, g₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Etale π₀ := MorphismProperty.pullback_fst (P := @Etale) F₀ q hq
    infer_instance
  · simp only [φa, ← Category.assoc, hg₀]
    simp only [Category.assoc, ← reassoc_of% hπ, F₀, pr1, pullback.lift_fst]
  · simp only [φb, ← Category.assoc, hg₀]
    simp only [Category.assoc, ← reassoc_of% hπ, F₀, pr2, pullback.lift_snd]
  · simp only [φa, ← Category.assoc, hg₁]
    simp only [Category.assoc, reassoc_of% hG₁q, F₁, pr1, pullback.lift_fst]
  · simp only [φb, ← Category.assoc, hg₁]
    simp only [Category.assoc, reassoc_of% hG₁q, F₁, pr2, pullback.lift_snd]
  · apply (cancel_mono Vc.ι).mp
    rw [Category.assoc, Category.assoc, hsc, ← Category.assoc, hg₀, ← Category.assoc, hg₁,
      Category.assoc, Category.assoc, hG₁g]
  · intro T t h hth
    apply (cancel_mono ι).mp
    rw [Category.assoc, Category.assoc, hg₀, hg₁, ← Category.assoc, ← Category.assoc]
    exact hclosed T (t ≫ D.ι) h (by rw [Category.assoc]; exact hth)
  · exact ⟨⟨d₀, hxD⟩, by rw [Scheme.Hom.comp_apply]; exact hd₀⟩

end HodgeAtoms.Stack
