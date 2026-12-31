module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.coarse_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.alg_space_finite_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_atlas_saturated_closed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.StacksBridge

namespace HodgeAtoms.Stack

universe u

/-- Every point of a scheme is the image of a point with values in an algebraically closed field. -/
private theorem exists_algClosed_point {W : Scheme.{u}} (w : W) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (y : Spec (.of K) ⟶ W),
      ∀ x : Spec (.of K), y x = w := by
  let κ := W.residueField w
  let g : κ ⟶ CommRingCat.of (AlgebraicClosure κ) :=
    CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))
  exact ⟨AlgebraicClosure κ, inferInstance, inferInstance, Spec.map g ≫ W.fromSpecResidueField w,
    fun x => W.fromSpecResidueField_apply w (Spec.map g x)⟩

/-- An étale surjective morphism from a scheme to a stack is a smooth atlas, so objects lift to it
étale locally. -/
private theorem exists_etale_lift_of_atlas {B : Scheme.{u}} (X : StackOver B) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X.X)
    (hpet : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpsurj : IsRepresentableWith (HoldsViaSome @Surjective) p) {T : Scheme.{u}}
    (x : X.X.toSchPseudofunctor.obj (.mk (op T))) :
    ∃ (E : Scheme.{u}) (e : E ⟶ T) (a : E ⟶ U), Surjective e ∧
      Nonempty ((p.app ⟨op E⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅
        (X.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) := by
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hpet.1, hpet.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hpet.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, (inferInstance : Smooth (yoneda.preimage (π.a ≫ R.toBase)))⟩
  obtain ⟨E, e, a, ε, -, he⟩ := atlasLift_exists (𝒳 := X) ⟨U, p, hsm, hpsurj⟩ x
  exact ⟨E, e, a, he, ⟨ε⟩⟩

section Chart

variable {B : Scheme.{u}} {X : StackOver B} {M : Over (AlgSpace.ofScheme.obj B)}
  {π : StackOver.Hom X (StackOver.ofAlgSpace M)} {U : Over B}
  {p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X}
  {T P : Scheme.{u}} {t : yoneda.obj T ⟶ M.left.obj} {pU : P ⟶ U.left} {pT : P ⟶ T}

/-- The value of the coarse map of an atlas at a point of the atlas. -/
private theorem coarseAtlas_app {W : Scheme.{u}} (v : W ⟶ U.left) :
    (homOfStrongTrans (p.left.vcomp π.left)).app (op W) v =
      pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj
        ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨v⟩⟩)) :=
  rfl

/-- A morphism to the fibre product `P` of `U` and `T` over the coarse space, from an object of
the atlas and a morphism to `T` with the same coarse point. -/
private theorem exists_lift_chart
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT)
      (homOfStrongTrans (p.left.vcomp π.left)) t)
    {W : Scheme.{u}} (v : W ⟶ U.left) (w : W ⟶ T)
    (h : pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj
        ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨v⟩⟩)) = t.app (op W) w) :
    ∃ z : W ⟶ P, z ≫ pU = v ∧ z ≫ pT = w := by
  have hc : yoneda.map v ≫ homOfStrongTrans (p.left.vcomp π.left) = yoneda.map w ≫ t := by
    apply yonedaEquiv.injective
    change (homOfStrongTrans (p.left.vcomp π.left)).app (op W) (𝟙 W ≫ v) = t.app (op W) (𝟙 W ≫ w)
    rw [Category.id_comp, Category.id_comp]
    exact h
  refine ⟨yoneda.preimage (hpb.lift _ _ hc), ?_, ?_⟩
  · apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hpb.lift_fst]
  · apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hpb.lift_snd]

/-- The coarse point of a point of the fibre product `P`. -/
private theorem coarse_chart
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT)
      (homOfStrongTrans (p.left.vcomp π.left)) t)
    {W : Scheme.{u}} (z : W ⟶ P) :
    pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj
        ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨z ≫ pU⟩⟩)) = t.app (op W) (z ≫ pT) :=
  congrArg (fun α : yoneda.obj P ⟶ M.left.obj => α.app (op W) z) hpb.w

/-- The base change of an étale surjective atlas to a scheme over the coarse space is surjective. -/
private theorem chart_surjective (hπ : IsGeometricPointBijection X.X M.left π.left)
    (hpet : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hpsurj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT)
      (homOfStrongTrans (p.left.vcomp π.left)) t) :
    Surjective pT := by
  refine ⟨fun s => ?_⟩
  obtain ⟨K, _, _, y, hy⟩ := exists_algClosed_point s
  obtain ⟨x, hx⟩ := hπ.exists_obj K (t.app (op _) y)
  obtain ⟨E, e, a, he, ⟨ε⟩⟩ := exists_etale_lift_of_atlas X p.left hpet hpsurj x
  obtain ⟨z, -, hz⟩ := exists_lift_chart hpb a (e ≫ y) (by
    refine (hom_eq M.left.obj ((π.left.app ⟨op E⟩).toFunctor.map ε.hom)).trans ?_
    refine (coarsePt_map π.left e x).trans ((congrArg (M.left.obj.map e.op) hx).trans ?_)
    exact (congrArg (fun α => α y) (t.naturality e.op)).symm)
  obtain ⟨k, hk⟩ := he.surj default
  refine ⟨z k, ?_⟩
  change (z ≫ pT) k = s
  rw [hz]
  exact hy (e k)

/-- The points of `P` over the same point of `T` are related by an étale quasi-compact
correspondence: the base change of the groupoid of the atlas. -/
private theorem exists_chart_relation (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hπ : IsGeometricPointBijection X.X M.left π.left)
    (hpet : IsRepresentableWith (HoldsViaSome @Etale) p.left) [QuasiCompact U.hom]
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT)
      (homOfStrongTrans (p.left.vcomp π.left)) t) :
    ∃ (E : Scheme.{u}) (e₁ e₂ : E ⟶ P), Etale e₁ ∧ QuasiCompact e₁ ∧
      ∀ v₁ v₂ : P, pT v₁ = pT v₂ ↔ ∃ x : E, e₁ x = v₁ ∧ e₂ x = v₂ := by
  obtain ⟨R, s, r, -, -, -, isoOfR, -, -, -, -, -, -, -, -, -, -, -, -, hr_et, hfin, -, hr_surj, -⟩ :=
    StacksKeelMoriHodgeBridge.etaleGroupoidScheme_of_etaleAtlas X hDM hSep U p hpet
  have hr_qc : QuasiCompact r.left := by
    rw [← pullback.lift_fst (f := U.hom) (g := U.hom) r.left s.left (r.w.trans s.w.symm)]
    infer_instance
  let E := pullback pU r.left
  let e₁ : E ⟶ P := pullback.fst pU r.left
  let a : E ⟶ R.left := pullback.snd pU r.left
  have ha : e₁ ≫ pU = a ≫ r.left := pullback.condition
  obtain ⟨e₂, h₂U, h₂T⟩ := exists_lift_chart hpb (a ≫ s.left) (e₁ ≫ pT) (by
    refine (hom_eq M.left.obj ((π.left.app ⟨op E⟩).toFunctor.map (isoOfR a).inv)).trans ?_
    rw [← ha]
    exact coarse_chart hpb e₁)
  refine ⟨E, e₁, e₂, inferInstance, inferInstance, fun v₁ v₂ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback v₁ v₂ h
    obtain ⟨K, _, _, y, hy⟩ := exists_algClosed_point w
    let z₁ := y ≫ pullback.fst pT pT
    let z₂ := y ≫ pullback.snd pT pT
    have hz : z₁ ≫ pT = z₂ ≫ pT := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨ε⟩ := hπ.nonempty_iso_obj K
      ((coarse_chart hpb z₁).trans ((congrArg (t.app (op _)) hz).trans (coarse_chart hpb z₂).symm))
    obtain ⟨b, hb₁, hb₂, -⟩ := hr_surj _ _ ε
    let k : Spec (.of K) ⟶ E := pullback.lift z₁ b hb₁.symm
    have hk₁ : k ≫ e₁ = z₁ := pullback.lift_fst _ _ _
    have hk₂ : k ≫ e₂ = z₂ := by
      apply yoneda.map_injective
      apply hpb.hom_ext
      · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, h₂U, ← Category.assoc,
          pullback.lift_snd, hb₂]
      · rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, h₂T, ← Category.assoc, hk₁, hz]
    refine ⟨k default, ?_, ?_⟩
    · change (k ≫ e₁) default = v₁
      rw [hk₁, ← hw₁]
      exact congrArg (pullback.fst pT pT) (hy default)
    · change (k ≫ e₂) default = v₂
      rw [hk₂, ← hw₂]
      exact congrArg (pullback.snd pT pT) (hy default)
  · rintro ⟨x, rfl, rfl⟩
    exact (congrArg (fun g : E ⟶ T => g x) h₂T).symm

/-- The base change of an étale surjective atlas to a scheme over the coarse space is an open map. -/
private theorem chart_isOpenMap (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hC : coarseModuliSpaceDMStack X hDM hSep hFT M.left π.left)
    (hpet : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hpsurj : IsRepresentableWith (HoldsViaSome @Surjective) p.left) [QuasiCompact U.hom]
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT)
      (homOfStrongTrans (p.left.vcomp π.left)) t) :
    IsOpenMap pT := by
  intro O hO
  have hsurj := chart_surjective hC.2 hpet hpsurj hpb
  obtain ⟨E, e₁, e₂, _, _, hE⟩ := exists_chart_relation hDM hSep hC.2 hpet hpb
  have hsat : pT ⁻¹' (pT '' O) = e₁ '' (e₂ ⁻¹' O) := by
    ext v
    constructor
    · rintro ⟨o, ho, hov⟩
      obtain ⟨x, hx₁, hx₂⟩ := (hE v o).1 hov.symm
      exact ⟨x, by rwa [Set.mem_preimage, hx₂], hx₁⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e₂ x, hx, ((hE _ _).2 ⟨x, rfl, rfl⟩).symm⟩
  have hopen : IsOpen (pT ⁻¹' (pT '' O)) := by
    rw [hsat]
    exact e₁.isOpenMap _ (hO.preimage e₂.continuous)
  have hcl := coarseAtlas_isClosed_image_of_saturated X hDM hSep hFT M.left π.left hC p.left hpet
    hpsurj t pU pT hpb (pT ⁻¹' (pT '' O))ᶜ hopen.isClosed_compl (fun K _ z₁ z₂ h _ x => by
      have hx : pT (z₁ x) = pT (z₂ x) := congrArg (fun g : Spec (.of K) ⟶ T => g x) h
      simp only [Set.mem_compl_iff, Set.mem_preimage, hx])
  rw [← Set.preimage_compl, Set.image_preimage_eq _ hsurj.surj] at hcl
  exact isClosed_compl_iff.1 hcl

/-- The fibres of the base change of an atlas to a scheme over the coarse space are finite. -/
private theorem chart_finite_fibre (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hπ : IsGeometricPointBijection X.X M.left π.left)
    (hpet : IsRepresentableWith (HoldsViaSome @Etale) p.left) [QuasiCompact U.hom]
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT)
      (homOfStrongTrans (p.left.vcomp π.left)) t) (s : T) :
    (pT ⁻¹' {s}).Finite := by
  obtain ⟨E, e₁, e₂, _, _, hE⟩ := exists_chart_relation hDM hSep hπ hpet hpb
  rcases (pT ⁻¹' {s}).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · rw [h]; exact Set.finite_empty
  · refine ((e₁.finite_preimage_singleton v).image e₂).subset fun w hw => ?_
    obtain ⟨x, hx₁, hx₂⟩ := (hE v w).1 ((show pT v = s from hv).trans (show pT w = s from hw).symm)
    exact ⟨x, hx₁, hx₂⟩

end Chart

/-- **Quasi-finite charts over the coarse space.** Let `X` be a separated Deligne–Mumford stack of
finite type over a Noetherian scheme `B`, with coarse moduli space `(M, π)`. Every point `m` of `M`
with values in a scheme `S` lifts to an object of `X` over a scheme `V ⟶ S` that is separated,
locally of finite type, locally quasi-finite, universally open and surjective: take the base change
of an affine étale atlas of `X`. -/
public theorem exists_quasiFinite_chart_over_coarse {B : Scheme.{u}} [IsNoetherian B] (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (M : Over (AlgSpace.ofScheme.obj B)) (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hMsep : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M.left π.left)
    (S : Scheme.{u}) (m : M.left.obj.obj (op S)) :
    ∃ (V : Scheme.{u}) (f : V ⟶ S) (z : X.X.toSchPseudofunctor.obj (.mk (op V))),
      IsSeparated f ∧ LocallyOfFiniteType f ∧ LocallyQuasiFinite f ∧ UniversallyOpen f ∧
        Surjective f ∧
        pt M.left.obj ((π.left.app ⟨op V⟩).toFunctor.obj z) = M.left.obj.map f.op m := by
  obtain ⟨U, p, hUaff, hUlft, hpet, hpsurj⟩ := exists_affine_etale_atlas X hDM hFT
  have hUqc : QuasiCompact U.hom := quasiCompact_of_compactSpace U.hom
  have hUsep : IsSeparated U.hom := inferInstance
  let c : yoneda.obj U.left ⟶ M.left.obj := homOfStrongTrans (p.left.vcomp π.left)
  let t : yoneda.obj S ⟶ M.left.obj := yonedaEquiv.symm m
  let q : M.left.obj ⟶ yoneda.obj B := M.hom.hom
  have hq : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (pullback.diagonal q) :=
    (algebraic_space_agreement_separated M).mp hMsep
  obtain ⟨V, f, pU_y, hpb_y⟩ :=
    (M.left.property.representableDiagonal.relativelyRepresentable c) t
  let pU : V ⟶ U.left := yoneda.preimage pU_y
  have hpb : IsPullback (yoneda.map pU) (yoneda.map f) c t := by
    rw [yoneda.map_preimage]; exact hpb_y
  have hu : yoneda.map U.hom = c ≫ q := by
    apply yonedaEquiv.injective
    change 𝟙 U.left ≫ U.hom = q.app (op U.left) (c.app (op U.left) (𝟙 U.left))
    exact (StackOver.Hom.str_app p U.left ⟨⟨𝟙 U.left⟩⟩).symm.trans (str_eq_coarsePt π _)
  let v : S ⟶ B := yoneda.preimage (t ≫ q)
  have hv : yoneda.map v = t ≫ q := yoneda.map_preimage _
  have hc : pU ≫ U.hom = f ≫ v := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, hu, hv, ← Category.assoc, ← Category.assoc, hpb.w]
  let l := pullback.lift pU f hc
  have hl : AlgebraicGeometry.IsClosedImmersion l :=
    isClosedImmersion_lift_of_diagonal q hq c t U.hom v hu hv hpb l
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hf : l ≫ pullback.snd U.hom v = f := pullback.lift_snd _ _ _
  have hfsep : IsSeparated f := by rw [← hf]; infer_instance
  have hflft : LocallyOfFiniteType f := by rw [← hf]; infer_instance
  refine ⟨V, f, (p.left.app ⟨op V⟩).toFunctor.obj ⟨⟨pU⟩⟩, hfsep, hflft,
    LocallyQuasiFinite.of_finite_preimage_singleton f
      (chart_finite_fibre hDM hSep hπ.2 hpet hpb), ⟨?_⟩,
    chart_surjective hπ.2 hpet hpsurj hpb, ?_⟩
  · intro V' S' i₁ i₂ f' h
    refine chart_isOpenMap (t := yoneda.map i₂ ≫ t) (pU := i₁ ≫ pU) hDM hSep hFT hπ hpet hpsurj ?_
    rw [yoneda.map_comp]
    exact (h.flip.map yoneda).paste_horiz hpb
  · have h := congrArg (fun α : yoneda.obj V ⟶ M.left.obj => α.app (op V) (𝟙 V)) hpb.w
    change c.app (op V) (𝟙 V ≫ pU) = t.app (op V) (𝟙 V ≫ f) at h
    rw [Category.id_comp, Category.id_comp] at h
    exact h

end HodgeAtoms.Stack
