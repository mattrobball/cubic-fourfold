module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import TauCeti.AlgebraicGeometry.RationalPoint.Image

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Etale-local lift from geometric-point lifts, assuming the relative diagonal of `g` is
representably etale: if `α` lifts to `W0` at every geometric point of `T`, then after a single
etale surjective base change `Z ⟶ T` it lifts between the pulled-back points. The pullback of
the relative diagonal along the point `(y0, y0', α)` of `W0 ×_W W0` is the etale algebraic
space of lifts; an etale presentation of it by a scheme `Z` gives the cover and the universal
lift, and the geometric-point lifts say the presentation is surjective (Stacks Project,
Lemma 106.13.5, Tag 0DUQ, and Lemma 106.13.7, Tag 0DUS). -/
@[blueprint "HodgeAtoms.Stack.liftMorphism_etaleLocal_ofGeom_ofRelativeDiagonal"]
theorem liftMorphism_etaleLocal_ofGeom_ofRelativeDiagonal
    {W0 W : StackInGroupoids.{u}} (g : StackInGroupoids.Hom W0 W)
    (hgΔ : IsRepresentableWith (HoldsViaSome @Etale) (relativeStackDiagonal.{u, u + 1} g))
    (T : Scheme.{u})
    (y0 y0' : W0.toSchPseudofunctor.obj ⟨op T⟩)
    (α : (g.app ⟨op T⟩).toFunctor.obj y0 ⟶ (g.app ⟨op T⟩).toFunctor.obj y0')
    (hgeo : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ T),
      ∃ γ : (W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0 ⟶
          (W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0',
        (g.app ⟨op (Spec (.of K))⟩).toFunctor.map γ =
          (g.naturalityObjIso b.op.toLoc y0).hom ≫
            (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.map α ≫
            (g.naturalityObjIso b.op.toLoc y0').inv) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ T)
      (γZ : (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y0 ⟶
        (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y0'),
      Etale p ∧ Surjective p ∧
      (g.app ⟨op Z⟩).toFunctor.map γZ =
        (g.naturalityObjIso p.op.toLoc y0).hom ≫
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α ≫
          (g.naturalityObjIso p.op.toLoc y0').inv := by
  classical
  haveI : IsIso α := by
    have := W.isGroupoid T
    infer_instance
  -- The relative diagonal and its projection isomorphisms `δ ≫ fst ≅ 𝟙`, `δ ≫ snd ≅ 𝟙`.
  set δ := relativeStackDiagonal.{u, u + 1} g with hδdef
  obtain ⟨eA, eB, hecompat⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} g g W0.toSchPseudofunctor).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at hecompat
  let eAiso : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W0.toSchPseudofunctor.obj ⟨Z⟩),
      ((δ.app ⟨Z⟩).toFunctor.obj w).fst ≅ w := by
    intro Z w
    exact { hom := (eA.hom.as.app ⟨Z⟩).toNatTrans.app w
            inv := (eA.inv.as.app ⟨Z⟩).toNatTrans.app w
            hom_inv_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
              eA.hom_inv_id
            inv_hom_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
              eA.inv_hom_id }
  let eBiso : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W0.toSchPseudofunctor.obj ⟨Z⟩),
      ((δ.app ⟨Z⟩).toFunctor.obj w).snd ≅ w := by
    intro Z w
    exact { hom := (eB.hom.as.app ⟨Z⟩).toNatTrans.app w
            inv := (eB.inv.as.app ⟨Z⟩).toNatTrans.app w
            hom_inv_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
              eB.hom_inv_id
            inv_hom_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
              eB.inv_hom_id }
  have hcompat_app : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W0.toSchPseudofunctor.obj ⟨Z⟩),
      (g.app ⟨Z⟩).toFunctor.map (eAiso w).hom =
        ((δ.app ⟨Z⟩).toFunctor.obj w).iso.hom ≫
          (g.app ⟨Z⟩).toFunctor.map (eBiso w).hom := by
    intro Z w
    have h := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w) hecompat
    change (g.app ⟨Z⟩).toFunctor.map (eAiso w).hom =
      𝟙 _ ≫ ((δ.app ⟨Z⟩).toFunctor.obj w).iso.hom ≫ 𝟙 _ ≫
        (g.app ⟨Z⟩).toFunctor.map (eBiso w).hom at h
    simpa only [Category.id_comp] using h
  -- The point `(y0, y0', α)` of `W0 ×_W W0` over `T`.
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g g) :=
    pointTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} g g) T ⟨y0, y0', asIso α⟩
  have htiso : ∀ {S : Scheme.{u}} (s : S ⟶ T),
      (((t.app ⟨op S⟩).toFunctor.obj ⟨⟨s⟩⟩).iso).hom =
        (g.naturalityObjIso s.op.toLoc y0).hom ≫
          (W.toSchPseudofunctor.map s.op.toLoc).toFunctor.map α ≫
          (g.naturalityObjIso s.op.toLoc y0').inv := by
    intro S s
    show (TauCeti.Stack.twoFiberProduct.mapIso g g s.op ⟨y0, y0', asIso α⟩).hom = _
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv, asIso_hom]
  -- The representing space of the relative diagonal pullback, and its etale presentation.
  have hgΔ' : IsRepresentableWith (HoldsViaSome @Etale) δ := hgΔ
  obtain ⟨-, -, hR⟩ := (isRepresentableWith_iff δ).mp hgΔ'
  obtain ⟨R, hRbase⟩ := hR T t
  obtain ⟨π, hp0et⟩ := hRbase
  set Z0 : Scheme.{u} := π.U with hZ0def
  set p0 : Z0 ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hp0def
  have hp0map : yoneda.map p0 = π.a ≫ R.toBase := yoneda.map_preimage _
  -- Every geometric point of `T` lifts to `Z0`, via the given geometric lift.
  have key : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ T),
      ∃ l : Spec (.of K) ⟶ Z0, l ≫ p0 = b := by
    intro K _ _ b
    obtain ⟨γ, hγ⟩ := hgeo K b
    haveI : IsIso γ := by
      have := W0.isGroupoid (Spec (.of K))
      infer_instance
    -- The object of the pullback over `Spec K` from `γ`, as a point of `R.space`.
    let cK : Limits.CategoricalPullback (δ.app ⟨op (Spec (.of K))⟩).toFunctor
        (t.app ⟨op (Spec (.of K))⟩).toFunctor :=
      ⟨(W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0', ⟨⟨b⟩⟩,
        CategoricalPullback.mkIso ((eAiso _).trans (asIso γ).symm) (eBiso _) (by
        have h1 : (g.app ⟨op (Spec (.of K))⟩).toFunctor.map
              ((eAiso ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).trans
                (asIso γ).symm).hom ≫
            (((t.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨b⟩⟩).iso).hom =
            ((δ.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).iso.hom ≫
              (g.app ⟨op (Spec (.of K))⟩).toFunctor.map
                (eBiso ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).hom := by
          rw [htiso b, ← hγ, Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.map_comp,
            hcompat_app _]
          calc ((((δ.app ⟨op (Spec (.of K))⟩).toFunctor.obj ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).iso.hom ≫ (g.app ⟨op (Spec (.of K))⟩).toFunctor.map (eBiso ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).hom) ≫ (g.app ⟨op (Spec (.of K))⟩).toFunctor.map (inv γ)) ≫ (g.app ⟨op (Spec (.of K))⟩).toFunctor.map γ
              = ((δ.app ⟨op (Spec (.of K))⟩).toFunctor.obj ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).iso.hom ≫ (g.app ⟨op (Spec (.of K))⟩).toFunctor.map (eBiso ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).hom ≫ (g.app ⟨op (Spec (.of K))⟩).toFunctor.map (inv γ) ≫ (g.app ⟨op (Spec (.of K))⟩).toFunctor.map γ :=
              (Category.assoc _ _ _).trans (Category.assoc _ _ _)
            _ = ((δ.app ⟨op (Spec (.of K))⟩).toFunctor.obj ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).iso.hom ≫ (g.app ⟨op (Spec (.of K))⟩).toFunctor.map (eBiso ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')).hom := by
              rw [← Functor.map_comp, IsIso.inv_hom_id]
              erw [CategoryTheory.Functor.map_id ((g.app ⟨op (Spec (.of K))⟩).toFunctor) _,
                Category.comp_id]
        exact h1)⟩
    set zK : R.space.obj (op (Spec (.of K))) := R.pointOf cK with hzKdef
    have hzK : R.toBase.app (op (Spec (.of K))) zK = b := by
      rw [SpaceRep.toBase_app]
      obtain ⟨e⟩ := (R.pointOf_eq_iff).mp (R.pointOf_objOf (R.pointOf cK)).symm
      exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd).symm
    -- Base change of the atlas along `zK`: an etale surjective scheme over `Spec K`.
    obtain ⟨Z1, snd1, fst1, hpb1⟩ :=
      π.isEtaleAtlas.etale.rep (yonedaEquiv.symm zK)
    have hEt1 : Etale snd1 := π.isEtaleAtlas.etale.2 _ fst1 snd1 hpb1
    have hSurj1 : Surjective snd1 := π.isEtaleAtlas.surjective.2 _ fst1 snd1 hpb1
    haveI := hEt1
    haveI := hSurj1
    obtain ⟨σ, hσ⟩ := (snd1.exists_comp_eq_iff_mem_range (𝟙 (Spec (.of K)))).mpr <|
      Set.mem_range.2 <| Surjective.surj (f := snd1)
        ((𝟙 (Spec (.of K))) (IsLocalRing.closedPoint K))
    refine ⟨σ ≫ yoneda.preimage fst1, ?_⟩
    apply yoneda.map_injective
    calc yoneda.map (σ ≫ yoneda.preimage fst1 ≫ p0)
        = yoneda.map σ ≫ (fst1 ≫ π.a ≫ R.toBase) := by
          rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, hp0map]
      _ = yoneda.map σ ≫ (yoneda.map snd1 ≫ yonedaEquiv.symm zK ≫ R.toBase) := by
          congr 1
          rw [←Category.assoc fst1 π.a R.toBase, hpb1.w, Category.assoc]
      _ = yoneda.map b := by
          have hgb : yonedaEquiv.symm zK ≫ R.toBase = yoneda.map b := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
            simp [hzK]
          rw [hgb, ←yoneda.map_comp, ←yoneda.map_comp, ←Category.assoc, hσ,
            Category.id_comp]
  have hp0surj : Surjective p0 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨l, hl⟩ := key (AlgebraicClosure ↥(T.residueField x))
      (Spec.map (CommRingCat.ofHom (algebraMap ↥(T.residueField x)
        (AlgebraicClosure ↥(T.residueField x)))) ≫ T.fromSpecResidueField x)
    refine ⟨l default, ?_⟩
    have hgoal : (Spec.map (CommRingCat.ofHom (algebraMap ↥(T.residueField x)
        (AlgebraicClosure ↥(T.residueField x)))) ≫ T.fromSpecResidueField x)
        default = x := by
      rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [← Scheme.Hom.comp_apply, hl]
    exact hgoal
  -- The tautological point over `Z0` projects to the desired lift.
  set z0pt : R.space.obj (op Z0) := π.a.app (op Z0) (𝟙 Z0) with hz0def
  set c := R.objOf z0pt with hcdef
  have hd0eq : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op Z0) c.snd = p0 := by
    have h1 : R.toBase.app (op Z0) z0pt = p0 := by
      have h2 : (π.a ≫ R.toBase).app (op Z0) (𝟙 Z0) = p0 := by
        rw [←hp0map]
        simp
      exact h2
    rw [←h1, SpaceRep.toBase_app]
  have hcsnd : c.snd = ⟨⟨p0⟩⟩ := by
    apply ULift.ext
    apply Discrete.ext
    exact hd0eq
  have hciso : ((δ.app ⟨op Z0⟩).toFunctor.obj c.fst) ≅
      ((t.app ⟨op Z0⟩).toFunctor.obj ⟨⟨p0⟩⟩) := by
    have h := c.iso
    rw [hcsnd] at h
    exact h
  have hw : ((δ.app ⟨op Z0⟩).toFunctor.obj c.fst).iso.hom ≫
        (g.app ⟨op Z0⟩).toFunctor.map
          ((Limits.CategoricalPullback.π₂ _ _).mapIso hciso).hom =
      (g.app ⟨op Z0⟩).toFunctor.map
          ((Limits.CategoricalPullback.π₁ _ _).mapIso hciso).hom ≫
        (((t.app ⟨op Z0⟩).toFunctor.obj ⟨⟨p0⟩⟩).iso).hom := hciso.hom.w.symm
  have htiso0 := htiso p0
  have step1 : (g.app ⟨op Z0⟩).toFunctor.map (eAiso c.fst).hom ≫
        (g.app ⟨op Z0⟩).toFunctor.map (eBiso c.fst).inv ≫
        (g.app ⟨op Z0⟩).toFunctor.map
          ((Limits.CategoricalPullback.π₂ _ _).mapIso hciso).hom =
      ((δ.app ⟨op Z0⟩).toFunctor.obj c.fst).iso.hom ≫
        (g.app ⟨op Z0⟩).toFunctor.map
          ((Limits.CategoricalPullback.π₂ _ _).mapIso hciso).hom := by
    calc (g.app ⟨op Z0⟩).toFunctor.map (eAiso c.fst).hom ≫
          (g.app ⟨op Z0⟩).toFunctor.map (eBiso c.fst).inv ≫
          (g.app ⟨op Z0⟩).toFunctor.map
            ((Limits.CategoricalPullback.π₂ _ _).mapIso hciso).hom
        = ((g.app ⟨op Z0⟩).toFunctor.map (eAiso c.fst).hom ≫
            (g.app ⟨op Z0⟩).toFunctor.map (eBiso c.fst).inv) ≫
          (g.app ⟨op Z0⟩).toFunctor.map
            ((Limits.CategoricalPullback.π₂ _ _).mapIso hciso).hom :=
          (Category.assoc _ _ _).symm
      _ = ((δ.app ⟨op Z0⟩).toFunctor.obj c.fst).iso.hom ≫
            (g.app ⟨op Z0⟩).toFunctor.map
              ((Limits.CategoricalPullback.π₂ _ _).mapIso hciso).hom := by
          rw [hcompat_app c.fst,
            Category.assoc ((δ.app ⟨op Z0⟩).toFunctor.obj c.fst).iso.hom _ _,
            ← Functor.map_comp, Iso.hom_inv_id]
          erw [CategoryTheory.Functor.map_id ((g.app ⟨op Z0⟩).toFunctor) _, Category.comp_id]
  refine ⟨Z0, p0, ((Limits.CategoricalPullback.π₁ _ _).mapIso hciso).inv ≫
    (eAiso c.fst).hom ≫ (eBiso c.fst).inv ≫
    ((Limits.CategoricalPullback.π₂ _ _).mapIso hciso).hom, hp0et, hp0surj, ?_⟩
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  erw [step1, hw, htiso0, ←Category.assoc, ←Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id ((g.app ⟨op Z0⟩).toFunctor) _, Category.id_comp]

end HodgeAtoms.Stack
