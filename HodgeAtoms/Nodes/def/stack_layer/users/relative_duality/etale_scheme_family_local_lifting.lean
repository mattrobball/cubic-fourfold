module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- An étale family of schemes over an algebraic space, jointly surjective on points, lifts
every test-scheme section locally in the fppf topology. -/
@[blueprint "etale_scheme_family_local_lifting"]
theorem etaleSchemeFamily_localLifting {ι : Type v} {W : AlgSpace.{u}}
    (Q : ι → AlgSpace.{u}) (g : ∀ i, Q i ⟶ W)
    (hQ : ∀ i, (Q i).obj.IsRepresentable)
    (hg : ∀ i, IsEtaleSpaceHom (g i))
    (hsurj : ∀ x : Points W.obj, ∃ (i : ι) (y : Points (Q i).obj),
      Points.map (g i).hom y = x)
    (T : Scheme.{u}) (w : W.obj.obj (op T)) :
    (⨆ i, Presheaf.imageSieve (g i).hom w) ∈ Scheme.fppfTopology T := by
  classical
  let _ := hQ
  let wHom : yoneda.obj T ⟶ W.obj := yonedaEquiv.symm w
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace W).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom wHom
  have hrep : ∀ i : ι,
      ∃ (R : SpaceRep (show TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (ofAlgSpace (Q i)) (ofAlgSpace W) from
            HodgeAtoms.Stack.ofPresheafHom (g i).hom) t)
        (π : EtalePresentation R.space),
        Etale (yoneda.preimage (π.a ≫ R.toBase)) := by
    intro i
    obtain ⟨R, π, hπ⟩ := ((isEtaleSpaceHom_iff _).1 (hg i)).2.2 T t
    exact ⟨R, π, hπ⟩
  let R (i : ι) := (hrep i).choose
  let π (i : ι) := (hrep i).choose_spec.choose
  have het (i : ι) : Etale (yoneda.preimage ((π i).a ≫ (R i).toBase)) :=
    (hrep i).choose_spec.choose_spec
  let U (i : ι) : Scheme.{u} := (π i).U
  let p (i : ι) : U i ⟶ T := yoneda.preimage ((π i).a ≫ (R i).toBase)
  have hp_mem : ∀ i : ι, Presheaf.imageSieve (g i).hom w (p i) := by
    intro i
    let s : (R i).space.obj (op (U i)) := (π i).a.app (op (U i)) (𝟙 (U i))
    let obj := ((R i).equiv (op (U i))).obj
      (show ULift.{u + 1} (Discrete ((R i).space.obj (op (U i)))) from ⟨⟨s⟩⟩)
    refine ⟨pt (Q i).obj obj.fst, ?_⟩
    have hsnd : pt (yoneda.obj T) obj.snd = p i := by
      have h1 : (R i).toBase.app (op (U i)) s = pt (yoneda.obj T) obj.snd := rfl
      have h2 : ((π i).a ≫ (R i).toBase).app (op (U i)) (𝟙 (U i)) = p i := by
        have hmp : yoneda.map (p i) = (π i).a ≫ (R i).toBase := yoneda.map_preimage _
        rw [← hmp]
        exact Category.id_comp (p i)
      exact h1.symm.trans h2
    have hiso : (g i).hom.app (op (U i)) (pt (Q i).obj obj.fst) =
        wHom.app (op (U i)) (pt (yoneda.obj T) obj.snd) := by
      exact hom_eq W.obj obj.iso.hom
    rw [hiso, hsnd]
    simp [wHom, yonedaEquiv]
  have fieldPoints : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have commonExtension : ∀ (a b : FieldPoint W.obj),
      (Points.mk a : Points W.obj) = Points.mk b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (j₁ : L ⟶ a.S) (j₂ : L ⟶ b.S),
        W.obj.map j₁.op a.x = W.obj.map j₂.op b.x := by
    intro a b h
    have he := Points.eqvGen_of_mk_eq h
    clear h
    induction he with
    | rel a b h => exact h
    | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, rfl⟩
    | symm a b _ ih =>
      obtain ⟨L, hL, j₁, j₂, hj⟩ := ih
      exact ⟨L, hL, j₂, j₁, hj.symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨L, hL, j₁, j₂, hj⟩ := ih₁
      obtain ⟨M, hM, k₁, k₂, hk⟩ := ih₂
      obtain ⟨xL⟩ := (fieldPoints hL).2
      obtain ⟨xM⟩ := (fieldPoints hM).2
      obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := j₂) (g := k₁) xL xM ((fieldPoints b.isSpecOfField).1.elim _ _)
      let P : Scheme.{u} := Limits.pullback j₂ k₁
      let pr₁ : P ⟶ L := Limits.pullback.fst j₂ k₁
      let pr₂ : P ⟶ M := Limits.pullback.snd j₂ k₁
      have hpr : pr₁ ≫ j₂ = pr₂ ≫ k₁ := Limits.pullback.condition
      let n : Spec (P.residueField z) ⟶ P := P.fromSpecResidueField z
      refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        n ≫ pr₁ ≫ j₁, n ≫ pr₂ ≫ k₂, ?_⟩
      calc W.obj.map (n ≫ pr₁ ≫ j₁).op a.x
          = W.obj.map (n ≫ pr₁).op (W.obj.map j₁.op a.x) := by
            simp only [op_comp, Functor.map_comp, types_comp_apply]
        _ = W.obj.map (n ≫ pr₁).op (W.obj.map j₂.op b.x) := congrArg _ hj
        _ = W.obj.map (n ≫ pr₁ ≫ j₂).op b.x := by
            simp only [op_comp, Functor.map_comp, types_comp_apply]
        _ = W.obj.map (n ≫ pr₂ ≫ k₁).op b.x := by rw [hpr]
        _ = W.obj.map (n ≫ pr₂).op (W.obj.map k₁.op b.x) := by
            simp only [op_comp, Functor.map_comp, types_comp_apply]
        _ = W.obj.map (n ≫ pr₂).op (W.obj.map k₂.op c.x) := congrArg _ hk
        _ = W.obj.map (n ≫ pr₂ ≫ k₂).op c.x := by
            simp only [op_comp, Functor.map_comp, types_comp_apply]
  have hjoint : ∀ x : T, ∃ (i : ι) (u : U i), p i u = x := by
    intro x
    let fx : Spec (T.residueField x) ⟶ T := T.fromSpecResidueField x
    let aT : FieldPoint W.obj :=
      ⟨Spec (T.residueField x), ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        wHom.app (op _) fx⟩
    obtain ⟨i, y, hy⟩ := hsurj (Points.mk aT)
    obtain ⟨b, rfl⟩ := Points.exists_rep y
    obtain ⟨L, hL, j₁, j₂, hj⟩ := commonExtension
      ⟨b.S, b.isSpecOfField, (g i).hom.app _ b.x⟩ aT (by simpa only [Points.map_mk] using hy)
    let qL : (Q i).obj.obj (op L) := (Q i).obj.map j₁.op b.x
    let fL : L ⟶ T := j₂ ≫ fx
    have hEq : (g i).hom.app (op L) qL = wHom.app (op L) fL := by
      calc (g i).hom.app (op L) qL
          = W.obj.map j₁.op ((g i).hom.app (op b.S) b.x) := by
            simp [qL]
        _ = W.obj.map j₂.op (wHom.app (op _) fx) := hj
        _ = wHom.app (op L) fL := by
            simpa [fL] using (wHom.naturality_apply j₂.op fx).symm
    let c : Limits.CategoricalPullback
        (((HodgeAtoms.Stack.ofPresheafHom (g i).hom).app ⟨op L⟩).toFunctor)
        ((t.app ⟨op L⟩).toFunctor) :=
      { fst := ⟨⟨qL⟩⟩
        snd := ⟨⟨fL⟩⟩
        iso := eqToIso (by
          change (ULift.up (Discrete.mk ((g i).hom.app (op L) qL))) =
            ULift.up (Discrete.mk (wHom.app (op L) fL))
          rw [hEq]) }
    have : ((R i).equiv (op L)).IsEquivalence := (R i).isEquivalence (op L)
    let r₀ := ((R i).equiv (op L)).objPreimage c
    let e : ((R i).equiv (op L)).obj r₀ ≅ c := ((R i).equiv (op L)).objObjPreimageIso c
    let rL : (R i).space.obj (op L) := pt (R i).space r₀
    have hrL : (R i).toBase.app (op L) rL = fL := by
      have h1 : (R i).toBase.app (op L) rL =
          pt (yoneda.obj T) (((R i).equiv (op L)).obj r₀).snd := by
        change (R i).toBase.app (op L) (pt (R i).space r₀) = _
        generalize r₀ = r
        rcases r with ⟨⟨r⟩⟩
        rfl
      have h2 : pt (yoneda.obj T) (((R i).equiv (op L)).obj r₀).snd = fL :=
        hom_eq (yoneda.obj T) e.hom.snd
      exact h1.trans h2
    let rLHom : yoneda.obj L ⟶ (R i).space := yonedaEquiv.symm rL
    have hrLHom : rLHom ≫ (R i).toBase = yoneda.map fL := by
      apply yonedaEquiv.injective
      dsimp only [rLHom]
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
      exact hrL
    let rep := (π i).isEtaleAtlas.relativelyRepresentable
    have hsnd : Surjective (rep.snd rLHom) := (π i).isEtaleAtlas.surjective_snd rLHom
    obtain ⟨l⟩ := (fieldPoints hL).2
    obtain ⟨z, hz⟩ := hsnd.surj l
    refine ⟨i, rep.fst' rLHom z, ?_⟩
    have hsq : rep.fst' rLHom ≫ p i = rep.snd rLHom ≫ fL := by
      apply yoneda.map_injective
      calc yoneda.map (rep.fst' rLHom ≫ p i)
          = yoneda.map (rep.fst' rLHom) ≫ yoneda.map (p i) := Functor.map_comp _ _ _
        _ = yoneda.map (rep.fst' rLHom) ≫ ((π i).a ≫ (R i).toBase) :=
            congrArg (yoneda.map (rep.fst' rLHom) ≫ ·) (yoneda.map_preimage ((π i).a ≫ (R i).toBase))
        _ = (yoneda.map (rep.fst' rLHom) ≫ (π i).a) ≫ (R i).toBase := by
            rw [Category.assoc]
        _ = (yoneda.map (rep.snd rLHom) ≫ rLHom) ≫ (R i).toBase := by
            rw [rep.map_fst' rLHom, rep.w rLHom]
        _ = yoneda.map (rep.snd rLHom) ≫ (rLHom ≫ (R i).toBase) := by
            rw [Category.assoc]
        _ = yoneda.map (rep.snd rLHom) ≫ yoneda.map fL := by
            rw [hrLHom]
        _ = yoneda.map (rep.snd rLHom ≫ fL) := (Functor.map_comp _ _ _).symm
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, hz]
    exact Scheme.fromSpecResidueField_apply x (j₂ l)
  -- Build an fppf covering presieve from `{p i}` and conclude.
  let Rpre : Presieve T := Presieve.ofArrows U p
  have hRpre : Rpre ∈ Scheme.fppfPrecoverage T := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => ?_⟩
    · obtain ⟨i, u, hu⟩ := hjoint x
      exact ⟨i, u, hu⟩
    · have : Etale (p i) := het i
      exact ⟨inferInstance, inferInstance⟩
  refine Scheme.fppfTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck hRpre)
  rw [Sieve.generate_le_iff]
  rintro Y f ⟨i⟩
  exact le_iSup (fun j => Presheaf.imageSieve (g j).hom w) i _ (hp_mem i)

end HodgeAtoms.Stack
