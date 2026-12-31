module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `a : W ⟶ X` be étale and representable, `t : T ⟶ X` a map from a scheme, and let two
geometric points of `W` and `T` have isomorphic images in `X`. Then some scheme `O`, étale over
`T` at the given point, maps to `W` compatibly with the maps to `X`. -/
theorem exists_etale_chart_through_point
    {X : SchPseudofunctor.{u}} {W T : Scheme.{u}}
    (a : (schemeStack W).toSchPseudofunctor.StrongTrans X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X)
    {K : Type u} [Field K] [IsAlgClosed K]
    (w : Spec (CommRingCat.of K) ⟶ W) (s : Spec (CommRingCat.of K) ⟶ T)
    (h : Nonempty ((a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ W)) from ⟨⟨w⟩⟩) ≅
      (t.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ T)) from ⟨⟨s⟩⟩))) :
    ∃ (O : Scheme.{u}) (p : O ⟶ T) (v : O ⟶ W) (l : Spec (CommRingCat.of K) ⟶ O),
      Etale p ∧ l ≫ p = s ∧
      Nonempty ((t.app ⟨op O⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (O ⟶ T)) from ⟨⟨p⟩⟩) ≅
        (a.app ⟨op O⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (O ⟶ W)) from ⟨⟨v⟩⟩)) := by
  let SK : Scheme.{u} := Spec (CommRingCat.of K)
  obtain ⟨h⟩ := h
  obtain ⟨R, π, hπ⟩ := ha.2.2 T t
  let p : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hp : Etale p := hπ
  have hpmap : yoneda.map p = π.a ≫ R.toBase := yoneda.map_preimage _
  let c : CategoricalPullback (a.app ⟨op SK⟩).toFunctor (t.app ⟨op SK⟩).toFunctor :=
    { fst := ULift.up (Discrete.mk w)
      snd := ULift.up (Discrete.mk s)
      iso := h }
  let x : R.space.obj (op SK) := R.pointOf c
  have hx : R.toBase.app (op SK) x = s := by
    have := R.isEquivalence (op SK)
    have h1 : ULift.up (Discrete.mk x) = (R.equiv (op SK)).inv.obj c :=
      ((Pseudofunctor.ofPresheaf.objEquiv (op SK)).symm_apply_apply _).symm
    let i : (R.equiv (op SK)).obj (ULift.up (Discrete.mk x)) ≅ c :=
      (R.equiv (op SK)).mapIso (eqToIso h1) ≪≫ (R.equiv (op SK)).asEquivalence.counitIso.app c
    change ((R.equiv (op SK)).obj (ULift.up (Discrete.mk x))).snd.down.as = s
    exact Discrete.eq_of_hom i.hom.snd
  let y : yoneda.obj SK ⟶ R.space := yonedaEquiv.symm x
  have hy : y ≫ R.toBase = yoneda.map s := by
    apply yonedaEquiv.injective
    change R.toBase.app (op SK) (y.app (op SK) (𝟙 SK)) = 𝟙 SK ≫ s
    have h2 : y.app (op SK) (𝟙 SK) = x := yonedaEquiv.apply_symm_apply x
    rw [h2, hx, Category.id_comp]
  have hr := π.isEtaleAtlas.relativelyRepresentable
  have : Etale (hr.snd y) := π.isEtaleAtlas.etale_snd y
  obtain ⟨z, hz⟩ := (π.isEtaleAtlas.surjective_snd y).surj (default : SK)
  obtain ⟨m, hm, -⟩ := AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed
    (hr.snd y) (𝟙 SK) z hz
  let l : SK ⟶ π.U := m ≫ hr.fst' y
  have hl : yoneda.map l ≫ π.a = y := by
    dsimp only [l]
    rw [Functor.map_comp, Category.assoc, Functor.map_preimage, hr.w, ← Category.assoc,
      ← Functor.map_comp, hm, yoneda.map_id, Category.id_comp]
  have hls : l ≫ p = s := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hpmap, ← Category.assoc, hl, hy]
  let b : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
  let d := (R.equiv (op π.U)).obj (ULift.up (Discrete.mk b))
  have hd : d.snd = ULift.up (Discrete.mk p) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U)).injective
    have h1 : R.toBase.app (op π.U) b =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U) d.snd := rfl
    have h2 := congrArg (fun u : yoneda.obj π.U ⟶ yoneda.obj T => u.app (op π.U) (𝟙 π.U)) hpmap
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U) d.snd = p
    exact h1.symm.trans (h2.symm.trans (Category.id_comp p))
  exact ⟨π.U, p, d.fst.down.as, l, hp, hls,
    ⟨(t.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hd.symm) ≪≫ d.iso.symm⟩⟩

end HodgeAtoms.Stack
