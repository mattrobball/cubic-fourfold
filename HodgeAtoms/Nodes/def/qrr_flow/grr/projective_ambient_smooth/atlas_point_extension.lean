module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Smooth.NilpotentLifting
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso

/-! # Extending a lift to a smooth atlas over a nilpotent thickening -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `Spec A ⟶ Spec A'` be a nilpotent thickening, where `A` is itself a nilpotent thickening of
an algebraically closed field. If an object over `Spec A'` comes over `Spec A` from a point of a
smooth atlas, then that point extends to `Spec A'` and the object comes from the extension. -/
theorem exists_atlasPoint_extension {F : SchPseudofunctor.{u}} {U : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans F)
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (K : Type u) [Field K] [IsAlgClosed K] {A' A : CommRingCat.{u}}
    (φ : A' ⟶ A) (hφ : Function.Surjective φ.hom) (hnφ : IsNilpotent (RingHom.ker φ.hom))
    (ρ : A ⟶ CommRingCat.of K) (hρ : Function.Surjective ρ.hom)
    (hnρ : IsNilpotent (RingHom.ker ρ.hom))
    (c : F.obj ⟨op (Spec A')⟩) (v : Spec A ⟶ U)
    (e : (p.app ⟨op (Spec A)⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec A ⟶ U)) from ⟨⟨v⟩⟩) ≅
      (F.map (Spec.map φ).op.toLoc).toFunctor.obj c) :
    ∃ v' : Spec A' ⟶ U, Spec.map φ ≫ v' = v ∧
      Nonempty ((p.app ⟨op (Spec A')⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec A' ⟶ U)) from ⟨⟨v'⟩⟩) ≅ c) := by
  classical
  obtain ⟨R, hR⟩ := hsm.2.2 _ (pointTrans F (Spec A') c)
  obtain ⟨π, hr⟩ : ∃ π : EtalePresentation R.space,
      Smooth (yoneda.preimage (π.a ≫ R.toBase)) := hR
  let r : π.U ⟶ Spec A' := yoneda.preimage (π.a ≫ R.toBase)
  have hrs : Smooth r := hr
  have : Smooth r := hrs
  -- Step 2: the triple `(v, Spec.map φ, e)` is a point `x` of `R.space` over `Spec A`.
  let yA : CategoricalPullback (p.app ⟨op (Spec A)⟩).toFunctor
      ((pointTrans F (Spec A') c).app ⟨op (Spec A)⟩).toFunctor :=
    ⟨(show ULift.{u + 1} (Discrete (Spec A ⟶ U)) from ⟨⟨v⟩⟩),
      (show ULift.{u + 1} (Discrete (Spec A ⟶ Spec A')) from ⟨⟨Spec.map φ⟩⟩), e⟩
  let x : R.space.obj (op (Spec A)) := R.pointOf yA
  obtain ⟨iA⟩ := R.objOf_pointOf_iso yA
  have : CategoryTheory.IsDiscrete
      ↑((schemeStack U).toSchPseudofunctor.obj ⟨op (Spec A)⟩) :=
    inferInstanceAs (CategoryTheory.IsDiscrete
      (ULift.{u + 1} (CategoryTheory.Discrete (Spec A ⟶ U))))
  have : CategoryTheory.IsDiscrete
      ↑((schemeStack (Spec A')).toSchPseudofunctor.obj ⟨op (Spec A)⟩) :=
    inferInstanceAs (CategoryTheory.IsDiscrete
      (ULift.{u + 1} (CategoryTheory.Discrete (Spec A ⟶ Spec A'))))
  have hfstA : (R.objOf x).fst =
      (show ULift.{u + 1} (Discrete (Spec A ⟶ U)) from ⟨⟨v⟩⟩) :=
    IsDiscrete.eq_of_hom iA.hom.fst
  have hsndA : (R.objOf x).snd =
      (show ULift.{u + 1} (Discrete (Spec A ⟶ Spec A')) from ⟨⟨Spec.map φ⟩⟩) :=
    IsDiscrete.eq_of_hom iA.hom.snd
  have hbaseA : R.toBase.app (op (Spec A)) x = Spec.map φ := by
    rw [R.toBase_app, hsndA]
    rfl
  let ξ : yoneda.obj (Spec A) ⟶ R.space := yonedaEquiv.symm x
  have hξeq : yonedaEquiv ξ = x := Equiv.apply_symm_apply _ _
  have hξid : ξ.app (op (Spec A)) (𝟙 (Spec A)) = x := by
    rw [← yonedaEquiv_apply]; exact hξeq
  have hξbase : ξ ≫ R.toBase = yoneda.map (Spec.map φ) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hξeq]
    exact hbaseA
  -- Step 3: lift `x` to a map `lU : Spec A ⟶ π.U` over `Spec.map φ`.
  let hf := π.isEtaleAtlas.relativelyRepresentable
  let W := hf.pullback ξ
  let q : W ⟶ Spec A := hf.snd ξ
  let uW : W ⟶ π.U := hf.fst' ξ
  have hqet : Etale q := π.isEtaleAtlas.etale_snd ξ
  have hqsurj : Surjective q := π.isEtaleAtlas.surjective_snd ξ
  have : Etale q := hqet
  have : Surjective q := hqsurj
  have : Smooth q := inferInstance
  have hw : yoneda.map uW ≫ π.a = yoneda.map q ≫ ξ := by
    have h := hf.w ξ
    rwa [← hf.map_fst'] at h
  let P := pullback q (Spec.map ρ)
  let z : P ⟶ Spec (CommRingCat.of K) := pullback.snd q (Spec.map ρ)
  have hz : Surjective z := inferInstance
  have hzLFT : LocallyOfFiniteType z := inferInstance
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace z
  obtain ⟨v0, -⟩ := hz.surj (IsLocalRing.closedPoint K)
  obtain ⟨w, -, hwclosed⟩ := nonempty_inter_closedPoints (X := P) (Z := Set.univ)
    ⟨v0, trivial⟩ isClosed_univ.isLocallyClosed
  let k : Spec (CommRingCat.of K) ⟶ P := pointOfClosedPoint z w hwclosed
  have hk : k ≫ z = 𝟙 _ := pointOfClosedPoint_comp z w hwclosed
  let l0 : Spec (CommRingCat.of K) ⟶ W := k ≫ pullback.fst q (Spec.map ρ)
  have hl0 : l0 ≫ q = Spec.map ρ ≫ 𝟙 _ := by
    dsimp only [l0]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hk, Category.id_comp,
      Category.comp_id]
  obtain ⟨l, hlq, -⟩ := Stacks.Smooth.exists_lift_of_surjective q ρ hρ hnρ l0 (𝟙 _) hl0
  let lU : Spec A ⟶ π.U := l ≫ uW
  have hlUapp : π.a.app (op (Spec A)) lU = x := by
    have h2 := congrArg (fun φ' : yoneda.obj W ⟶ R.space =>
      φ'.app (op (Spec A)) l) hw
    calc π.a.app (op (Spec A)) lU = (yoneda.map q ≫ ξ).app (op (Spec A)) l := h2
      _ = ξ.app (op (Spec A)) (𝟙 (Spec A)) := by
            show ξ.app (op (Spec A)) (l ≫ q) = ξ.app (op (Spec A)) (𝟙 (Spec A))
            rw [hlq]
      _ = x := hξid
  have hlUr : lU ≫ r = Spec.map φ := by
    have h1 : yoneda.map r = π.a ≫ R.toBase := yoneda.map_preimage _
    have h2 : yoneda.map lU ≫ π.a = ξ := by
      calc yoneda.map lU ≫ π.a = yoneda.map l ≫ (yoneda.map uW ≫ π.a) := by
            simp [lU, Functor.map_comp, Category.assoc]
        _ = yoneda.map l ≫ (yoneda.map q ≫ ξ) := by rw [hw]
        _ = ξ := by simp [← Category.assoc, ← Functor.map_comp, hlq]
    have h3 : yoneda.map (lU ≫ r) = yoneda.map (Spec.map φ) := by
      simp only [Functor.map_comp, h1, ← Category.assoc, h2, hξbase]
    exact yoneda.map_injective h3
  -- Step 4: extend `lU` to `s : Spec A' ⟶ π.U` along the nilpotent thickening `Spec.map φ`.
  obtain ⟨s, hsr, hφs⟩ := Stacks.Smooth.exists_lift_of_surjective r φ hφ hnφ lU (𝟙 _)
    (by rw [hlUr, Category.comp_id])
  -- Step 5: read `v'` and the isomorphism off `R.objOf` at `π.a.app _ s`.
  let x' : R.space.obj (op (Spec A')) := π.a.app (op (Spec A')) s
  have hx' : R.toBase.app (op (Spec A')) x' = 𝟙 _ := by
    have h1 : yoneda.map r = π.a ≫ R.toBase := yoneda.map_preimage _
    have h2 := congrArg (fun φ' : yoneda.obj π.U ⟶ yoneda.obj (Spec A') =>
      φ'.app (op (Spec A')) s) h1
    exact h2.symm.trans hsr
  obtain ⟨c', hc'⟩ : ∃ c', R.objOf x' = c' := ⟨_, rfl⟩
  have hsnd' := R.toBase_app (op (Spec A')) x'
  rw [hx'] at hsnd'
  rw [hc'] at hsnd'
  obtain ⟨⟨⟨v'⟩⟩, ⟨⟨s₀⟩⟩, e'⟩ := c'
  have hs0 : (𝟙 (Spec A') : Spec A' ⟶ Spec A') = s₀ := hsnd'
  subst hs0
  have hiso' : Nonempty ((p.app ⟨op (Spec A')⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec A' ⟶ U)) from ⟨⟨v'⟩⟩) ≅ c) :=
    ⟨e' ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨op (Spec A')⟩)).app c⟩
  refine ⟨v', ?_, hiso'⟩
  -- Naturality of `R.objOf` along `Spec.map φ` identifies the first components.
  have hrestrict : R.space.map (Spec.map φ).op x' = x := by
    have hnat := CategoryTheory.congr_fun (π.a.naturality (Spec.map φ).op) s
    change π.a.app (op (Spec A)) (Spec.map φ ≫ s) =
      R.space.map (Spec.map φ).op x' at hnat
    rw [hφs] at hnat
    exact hnat.symm.trans hlUapp
  have hisoNat0 := (R.naturality (Spec.map φ).op).app
    (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec A')))) from ⟨⟨x'⟩⟩)
  have hL : R.objOf (R.space.map (Spec.map φ).op x') =
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map
        (Spec.map φ).op.toLoc).toFunctor ⋙ R.equiv (op (Spec A))).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec A')))) from ⟨⟨x'⟩⟩) := rfl
  have hR : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p
        (pointTrans F (Spec A') c) (Spec.map φ).op).obj (R.objOf x') =
      ((R.equiv (op (Spec A')) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p
        (pointTrans F (Spec A') c) (Spec.map φ).op).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op (Spec A')))) from ⟨⟨x'⟩⟩)) := rfl
  have hisoNat : R.objOf (R.space.map (Spec.map φ).op x') ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p
        (pointTrans F (Spec A') c) (Spec.map φ).op).obj (R.objOf x') :=
    eqToIso hL ≪≫ hisoNat0 ≪≫ eqToIso hR.symm
  rw [hrestrict] at hisoNat
  have hfstNat : (R.objOf x).fst =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p
        (pointTrans F (Spec A') c) (Spec.map φ).op).obj (R.objOf x')).fst :=
    IsDiscrete.eq_of_hom hisoNat.hom.fst
  rw [hfstA, hc'] at hfstNat
  have hveq : v = Spec.map φ ≫ v' := by
    have h := hfstNat
    change (show ULift.{u + 1} (Discrete (Spec A ⟶ U)) from ⟨⟨v⟩⟩) =
      (show ULift.{u + 1} (Discrete (Spec A ⟶ U)) from ⟨⟨Spec.map φ ≫ v'⟩⟩) at h
    exact congrArg (fun w : ULift.{u + 1} (Discrete (Spec A ⟶ U)) => w.down.as) h
  exact hveq.symm

end HodgeAtoms.Stack
