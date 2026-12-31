module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_fppf_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.equalizer_qc_reduction
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Scheme comparison criterion for quasi-compactness over a representable base

After base change along an fppf cover `v : E ⟶ T`, a presheaf morphism `q : F ⟶ h_T` whose
base change is identified, by a monomorphism with prescribed pointwise range, with the
representable presheaf of a scheme equalizer over `E`, is quasi-compact over `h_T`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Scheme comparison criterion: let `v : E ⟶ T` be fppf, `w : D ⟶ T` quasi-compact, and
`x : E ⟶ P`, `y : D ⟶ P` with `P` a quasi-separated scheme. If `m` is a monomorphism over
`h_E` from the base change of `q : F ⟶ h_T` along `v` to `h_D ×_{h_T} h_E` whose pointwise
image is exactly the pairs `(d, e)` with `d ≫ y = e ≫ x`, then `q` is quasi-compact. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.scheme_comparison_qc"]
theorem schemeComparison_isQuasiCompactHom {E D T P : Scheme.{u}} [QuasiSeparatedSpace P]
    (v : E ⟶ T) (w : D ⟶ T) [QuasiCompact w] (x : E ⟶ P) (y : D ⟶ P)
    (hflat : Flat v) (hsurjective : Surjective v) (hlfp : LocallyOfFinitePresentation v)
    {F : SchemePresheaf.{u}} (q : F ⟶ yoneda.obj T)
    {m : pullback q (yoneda.map v) ⟶ pullback (yoneda.map w) (yoneda.map v)} [Mono m]
    (hmE : m ≫ pullback.snd (yoneda.map w) (yoneda.map v) =
      pullback.snd q (yoneda.map v))
    (hrange : ∀ (U : Scheme.{u})
      (b : (pullback (yoneda.map w) (yoneda.map v)).obj (Opposite.op U)),
      (∃ a : (pullback q (yoneda.map v)).obj (Opposite.op U),
        m.app (Opposite.op U) a = b) ↔
      ((pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b ≫ y =
        (pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b ≫ x)) :
    IsQuasiCompactHom q := by
  -- The scheme equalizer `W` of the two maps `D ×_T E ⟶ P`, and its projection to `E`.
  set G1 : pullback w v ⟶ P := pullback.fst w v ≫ y with hG1
  set G2 : pullback w v ⟶ P := pullback.snd w v ≫ x with hG2
  set W : Scheme.{u} := equalizer G1 G2 with hWdef
  set πE : W ⟶ E := equalizer.ι G1 G2 ≫ pullback.snd w v with hπE
  have hπqc : QuasiCompact πE := by
    haveI : QuasiCompact (equalizer.ι G1 G2) := inferInstance
    haveI : QuasiCompact (pullback.snd w v) := inferInstance
    rw [hπE]
    infer_instance
  have hWh : IsQuasiCompactHom (yoneda.map πE) :=
    (scheme_agreement πE).2.2.2.2.2.2.1.mpr hπqc
  -- Yoneda preserves the pullback `D ×_T E`.
  set eB := PreservesPullback.iso yoneda w v with heB
  have eBfst : eB.hom ≫ pullback.fst (yoneda.map w) (yoneda.map v) =
      yoneda.map (pullback.fst w v) := by
    rw [heB]
    exact PreservesPullback.iso_hom_fst yoneda w v
  have eBsnd : eB.hom ≫ pullback.snd (yoneda.map w) (yoneda.map v) =
      yoneda.map (pullback.snd w v) := by
    rw [heB]
    exact PreservesPullback.iso_hom_snd yoneda w v
  have hinvfst : eB.inv ≫ yoneda.map (pullback.fst w v) =
      pullback.fst (yoneda.map w) (yoneda.map v) := by
    rw [← eBfst, ← Category.assoc, eB.inv_hom_id, Category.id_comp]
  have hinvsnd : eB.inv ≫ yoneda.map (pullback.snd w v) =
      pullback.snd (yoneda.map w) (yoneda.map v) := by
    rw [← eBsnd, ← Category.assoc, eB.inv_hom_id, Category.id_comp]
  -- Transport `m` to a map into `h_{D ×_T E}`.
  set mDW : pullback q (yoneda.map v) ⟶ yoneda.obj (pullback w v) := m ≫ eB.inv with hmDW
  have hmDWfst : mDW ≫ yoneda.map (pullback.fst w v) =
      m ≫ pullback.fst (yoneda.map w) (yoneda.map v) := by
    calc mDW ≫ yoneda.map (pullback.fst w v)
        = m ≫ (eB.inv ≫ yoneda.map (pullback.fst w v)) := by rw [hmDW, Category.assoc]
      _ = m ≫ pullback.fst (yoneda.map w) (yoneda.map v) := by rw [hinvfst]
  have hmDWsnd : mDW ≫ yoneda.map (pullback.snd w v) =
      m ≫ pullback.snd (yoneda.map w) (yoneda.map v) := by
    calc mDW ≫ yoneda.map (pullback.snd w v)
        = m ≫ (eB.inv ≫ yoneda.map (pullback.snd w v)) := by rw [hmDW, Category.assoc]
      _ = m ≫ pullback.snd (yoneda.map w) (yoneda.map v) := by rw [hinvsnd]
  -- The range hypothesis says `m` equalizes the two maps to `h_P`.
  have hm_eq : m ≫ (pullback.fst (yoneda.map w) (yoneda.map v) ≫ yoneda.map y) =
      m ≫ (pullback.snd (yoneda.map w) (yoneda.map v) ≫ yoneda.map x) := by
    ext U a
    have h := (hrange U.unop (m.app U a)).mp ⟨a, rfl⟩
    simpa using h
  have hmDW_eq : mDW ≫ yoneda.map G1 = mDW ≫ yoneda.map G2 := by
    calc mDW ≫ yoneda.map G1
        = (mDW ≫ yoneda.map (pullback.fst w v)) ≫ yoneda.map y := by
          simp [hG1, hmDW, Category.assoc]
      _ = (m ≫ pullback.fst (yoneda.map w) (yoneda.map v)) ≫ yoneda.map y := by
          rw [hmDWfst]
      _ = m ≫ (pullback.fst (yoneda.map w) (yoneda.map v) ≫ yoneda.map y) :=
          Category.assoc _ _ _
      _ = m ≫ (pullback.snd (yoneda.map w) (yoneda.map v) ≫ yoneda.map x) := hm_eq
      _ = (m ≫ pullback.snd (yoneda.map w) (yoneda.map v)) ≫ yoneda.map x :=
          (Category.assoc _ _ _).symm
      _ = (mDW ≫ yoneda.map (pullback.snd w v)) ≫ yoneda.map x := by rw [hmDWsnd]
      _ = mDW ≫ yoneda.map G2 := by simp [hG2, hmDW, Category.assoc]
  -- The lift of `m` through the representable equalizer, using that yoneda preserves
  -- equalizers.
  set eW := PreservesEqualizer.iso yoneda G1 G2 with heW
  set ℓ : pullback q (yoneda.map v) ⟶ yoneda.obj W :=
    equalizer.lift mDW hmDW_eq ≫ eW.inv with hℓ
  have hinvι : eW.inv ≫ yoneda.map (equalizer.ι G1 G2) =
      equalizer.ι (yoneda.map G1) (yoneda.map G2) := by
    rw [heW]
    exact PreservesEqualizer.iso_inv_ι yoneda G1 G2
  have hℓι : ℓ ≫ yoneda.map (equalizer.ι G1 G2) = mDW := by
    rw [hℓ, Category.assoc, hinvι, equalizer.lift_ι]
  have hℓE : ℓ ≫ yoneda.map πE = pullback.snd q (yoneda.map v) := by
    calc ℓ ≫ yoneda.map πE
        = ℓ ≫ (yoneda.map (equalizer.ι G1 G2) ≫ yoneda.map (pullback.snd w v)) := by
          rw [hπE, Functor.map_comp]
      _ = mDW ≫ yoneda.map (pullback.snd w v) := by rw [← Category.assoc, hℓι]
      _ = m ≫ pullback.snd (yoneda.map w) (yoneda.map v) := hmDWsnd
      _ = pullback.snd q (yoneda.map v) := hmE
  have hℓB : ℓ ≫ (yoneda.map (equalizer.ι G1 G2) ≫ eB.hom) = m := by
    rw [← Category.assoc, hℓι, hmDW]
    simp [Category.assoc]
  haveI : Mono ℓ := by
    constructor
    intro Z g₁ g₂ h
    apply (cancel_mono m).mp
    calc g₁ ≫ m = (g₁ ≫ ℓ) ≫ (yoneda.map (equalizer.ι G1 G2) ≫ eB.hom) := by
          rw [← hℓB, ← Category.assoc]
      _ = (g₂ ≫ ℓ) ≫ (yoneda.map (equalizer.ι G1 G2) ≫ eB.hom) := by rw [h]
      _ = g₂ ≫ m := by rw [← hℓB, Category.assoc]
  -- Surjectivity on scheme points, from the range hypothesis.
  have hℓsurj : ∀ (U : Scheme.{u}) (t : (yoneda.obj W).obj (Opposite.op U)),
      ∃ a : (pullback q (yoneda.map v)).obj (Opposite.op U), ℓ.app (Opposite.op U) a = t := by
    intro U t
    have htEq : (t ≫ equalizer.ι G1 G2 ≫ pullback.fst w v) ≫ y =
        (t ≫ equalizer.ι G1 G2 ≫ pullback.snd w v) ≫ x := by
      have h := congrArg (t ≫ ·) (equalizer.condition (f := G1) (g := G2))
      simpa [hG1, hG2, Category.assoc] using h
    set b : (pullback (yoneda.map w) (yoneda.map v)).obj (Opposite.op U) :=
      (yoneda.map (equalizer.ι G1 G2) ≫ eB.hom).app (Opposite.op U) t with hb
    have hfstb : (pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b =
        t ≫ equalizer.ι G1 G2 ≫ pullback.fst w v := by
      have h2 := NatTrans.congr_app eBfst (Opposite.op U)
      have h3 := ConcreteCategory.congr_hom h2 ((yoneda.map (equalizer.ι G1 G2)).app (Opposite.op U) t)
      simpa [hb, Category.assoc] using h3
    have hsndb : (pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b =
        t ≫ equalizer.ι G1 G2 ≫ pullback.snd w v := by
      have h2 := NatTrans.congr_app eBsnd (Opposite.op U)
      have h3 := ConcreteCategory.congr_hom h2 ((yoneda.map (equalizer.ι G1 G2)).app (Opposite.op U) t)
      simpa [hb, Category.assoc] using h3
    obtain ⟨a, ha⟩ := (hrange U b).mpr (by rw [hfstb, hsndb]; exact htEq)
    refine ⟨a, ?_⟩
    have hinj : Function.Injective
        ((yoneda.map (equalizer.ι G1 G2) ≫ eB.hom).app (Opposite.op U)) := by
      haveI : Mono (yoneda.map (equalizer.ι G1 G2) ≫ eB.hom) := by infer_instance
      have hm := (NatTrans.mono_iff_mono_app (yoneda.map (equalizer.ι G1 G2) ≫ eB.hom)).mp
        inferInstance (Opposite.op U)
      exact (mono_iff_injective ((yoneda.map (equalizer.ι G1 G2) ≫ eB.hom).app
        (Opposite.op U))).mp hm
    apply hinj
    show ((yoneda.map (equalizer.ι G1 G2) ≫ eB.hom).app (Opposite.op U)
      (ℓ.app (Opposite.op U) a)) = b
    simpa [← hℓB] using ha
  have hℓbij : ∀ X : Scheme.{u}ᵒᵖ, Function.Bijective (ℓ.app X) := by
    intro X
    constructor
    · have hm := (NatTrans.mono_iff_mono_app ℓ).mp inferInstance X
      exact (mono_iff_injective _).mp hm
    · intro t
      exact hℓsurj X.unop t
  haveI : ∀ X, IsIso (ℓ.app X) := fun X => by
    haveI : Mono (ℓ.app X) := (NatTrans.mono_iff_mono_app ℓ).mp inferInstance X
    haveI : Epi (ℓ.app X) := (epi_iff_surjective _).mpr (hℓbij X).2
    exact isIso_of_mono_of_epi (ℓ.app X)
  set eℓ := NatIso.ofComponents (fun X => asIso (ℓ.app X)) (by
    intro X Y f
    simp [ℓ.naturality]) with heℓ
  have heℓhom : eℓ.hom = ℓ := by
    ext X a
    simp [heℓ]
  haveI : IsIso ℓ := by
    rw [← heℓhom]
    infer_instance
  -- Transfer quasi-compactness to the base change of `q` along `v`, then descend.
  have hbase : IsQuasiCompactHom (pullback.snd q (yoneda.map v)) := by
    intro V hV s
    have eD := asIso (pullback.map (pullback.snd q (yoneda.map v)) (yoneda.map s)
      (yoneda.map πE) (yoneda.map s) ℓ (𝟙 _) (𝟙 _) (by simpa using hℓE.symm) (by simp))
    haveI : CompactSpace (Points (pullback (yoneda.map πE) (yoneda.map s))) := hWh V hV s
    exact @Homeomorph.compactSpace _ _ _ _ _
      (pointsMap_isHomeomorph eD.inv).homeomorph
  exact (qcqs_fppf_descent q v hflat hsurjective hlfp).1 hbase

end HodgeAtoms.Stack
