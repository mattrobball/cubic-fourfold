module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import Oka.Algebra.Category.ModuleCat.Sheaf.Free

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr)
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The closed immersion `Spec (A ⧸ I) ⟶ Spec A` cut out by a weakly regular sequence `r : Fin c → A`
is a regular closed immersion. -/
theorem quotientSpec_isRegularClosedImmersion
    (A : CommRingCat.{u}) {c : ℕ} (r : Fin c → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) :
    IsRegularClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) := by
  let I : Ideal A := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let φ : A →+* A ⧸ I := Ideal.Quotient.mk I
  let q : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec A := Spec.map (CommRingCat.ofHom φ)
  have hclosed : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ) Ideal.Quotient.mk_surjective
  refine ⟨hclosed, fun z => ?_⟩
  let U : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top (Spec A)⟩
  refine ⟨U, trivial, ?_⟩
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have hsub : Subsingleton (A ⧸ I) := by
      rw [htop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    have h1 : (1 : A ⧸ I) = 0 := Subsingleton.elim _ _
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal (by rw [h1]; exact zero_mem _) isUnit_one)
  have hofList : Ideal.ofList (List.ofFn r) = I :=
    (koszulSequenceIdeal_eq_functionalRange (A := A) r).symm
  have hregFull : RingTheory.Sequence.IsRegular A (List.ofFn r) := by
    refine ⟨hreg, ?_⟩
    rw [hofList, smul_eq_mul, Ideal.mul_top]
    exact hI_ne_top.symm
  let e0 : A ≃+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  refine ⟨(List.ofFn r).map e0.toRingHom, ?_, ?_⟩
  · exact (e0.toAddEquiv.isRegular_congr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun a _ x ↦ map_mul e0 a x))).mp
      hregFull
  · have hmap : Ideal.ofList ((List.ofFn r).map e0.toRingHom) =
        Ideal.map e0.toRingHom (Ideal.ofList (List.ofFn r)) :=
      (Ideal.map_ofList e0.toRingHom (List.ofFn r)).symm
    refine hmap.trans ?_
    rw [hofList, Scheme.ker_of_isAffine q, Scheme.IdealSheafData.ofIdealTop_ideal]
    have hker : RingHom.ker q.appTop.hom = Ideal.comap (Scheme.ΓSpecIso A).hom.hom I := by
      ext x
      simp only [RingHom.mem_ker, Ideal.mem_comap]
      have hnat : q.appTop =
          (Scheme.ΓSpecIso A).hom ≫ CommRingCat.ofHom φ ≫
            (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).inv := by
        rw [← Iso.inv_comp_eq, ← Scheme.ΓSpecIso_inv_naturality]
      rw [hnat]
      have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).inv.hom :=
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).inv).1
      change (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).inv.hom
        (φ ((Scheme.ΓSpecIso A).hom.hom x)) = 0 ↔ _
      rw [map_eq_zero_iff _ hinj]
      exact Ideal.Quotient.eq_zero_iff_mem
    change Ideal.map e0.toRingHom I =
      Ideal.map (((Spec A).presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_rfl)).op).hom)
        (RingHom.ker q.appTop.hom)
    have hmap_id : (Spec A).presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_rfl)).op = 𝟙 _ :=
      (Spec A).presheaf.map_id _
    rw [hmap_id, CommRingCat.hom_id, Ideal.map_id, hker]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective e0.toRingHom e0.surjective).mp hx
      rw [Ideal.mem_comap]
      have hinv : (Scheme.ΓSpecIso A).hom.hom (e0 y) = y := by
        change ((Scheme.ΓSpecIso A).inv ≫ (Scheme.ΓSpecIso A).hom) y = y
        simp
      change (Scheme.ΓSpecIso A).hom.hom (e0 y) ∈ I
      rwa [hinv]
    · intro hx
      rw [Ideal.mem_comap] at hx
      have hinv : e0 ((Scheme.ΓSpecIso A).hom.hom x) = x := by
        change ((Scheme.ΓSpecIso A).hom ≫ (Scheme.ΓSpecIso A).inv) x = x
        simp
      rw [← hinv]
      exact Ideal.mem_map_of_mem e0.toRingHom hx

/-- Canonical isomorphism `(pullback k).obj i.conormal.obj ≅ q.conormal.obj` for a Cartesian square
pulling back a closed immersion `i` along an open immersion `a`. -/
noncomputable def restrictedConormalIso
    {C P Y X : Scheme.{u}} {i : C ⟶ P} [IsClosedImmersion i]
    {q : Y ⟶ X} [IsClosedImmersion q] {a : X ⟶ P} [IsOpenImmersion a] {k : Y ⟶ C}
    (sq : IsPullback k q i a) :
    (pullback k).obj i.conormal.obj ≅ q.conormal.obj :=
  haveI : IsIso (i.ker.pullbackSheafHom a) :=
    Scheme.IdealSheafData.isIso_pullbackSheafHom_of_flat i.ker a
  (pullback k).mapIso i.conormalObjIsoPullbackKer ≪≫
    (pullbackComp k i).app i.ker.sheaf ≪≫
    (pullbackCongr sq.w).app i.ker.sheaf ≪≫
    ((pullbackComp q a).app i.ker.sheaf).symm ≪≫
    (pullback q).mapIso
      (asIso (i.ker.pullbackSheafHom a) ≪≫
        eqToIso (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq.flip).symm)) ≪≫
    q.conormalObjIsoPullbackKer.symm

/-- Unfolding formula for `restrictedConormalIso`. -/
theorem restrictedConormalIso_eq
    {C P Y X : Scheme.{u}} {i : C ⟶ P} [IsClosedImmersion i]
    {q : Y ⟶ X} [IsClosedImmersion q] {a : X ⟶ P} [IsOpenImmersion a] {k : Y ⟶ C}
    (sq : IsPullback k q i a) :
    haveI : IsIso (i.ker.pullbackSheafHom a) :=
      Scheme.IdealSheafData.isIso_pullbackSheafHom_of_flat i.ker a
    restrictedConormalIso sq =
      (pullback k).mapIso i.conormalObjIsoPullbackKer ≪≫
        (pullbackComp k i).app i.ker.sheaf ≪≫
        (pullbackCongr sq.w).app i.ker.sheaf ≪≫
        ((pullbackComp q a).app i.ker.sheaf).symm ≪≫
        (pullback q).mapIso
          (asIso (i.ker.pullbackSheafHom a) ≪≫
            eqToIso (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq.flip).symm)) ≪≫
        q.conormalObjIsoPullbackKer.symm := by
  rfl

/-- Pulling back a closed immersion along an open immersion preserves the local freeness rank of
its conormal sheaf. -/
theorem restrictedConormalRank
    {C P Y X : Scheme.{u}} {c : ℕ} {i : C ⟶ P} [IsClosedImmersion i]
    {q : Y ⟶ X} [IsClosedImmersion q] {a : X ⟶ P} [IsOpenImmersion a] {k : Y ⟶ C}
    (sq : IsPullback k q i a)
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U)) :
    ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        q.conormal.obj.over U) := by
  let eCon := restrictedConormalIso sq
  intro y
  obtain ⟨U₀, hky, ⟨eU₀⟩⟩ := rank (k y)
  let U : Y.Opens := k ⁻¹ᵁ U₀
  refine ⟨U, hky, ?_⟩
  let eR₀ : (Scheme.Modules.restrictFunctor U₀.ι).obj i.conormal.obj ≅
      SheafOfModules.free (ULift.{u} (Fin c)) :=
    Scheme.Modules.restrictIsoFreeOfOverIsoFree i.conormal.obj U₀ eU₀.symm
  let kU : U.toScheme ⟶ U₀.toScheme := k.resLE U₀ U le_rfl
  have hkU : kU ≫ U₀.ι = U.ι ≫ k := Scheme.Hom.resLE_comp_ι k le_rfl
  let eR : (Scheme.Modules.restrictFunctor U.ι).obj q.conormal.obj ≅
      SheafOfModules.free (ULift.{u} (Fin c)) :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app q.conormal.obj ≪≫
      (pullback U.ι).mapIso eCon.symm ≪≫
      (pullbackComp U.ι k).app i.conormal.obj ≪≫
      (pullbackCongr hkU.symm).app i.conormal.obj ≪≫
      ((pullbackComp kU U₀.ι).app i.conormal.obj).symm ≪≫
      (pullback kU).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback U₀.ι).app i.conormal.obj).symm ≪≫ eR₀) ≪≫
      SheafOfModules.pullbackObjFreeIso kU.toRingCatSheafHom (ULift.{u} (Fin c))
  exact ⟨(Scheme.Modules.overIsoFreeOfRestrictIsoFree q.conormal.obj U eR).symm⟩

/-- Canonical isomorphism `(pullback k).obj ((pullback i).obj Ω_{P/S}) ≅ (pullback q).obj Ω_{X/S}`
induced by a Cartesian square with an open immersion `a : X ⟶ P`. -/
noncomputable def restrictedAmbientDiffIso
    {C S P Y X : Scheme.{u}} (p : P ⟶ S) {i : C ⟶ P} {q : Y ⟶ X}
    {a : X ⟶ P} [IsOpenImmersion a] {k : Y ⟶ C} (sq : IsPullback k q i a) :
    (pullback k).obj ((pullback i).obj (schemeDifferentialPair p).1) ≅
      (pullback q).obj (schemeDifferentialPair (a ≫ p)).1 :=
  let e_a : (pullback a).obj (schemeDifferentialPair p).1 ≅ (schemeDifferentialPair (a ≫ p)).1 :=
    (schemeDifferentialPair_etaleComparison p (a ≫ p) a (𝟙 S) (Category.comp_id _).symm).exists.choose
  (pullbackComp k i).app (schemeDifferentialPair p).1 ≪≫
    (pullbackCongr sq.w).app (schemeDifferentialPair p).1 ≪≫
    ((pullbackComp q a).app (schemeDifferentialPair p).1).symm ≪≫
    (pullback q).mapIso e_a

/-- Unfolding formula for `restrictedAmbientDiffIso`. -/
theorem restrictedAmbientDiffIso_eq
    {C S P Y X : Scheme.{u}} (p : P ⟶ S) {i : C ⟶ P} {q : Y ⟶ X}
    {a : X ⟶ P} [IsOpenImmersion a] {k : Y ⟶ C} (sq : IsPullback k q i a) :
    let e_a : (pullback a).obj (schemeDifferentialPair p).1 ≅ (schemeDifferentialPair (a ≫ p)).1 :=
      (schemeDifferentialPair_etaleComparison p (a ≫ p) a (𝟙 S) (Category.comp_id _).symm).exists.choose
    restrictedAmbientDiffIso p sq =
      (pullbackComp k i).app (schemeDifferentialPair p).1 ≪≫
        (pullbackCongr sq.w).app (schemeDifferentialPair p).1 ≪≫
        ((pullbackComp q a).app (schemeDifferentialPair p).1).symm ≪≫
        (pullback q).mapIso e_a := by
  rfl

end HodgeAtoms
