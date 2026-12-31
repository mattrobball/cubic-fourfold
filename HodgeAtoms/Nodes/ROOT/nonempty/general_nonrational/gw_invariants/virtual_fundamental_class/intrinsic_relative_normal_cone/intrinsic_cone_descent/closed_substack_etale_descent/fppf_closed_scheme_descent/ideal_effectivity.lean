module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.faithfully_flat_ideal_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.ideal_sheaf_zariski_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.affine_local_effectivity.finite_product_faithfully_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.affine_local_effectivity.compatible_product_ideal
public import Hironaka.Scheme.BlowUp.InverseImage
import Mathlib.AlgebraicGeometry.Modules.Sheaf


public section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace HodgeAtoms.FppfClosedSchemeDescent

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity.affine_local_effectivity"]
theorem affine_local_effectivity
    {A : Type v} {T : Scheme.{u}} {Ta : A → Scheme.{u}}
    (p : ∀ a, Ta a ⟶ T) [∀ a, Flat (p a)] [∀ a, LocallyOfFinitePresentation (p a)]
    (hcover : ∀ t : T, ∃ a x, p a x = t)
    (Ja : ∀ a, (Ta a).IdealSheafData)
    (hcompat : ∀ a b,
      (Ja a).comap (pullback.fst (p a) (p b)) =
        (Ja b).comap (pullback.snd (p a) (p b)))
    (𝒰 : T.OpenCover) (hAffine : ∀ i, IsAffine (𝒰.X i)) :
    ∃ J : ∀ i, (𝒰.X i).IdealSheafData,
      (∀ i j,
        (J i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) =
          (J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))) ∧
      ∀ i a,
        (J i).comap (pullback.snd (p a) (𝒰.f i)) =
          (Ja a).comap (pullback.fst (p a) (𝒰.f i)) := by
  have ideal_comap_eq_of_overlap_eq
      {T X Y W : Scheme.{u}} (p : X ⟶ T) (q : Y ⟶ T)
      (I : X.IdealSheafData) (J : Y.IdealSheafData)
      (h : I.comap (pullback.fst p q) = J.comap (pullback.snd p q))
      (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ p = b ≫ q) :
      I.comap a = J.comap b := by
    have h' := congrArg (fun K => K.comap (pullback.lift a b w)) h
    simpa only [← comap_comp, pullback.lift_fst, pullback.lift_snd] using h'
  have ideal_eq_of_cover_comap_eq_u
      {A : Type u} {T : Scheme.{u}} {Ta : A → Scheme.{u}}
      (p : ∀ a, Ta a ⟶ T) [∀ a, Flat (p a)]
      (hcover : ∀ t : T, ∃ a x, p a x = t)
      (I J : T.IdealSheafData) (h : ∀ a, I.comap (p a) = J.comap (p a)) :
      I = J := by
    exact le_antisymm
      (ideal_order_reflection p hcover I J (fun a => (h a).le))
      (ideal_order_reflection p hcover J I (fun a => (h a).symm.le))
  have ideal_eq_of_cover_comap_eq
      {A : Type v} {T : Scheme.{u}} {Ta : A → Scheme.{u}}
      (p : ∀ a, Ta a ⟶ T) [∀ a, Flat (p a)]
      (hcover : ∀ t : T, ∃ a x, p a x = t)
      (I J : T.IdealSheafData) (h : ∀ a, I.comap (p a) = J.comap (p a)) :
      I = J := by
    exact le_antisymm
      (ideal_order_reflection p hcover I J (fun a => (h a).le))
      (ideal_order_reflection p hcover J I (fun a => (h a).symm.le))
  have ideal_agreement_of_covering_refinement
      {A : Type v} {T : Scheme.{u}} {Ta : A → Scheme.{u}}
      (p : ∀ a, Ta a ⟶ T) (Ja : ∀ a, (Ta a).IdealSheafData)
      (hcompat : ∀ a b, (Ja a).comap (pullback.fst (p a) (p b)) =
        (Ja b).comap (pullback.snd (p a) (p b)))
      {ι : Type u} {V : ι → Scheme.{u}}
      (a : ι → A) (g : ∀ i, V i ⟶ Ta (a i))
      [∀ i, Flat (g i ≫ p (a i))]
      (hcover : ∀ t : T, ∃ i x, (g i ≫ p (a i)) x = t)
      (J : T.IdealSheafData)
      (hJ : ∀ i, J.comap (g i ≫ p (a i)) = (Ja (a i)).comap (g i)) :
      ∀ b, J.comap (p b) = Ja b := by
    intro b
    let q (i : ι) := pullback.snd (g i ≫ p (a i)) (p b)
    have hq : ∀ y : Ta b, ∃ i z, q i z = y := by
      intro y
      obtain ⟨i, x, hx⟩ := hcover (p b y)
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback x y hx
      exact ⟨i, z, hz⟩
    apply ideal_eq_of_cover_comap_eq_u q hq
    intro i
    calc
      (J.comap (p b)).comap (q i) =
          (J.comap (g i ≫ p (a i))).comap
            (pullback.fst (g i ≫ p (a i)) (p b)) := by
        rw [← comap_comp, ← comap_comp, pullback.condition]
      _ = ((Ja (a i)).comap (g i)).comap
            (pullback.fst (g i ≫ p (a i)) (p b)) := by rw [hJ i]
      _ = (Ja b).comap (q i) := by
        rw [← comap_comp]
        exact ideal_comap_eq_of_overlap_eq (p (a i)) (p b)
          (Ja (a i)) (Ja b) (hcompat (a i) b)
          (pullback.fst (g i ≫ p (a i)) (p b) ≫ g i) (q i)
          (by simpa only [Category.assoc] using
            (pullback.condition (f := g i ≫ p (a i)) (g := p b)))
  have finite_spec_ideal_effectivity
      {ι : Type u} [Finite ι] {R : CommRingCat.{u}} {B : ι → CommRingCat.{u}}
      (f : ∀ i, R ⟶ B i) [∀ i, Flat (Spec.map (f i))]
      (hcover : ∀ x : Spec R, ∃ i y, Spec.map (f i) y = x)
      (J : ∀ i, (Spec (B i)).IdealSheafData)
      (hcompat : ∀ i j,
        (J i).comap (pullback.fst (Spec.map (f i)) (Spec.map (f j))) =
          (J j).comap (pullback.snd (Spec.map (f i)) (Spec.map (f j)))) :
      ∃ I : (Spec R).IdealSheafData, ∀ i, I.comap (Spec.map (f i)) = J i := by
    classical
    let : ∀ i, Algebra R (B i) := fun i => (f i).hom.toAlgebra
    let I (i : ι) : Ideal (B i) :=
      ((J i).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (B i)).hom.hom
    have hcoord (i : ι) : specIdealSheaf (I i) = J i := by
      calc
        specIdealSheaf (I i) = ofIdealTop ((J i).ideal ⟨⊤, isAffineOpen_top _⟩) := by
          change ofIdealTop (Ideal.map (Scheme.ΓSpecIso (B i)).inv.hom
            (Ideal.map (Scheme.ΓSpecIso (B i)).hom.hom _)) = _
          rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
            CommRingCat.hom_id, Ideal.map_id]
        _ = J i := equivOfIsAffine.symm_apply_apply (J i)
    have hflat (i : ι) : (algebraMap R (B i)).Flat := by
      exact Flat.SpecMap_iff.mp inferInstance
    have hcover' : ∀ x : PrimeSpectrum R, ∃ i, ∃ y : PrimeSpectrum (B i),
        PrimeSpectrum.comap (algebraMap R (B i)) y = x := hcover
    have hfaithful := finite_product_faithfully_flat R ι (fun i => B i) hflat hcover'
    have : Module.FaithfullyFlat R (∀ i, B i) := by
      apply RingHom.faithfullyFlat_algebraMap_iff.mp
      exact hfaithful
    have hprod := compatible_product_ideal (A := R) (fun i => B i) J I hcoord hcompat
    let K : Ideal (∀ i, B i) := Ideal.pi I
    let I₀ : Ideal R := K.comap (algebraMap R (∀ i, B i))
    have hdescent : I₀.map (algebraMap R (∀ i, B i)) = K :=
      faithfully_flat_ideal_descent K hprod.1
    have hI₀ (i : ι) : I₀.map (f i).hom = I i := by
      have heval : (Pi.evalRingHom (fun i => B i) i).comp
          (algebraMap R (∀ i, B i)) = (f i).hom := rfl
      rw [← heval, ← Ideal.map_map, hdescent]
      exact hprod.2 i
    refine ⟨specIdealSheaf I₀, fun i => ?_⟩
    change (ofIdealTop (I₀.map (Scheme.ΓSpecIso R).inv.hom)).comap
        (Spec.map (f i)) = _
    rw [comap_ofIdealTop_Spec_map, hI₀ i]
    exact hcoord i

  have spec_ideal_effectivity
      {A : Type v} {R : CommRingCat.{u}} {Ta : A → Scheme.{u}}
      (p : ∀ a, Ta a ⟶ Spec R)
      [∀ a, Flat (p a)] [∀ a, LocallyOfFinitePresentation (p a)]
      (hcover : ∀ t : Spec R, ∃ a x, p a x = t)
      (Ja : ∀ a, (Ta a).IdealSheafData)
      (hcompat : ∀ a b, (Ja a).comap (pullback.fst (p a) (p b)) =
        (Ja b).comap (pullback.snd (p a) (p b))) :
      ∃ J : (Spec R).IdealSheafData, ∀ a, J.comap (p a) = Ja a := by
    classical
    let 𝒞 : (Spec R).Cover (Scheme.precoverage @Flat) :=
      Scheme.Cover.mkOfCovers A Ta p hcover
    have : QuasiCompactCover 𝒞.toPreZeroHypercover :=
      QuasiCompactCover.of_isOpenMap (fun a => (p a).isOpenMap)
    have hfinite : ∃ (𝒱 : Scheme.AffineCover.{v} (@Flat) (Spec R))
        (g : 𝒱.cover ⟶ 𝒞), Finite 𝒱.I₀ ∧ ∀ i, IsOpenImmersion (g.h₀ i) :=
      QuasiCompactCover.exists_hom 𝒞
    obtain ⟨𝒱, g, hfin, hopen⟩ := hfinite
    let : Finite 𝒱.I₀ := hfin
    let := Fintype.ofFinite 𝒱.I₀
    let ι := ULift.{u} (Fin (Fintype.card 𝒱.I₀))
    let e : ι ≃ 𝒱.I₀ := Equiv.ulift.trans (Fintype.equivFin 𝒱.I₀).symm
    let φ (i : ι) : R ⟶ 𝒱.X (e i) := Spec.preimage (𝒱.f (e i))
    have hφ (i : ι) : Spec.map (φ i) = 𝒱.f (e i) := Spec.map_preimage _
    have hg (i : ι) : g.h₀ (e i) ≫ p (g.s₀ (e i)) = 𝒱.f (e i) := g.w₀ (e i)
    let : ∀ i, Flat (Spec.map (φ i)) := fun i => by
      rw [hφ i]
      exact 𝒱.map_prop (e i)
    have hcover' : ∀ x : Spec R, ∃ i y, Spec.map (φ i) y = x := by
      intro x
      obtain ⟨i, hi⟩ := e.surjective (𝒱.idx x)
      have hx := 𝒱.covers x
      rw [← hi] at hx
      obtain ⟨y, hy⟩ := hx
      exact ⟨i, y, by simpa only [hφ] using hy⟩
    let J' (i : ι) := (Ja (g.s₀ (e i))).comap (g.h₀ (e i))
    have hcompat' : ∀ i j,
        (J' i).comap (pullback.fst (Spec.map (φ i)) (Spec.map (φ j))) =
          (J' j).comap (pullback.snd (Spec.map (φ i)) (Spec.map (φ j))) := by
      intro i j
      change ((Ja (g.s₀ (e i))).comap (g.h₀ (e i))).comap _ =
        ((Ja (g.s₀ (e j))).comap (g.h₀ (e j))).comap _
      rw [← comap_comp, ← comap_comp]
      apply ideal_comap_eq_of_overlap_eq (p (g.s₀ (e i))) (p (g.s₀ (e j)))
        (Ja (g.s₀ (e i))) (Ja (g.s₀ (e j))) (hcompat (g.s₀ (e i)) (g.s₀ (e j)))
      simp only [Category.assoc, hg, ← hφ, pullback.condition]
    obtain ⟨J, hJ⟩ := finite_spec_ideal_effectivity φ hcover' J' hcompat'
    refine ⟨J, ?_⟩
    let : ∀ i : ι, Flat (g.h₀ (e i) ≫ p (g.s₀ (e i))) := fun i => by
      rw [hg i]
      exact 𝒱.map_prop (e i)
    have hcover'' : ∀ x : Spec R, ∃ i : ι, ∃ y,
        (g.h₀ (e i) ≫ p (g.s₀ (e i))) y = x := by
      intro x
      obtain ⟨i, hi⟩ := e.surjective (𝒱.idx x)
      have hx := 𝒱.covers x
      rw [← hi] at hx
      obtain ⟨y, hy⟩ := hx
      refine ⟨i, y, ?_⟩
      rw [hg i]
      exact hy
    exact ideal_agreement_of_covering_refinement p Ja hcompat
      (fun i : ι => g.s₀ (e i)) (fun i : ι => g.h₀ (e i))
      hcover'' J (fun i => by simpa only [hg, hφ] using hJ i)
  have affine_base_ideal_effectivity
      {A : Type v} {T : Scheme.{u}} [IsAffine T] {Ta : A → Scheme.{u}}
      (p : ∀ a, Ta a ⟶ T)
      [∀ a, Flat (p a)] [∀ a, LocallyOfFinitePresentation (p a)]
      (hcover : ∀ t : T, ∃ a x, p a x = t)
      (Ja : ∀ a, (Ta a).IdealSheafData)
      (hcompat : ∀ a b, (Ja a).comap (pullback.fst (p a) (p b)) =
        (Ja b).comap (pullback.snd (p a) (p b))) :
      ∃ J : T.IdealSheafData, ∀ a, J.comap (p a) = Ja a := by
    let q (a : A) := p a ≫ T.isoSpec.hom
    have hq : ∀ x : Spec Γ(T, ⊤), ∃ a y, q a y = x := by
      intro x
      obtain ⟨a, y, hy⟩ := hcover (T.isoSpec.inv x)
      refine ⟨a, y, ?_⟩
      change T.isoSpec.hom (p a y) = x
      rw [hy, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    have hcompat' : ∀ a b,
        (Ja a).comap (pullback.fst (q a) (q b)) =
          (Ja b).comap (pullback.snd (q a) (q b)) := by
      intro a b
      apply ideal_comap_eq_of_overlap_eq (p a) (p b) (Ja a) (Ja b) (hcompat a b)
      apply (cancel_mono T.isoSpec.hom).mp
      simpa only [Category.assoc] using (pullback.condition (f := q a) (g := q b))
    obtain ⟨J, hJ⟩ := spec_ideal_effectivity q hq Ja hcompat'
    exact ⟨J.comap T.isoSpec.hom, fun a => by
      simpa only [← comap_comp] using hJ a⟩
  classical
  have hlocal (i : 𝒰.I₀) : ∃ J : (𝒰.X i).IdealSheafData, ∀ a,
      J.comap (pullback.snd (p a) (𝒰.f i)) =
        (Ja a).comap (pullback.fst (p a) (𝒰.f i)) := by
    let : IsAffine (𝒰.X i) := hAffine i
    let q (a : A) := pullback.snd (p a) (𝒰.f i)
    have hq : ∀ x : 𝒰.X i, ∃ a z, q a z = x := by
      intro x
      obtain ⟨a, y, hy⟩ := hcover (𝒰.f i x)
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
      exact ⟨a, z, hz⟩
    apply affine_base_ideal_effectivity q hq
      (fun a => (Ja a).comap (pullback.fst (p a) (𝒰.f i)))
    intro a b
    rw [← comap_comp, ← comap_comp]
    apply ideal_comap_eq_of_overlap_eq (p a) (p b) (Ja a) (Ja b) (hcompat a b)
    simp only [Category.assoc, pullback.condition]
    change pullback.fst (q a) (q b) ≫ q a ≫ 𝒰.f i =
      pullback.snd (q a) (q b) ≫ q b ≫ 𝒰.f i
    simpa only [Category.assoc] using congrArg
      (fun k : pullback (q a) (q b) ⟶ 𝒰.X i => k ≫ 𝒰.f i)
      (pullback.condition (f := q a) (g := q b))
  choose J hJ using hlocal
  refine ⟨J, ?_, hJ⟩
  intro i j
  let r := pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i
  let q (a : A) := pullback.snd (p a) r
  have hq : ∀ x : (pullback (𝒰.f i) (𝒰.f j) : Scheme.{u}), ∃ a z, q a z = x := by
    intro x
    obtain ⟨a, y, hy⟩ := hcover (r x)
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    exact ⟨a, z, hz⟩
  apply ideal_eq_of_cover_comap_eq q hq
  intro a
  have hi : ((J i).comap (pullback.fst (𝒰.f i) (𝒰.f j))).comap (q a) =
      (Ja a).comap (pullback.fst (p a) r) := by
    rw [← comap_comp]
    symm
    apply ideal_comap_eq_of_overlap_eq (p a) (𝒰.f i) (Ja a) (J i) (hJ i a).symm
    simpa only [Category.assoc] using (pullback.condition (f := p a) (g := r))
  have hj : ((J j).comap (pullback.snd (𝒰.f i) (𝒰.f j))).comap (q a) =
      (Ja a).comap (pullback.fst (p a) r) := by
    rw [← comap_comp]
    symm
    apply ideal_comap_eq_of_overlap_eq (p a) (𝒰.f j) (Ja a) (J j) (hJ j a).symm
    simp only [Category.assoc, r, pullback.condition]
    rfl
  exact hi.trans hj.symm


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_effectivity"]
theorem ideal_effectivity
    {A : Type v} {T : Scheme.{u}} {Ta : A → Scheme.{u}}
    (p : ∀ a, Ta a ⟶ T) [∀ a, Flat (p a)] [∀ a, LocallyOfFinitePresentation (p a)]
    (hcover : ∀ t : T, ∃ a x, p a x = t)
    (Ja : ∀ a, (Ta a).IdealSheafData)
    (hcompat : ∀ a b,
      (Ja a).comap (pullback.fst (p a) (p b)) =
        (Ja b).comap (pullback.snd (p a) (p b))) :
    ∃ J : T.IdealSheafData, ∀ a, J.comap (p a) = Ja a := by
  classical
  let 𝒰 := T.affineCover
  have hAffine : ∀ i, IsAffine (𝒰.X i) := by
    intro i
    exact Scheme.isAffine_affineCover T i
  obtain ⟨Jloc, hJloc⟩ := affine_local_effectivity p hcover Ja hcompat 𝒰 hAffine
  obtain ⟨J, hJ⟩ :=
    ideal_sheaf_zariski_glue 𝒰.f (fun x ↦ 𝒰.exists_eq x) Jloc hJloc.1
  refine ⟨J, ?_⟩
  intro a
  have hcoverTa : ∀ x : Ta a,
      ∃ i z, (pullback.fst (p a) (𝒰.f i)) z = x := by
    intro x
    obtain ⟨i, z, hz⟩ := 𝒰.exists_eq (p a x)
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback x z hz.symm
    exact ⟨i, w, hw⟩
  have hlocal (i : 𝒰.I₀) :
      (J.comap (p a)).comap (pullback.fst (p a) (𝒰.f i)) =
        (Ja a).comap (pullback.fst (p a) (𝒰.f i)) := by
    calc
      _ = J.comap (pullback.fst (p a) (𝒰.f i) ≫ p a) := by rw [← comap_comp]
      _ = J.comap (pullback.snd (p a) (𝒰.f i) ≫ 𝒰.f i) := by
        rw [pullback.condition]
      _ = (J.comap (𝒰.f i)).comap (pullback.snd (p a) (𝒰.f i)) := by
        rw [comap_comp]
      _ = (Jloc i).comap (pullback.snd (p a) (𝒰.f i)) := by rw [hJ i]
      _ = _ := hJloc.2 i a
  apply le_antisymm
  · exact ideal_order_reflection
      (fun i ↦ pullback.fst (p a) (𝒰.f i)) hcoverTa (J.comap (p a)) (Ja a)
      (fun i ↦ (hlocal i).le)
  · exact ideal_order_reflection
      (fun i ↦ pullback.fst (p a) (𝒰.f i)) hcoverTa (Ja a) (J.comap (p a))
      (fun i ↦ (hlocal i).symm.le)

end HodgeAtoms.FppfClosedSchemeDescent
