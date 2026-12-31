module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Regular.RegularSequence
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import Hironaka.Scheme.IdealSheaf.StalkIdeal
public import Hironaka.Scheme.Smooth.EtaleLocal
public import Hironaka.Scheme.Smooth.EtaleCoordinates
public import Hironaka.Scheme.BlowUpSequence.RestrictDivisors

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData CategoryTheory

public section

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out.algebra_localization_spreads_out.regular_sequence_spreads_out"]
theorem HodgeAtoms.regular_sequence_spreads_out
    {A S : Type u} [CommRing A] [CommRing S]
    (hNoeth : IsNoetherianRing A) (p : Ideal A) [p.IsPrime] [Algebra A S]
    (hLoc : IsLocalization.AtPrime S p)
    (r : ℕ)
    (seq : Fin r → S)
    (hreg : RingTheory.Sequence.IsRegular S
      (List.ofFn seq)) :
    ∃ f : A, f ∉ p ∧ ∀ g : A, g ∉ p →
      ∀ (hfgS : IsUnit (algebraMap A S (f * g))), ∀ (B : Type u)
      [CommRing B] [Algebra A B] [IsLocalization.Away (f * g) B],
      ∃ t : Fin r → B,
        RingTheory.Sequence.IsRegular B (List.ofFn t) ∧
        (∀ j, IsLocalization.Away.lift (f * g) hfgS (t j) = seq j) ∧
        ∀ t' : Fin r → B,
          (∀ j, IsLocalization.Away.lift (f * g) hfgS (t' j) = seq j) →
          t' = t := by
  classical
  let : IsNoetherianRing A := hNoeth
  let : IsLocalization.AtPrime S p := hLoc
  let a : Fin r → A := fun j => (IsLocalization.sec p.primeCompl (seq j)).1
  let d : Fin r → A := fun j => (IsLocalization.sec p.primeCompl (seq j)).2
  have hrep : ∀ j, d j ∉ p ∧ algebraMap A S (a j) =
      seq j * algebraMap A S (d j) := by
    intro j
    constructor
    · exact (IsLocalization.sec p.primeCompl (seq j)).2.property
    · simpa [a, d] using (IsLocalization.sec_spec p.primeCompl (seq j)).symm
  have unit_rescaling_span {R : Type u} [CommRing R] (xs ys : List R)
      (hxy : List.Forall₂ (fun x y => ∃ v : R, IsUnit v ∧ y = x * v) xs ys) :
      Ideal.ofList xs = Ideal.ofList ys := by
    induction hxy with
    | nil => rfl
    | @cons x y xs ys hhead htail ih =>
      obtain ⟨v, hv, rfl⟩ := hhead
      rw [Ideal.ofList_cons, Ideal.ofList_cons, Ideal.span_singleton_mul_right_unit hv, ih]
  have hpair : List.Forall₂ (fun x y => ∃ v : S, IsUnit v ∧ y = x * v)
      (List.ofFn seq) (List.ofFn fun j => algebraMap A S (a j)) := by
    apply List.forall₂_of_length_eq_of_get
    · simp
    · intro k hk hk'
      simp only [List.length_ofFn] at hk hk'
      simpa only [List.get_eq_getElem, List.getElem_ofFn] using
        (show ∃ v : S, IsUnit v ∧ algebraMap A S (a ⟨k, hk⟩) = seq ⟨k, hk⟩ * v from
          ⟨algebraMap A S (d ⟨k, hk⟩),
            IsLocalization.map_units S (⟨d ⟨k, hk⟩, (hrep ⟨k, hk⟩).1⟩ : p.primeCompl),
            (hrep ⟨k, hk⟩).2⟩)
  have hnum : RingTheory.Sequence.IsRegular S
      (List.ofFn fun j => algebraMap A S (a j)) := by
    refine ⟨⟨?_⟩, ?_⟩
    · intro k hk
      have hk' : k < (List.ofFn seq).length := by simpa using hk
      obtain ⟨v, hv, heq⟩ := hpair.get hk' hk
      have hprefix := unit_rescaling_span _ _ (List.forall₂_take k hpair)
      simp only [List.get_eq_getElem] at heq
      rw [← hprefix, heq]
      exact IsSMulRegular.mul (hreg.regular_mod_prev k hk') (hv.isSMulRegular _)
    · rw [← unit_rescaling_span _ _ hpair]
      exact hreg.top_ne_smul
  let xs : List A := List.ofFn a
  have hnum' : RingTheory.Sequence.IsRegular S (xs.map (algebraMap A S)) := by
    simpa [xs, List.map_ofFn, Function.comp_def] using hnum
  have finite_kernel_spreading : ∃ f : A, f ∉ p ∧
      (∀ y : A, algebraMap A S y = 0 → f * y = 0) ∧
      (∀ j, d j ∣ f) ∧
      ∀ g : A, g ∉ p → ∀ (B : Type u) [CommRing B] [Algebra A B]
        [IsLocalization.Away (f * g) B],
        RingTheory.Sequence.IsWeaklyRegular B (xs.map (algebraMap A B)) := by
    have clear_finite (I : Ideal A) (s : Finset A)
        (H : ∀ y ∈ s, ∃ c : A, c ∉ p ∧ c * y ∈ I) :
        ∃ c : A, c ∉ p ∧ ∀ y ∈ s, c * y ∈ I := by
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨1, (inferInstance : p.IsPrime).one_notMem, by simp⟩
      | @insert y s hy ih =>
        obtain ⟨b, hb, hbs⟩ := ih (fun z hz => H z (Finset.mem_insert_of_mem hz))
        obtain ⟨c, hc, hcy⟩ := H y (Finset.mem_insert_self y s)
        refine ⟨b * c, (inferInstance : p.IsPrime).mul_notMem hb hc, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simpa [mul_assoc] using I.mul_mem_left b hcy
        · simpa [mul_assoc, mul_comm, mul_left_comm] using I.mul_mem_left c (hbs z hz)
    let K : Ideal A := RingHom.ker (algebraMap A S)
    obtain ⟨tK, htK⟩ := IsNoetherian.noetherian K
    have hgensK : ∀ y ∈ tK, ∃ c : A, c ∉ p ∧ c * y ∈ (⊥ : Ideal A) := by
      intro y hy
      have hyK : y ∈ K := by
        rw [← htK]
        exact Ideal.subset_span hy
      have hyzero : algebraMap A S y = 0 := hyK
      obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl S y).mp hyzero
      exact ⟨c, c.property, by simpa [mul_comm] using hc⟩
    obtain ⟨cK, hcK, hcKgens⟩ := clear_finite (⊥ : Ideal A) tK hgensK
    have hkillK : ∀ y : A, algebraMap A S y = 0 → cK * y = 0 := by
      intro y hy
      have hyK : y ∈ K := hy
      rw [← htK] at hyK
      have hmem : cK * y ∈ (⊥ : Ideal A) :=
        Submodule.span_induction (p := fun z _ => cK * z ∈ (⊥ : Ideal A))
          hcKgens (by simp) (fun _ _ _ _ hz hz' => by
            simpa only [mul_add] using (⊥ : Ideal A).add_mem hz hz')
          (fun b z _ hz => by
            simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
              (⊥ : Ideal A).mul_mem_left b hz) hyK
      exact hmem
    have spread_one (I : Ideal A) (x : A)
        (hregular : IsSMulRegular (S ⧸ (I.map (algebraMap A S)))
          (algebraMap A S x)) :
        ∃ c : A, c ∉ p ∧ ∀ y : A, x * y ∈ I → c * y ∈ I := by
      let K : Ideal A := Submodule.comap (LinearMap.lsmul A A x) I
      obtain ⟨t, ht⟩ := IsNoetherian.noetherian K
      have H : ∀ y ∈ t, ∃ c : A, c ∉ p ∧ c * y ∈ I := by
        intro y hy
        have hyK : y ∈ K := by
          rw [← ht]
          exact Ideal.subset_span hy
        have hxy : x * y ∈ I := hyK
        have hmap : algebraMap A S y ∈ I.map (algebraMap A S) := by
          apply mem_of_isSMulRegular_quotient_of_smul_mem hregular
          change algebraMap A S x * algebraMap A S y ∈ _
          rw [← map_mul]
          exact Ideal.mem_map_of_mem _ hxy
        exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl S I y).mp hmap
      obtain ⟨c, hc, hct⟩ := clear_finite I t H
      refine ⟨c, hc, ?_⟩
      intro y hy
      have hyK : y ∈ K := hy
      rw [← ht] at hyK
      exact Submodule.span_induction (p := fun z _ => c * z ∈ I)
        hct (by simp) (fun y z hy hz hcy hcz => by
          simpa only [mul_add] using I.add_mem hcy hcz)
        (fun b z hz hcz => by
          simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using I.mul_mem_left b hcz)
        hyK
    have each_prefix (k : Fin xs.length) : ∃ c : A, c ∉ p ∧
        ∀ y : A, xs[k] * y ∈ Ideal.ofList (xs.take k) →
          c * y ∈ Ideal.ofList (xs.take k) := by
      apply spread_one
      have h := hnum'.regular_mod_prev k (by simpa only [List.length_map] using k.isLt)
      rw [← List.map_take, ← Ideal.map_ofList, Ideal.smul_eq_mul, Ideal.mul_top] at h
      simpa only [List.getElem_map, Fin.getElem_fin] using h
    choose c hc hclear using each_prefix
    let f : A := (cK * ∏ k : Fin xs.length, c k) * ∏ j : Fin r, d j
    have hf : f ∉ p := by
      exact (inferInstance : p.IsPrime).mul_notMem
        ((inferInstance : p.IsPrime).mul_notMem hcK
          (p.primeCompl.prod_mem (fun k hk => hc k)))
        (p.primeCompl.prod_mem (fun j hj => (hrep j).1))
    have hclearf (k : Fin xs.length) (y : A)
        (hy : xs[k] * y ∈ Ideal.ofList (xs.take k)) :
        f * y ∈ Ideal.ofList (xs.take k) := by
      have hdiv : c k ∣ f := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem c (Finset.mem_univ k)) cK) _
      obtain ⟨b, hb⟩ := hdiv
      have hcy := hclear k y hy
      change f * y ∈ _
      rw [hb]
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (Ideal.ofList (xs.take k)).mul_mem_left b hcy
    refine ⟨f, hf, ?_, ?_, ?_⟩
    · intro y hy
      dsimp [f]
      calc
        (cK * (∏ k : Fin xs.length, c k) * ∏ j : Fin r, d j) * y =
            (cK * y) * ((∏ k : Fin xs.length, c k) * ∏ j : Fin r, d j) := by ring
        _ = 0 := by rw [hkillK y hy]; simp
    · intro j
      dsimp [f]
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem d (Finset.mem_univ j)) _
    · intro g hg B instB algB locB
      have hunitf : IsUnit (algebraMap A B f) :=
        IsLocalization.Away.isUnit_of_dvd (f * g) (dvd_mul_right f g)
      refine ⟨?_⟩
      intro k hk
      have hk' : k < xs.length := by simpa only [List.length_map] using hk
      let I : Ideal A := Ideal.ofList (xs.take k)
      have hI : Ideal.ofList ((xs.map (algebraMap A B)).take k) =
          I.map (algebraMap A B) := by
        rw [← List.map_take, ← Ideal.map_ofList]
      rw [hI, Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_map]
      apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
      intro y hy
      change algebraMap A B xs[k] * y ∈ _ at hy
      obtain ⟨z, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (f * g)) y
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul] at hy
      obtain ⟨b, hb, hbxz⟩ :=
        (IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers (f * g)) B I (xs[k] * z) t).mp hy
      have hx : xs[k] * (b * z) ∈ I := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hbxz
      have hfbz : f * (b * z) ∈ I := hclearf ⟨k, hk'⟩ (b * z) hx
      have hmap : algebraMap A B z ∈ I.map (algebraMap A B) := by
        apply ((I.map (algebraMap A B)).unit_mul_mem_iff_mem
          (hunitf)).mp
        apply ((I.map (algebraMap A B)).unit_mul_mem_iff_mem
          (IsLocalization.map_units B (⟨b, hb⟩ : Submonoid.powers (f * g)))).mp
        simpa only [← map_mul, mul_assoc, mul_comm, mul_left_comm] using
          Ideal.mem_map_of_mem (algebraMap A B) hfbz
      exact (IsLocalization.mk'_mem_iff).mpr hmap
  obtain ⟨f, hf, hkillf, hdvdF, hweak⟩ := finite_kernel_spreading
  refine ⟨f, hf, ?_⟩
  intro g hg hfgS B instB algB locB
  have hweakB : RingTheory.Sequence.IsWeaklyRegular B (xs.map (algebraMap A B)) :=
    hweak g hg B
  let φ : B →+* S := IsLocalization.Away.lift (f * g) hfgS
  have hproperS : Ideal.ofList (xs.map (algebraMap A S)) ≠ ⊤ := by
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hnum'.top_ne_smul.symm
  have hproperB : Ideal.ofList (xs.map (algebraMap A B)) ≠ ⊤ := by
    intro htop
    have hmap := congrArg (Ideal.map φ) htop
    rw [Ideal.map_ofList, Ideal.map_top, List.map_map] at hmap
    have hcomp : φ.comp (algebraMap A B) = algebraMap A S :=
      IsLocalization.Away.lift_comp (f * g) hfgS
    apply hproperS
    simpa only [← RingHom.coe_comp, hcomp] using hmap
  let : IsLocalization.Away (algebraMap A S (f * g)) S :=
    IsLocalization.away_of_isUnit_of_bijective S hfgS Function.bijective_id
  have hphi_injective : Function.Injective φ := by
    change Function.Injective (IsLocalization.Away.map B S (algebraMap A S) (f * g))
    apply (IsLocalization.Away.map_injective_iff S (algebraMap A S) (f * g)).2
    intro x hx
    refine ⟨1, ?_⟩
    have hkill := hkillf x hx
    calc
      (f * g) ^ 1 * x = (f * x) * g := by ring
      _ = 0 := by rw [hkill]; simp
  have hdunitB : ∀ j, IsUnit (algebraMap A B (d j)) := by
    intro j
    exact IsLocalization.Away.isUnit_of_dvd (f * g)
      (dvd_mul_of_dvd_left (hdvdF j) g)
  let y : Fin r → B := fun j =>
    algebraMap A B (a j) * ↑((hdunitB j).unit⁻¹)
  have hpairB : List.Forall₂ (fun x z => ∃ v : B, IsUnit v ∧ z = x * v)
      (xs.map (algebraMap A B)) (List.ofFn y) := by
    apply List.forall₂_of_length_eq_of_get
    · simp [xs]
    · intro k hk hk'
      have hkR : k < r := by simpa [xs] using hk
      simpa only [xs, List.get_eq_getElem, List.getElem_ofFn, List.getElem_map] using
        (show ∃ v : B, IsUnit v ∧
            y ⟨k, hkR⟩ = algebraMap A B (a ⟨k, hkR⟩) * v from
          ⟨↑((hdunitB ⟨k, hkR⟩).unit⁻¹),
            (hdunitB ⟨k, hkR⟩).unit⁻¹ |>.isUnit,
            rfl⟩)
  have hregularY : RingTheory.Sequence.IsRegular B (List.ofFn y) := by
    refine ⟨⟨?_⟩, ?_⟩
    · intro k hk
      have hk' : k < xs.length := by simpa [xs] using hk
      have hkMap : k < (xs.map (algebraMap A B)).length := by simpa using hk'
      obtain ⟨v, hv, heq⟩ := hpairB.get hkMap hk
      have hprefix := unit_rescaling_span _ _ (List.forall₂_take k hpairB)
      simp only [List.get_eq_getElem] at heq
      rw [← hprefix, heq]
      have hkMap : k < (xs.map (algebraMap A B)).length := by simpa only [List.length_map] using hk'
      exact IsSMulRegular.mul (hweakB.regular_mod_prev k hkMap) (hv.isSMulRegular _)
    · rw [← unit_rescaling_span _ _ hpairB]
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hproperB.symm
  have hcomp : φ.comp (algebraMap A B) = algebraMap A S :=
    IsLocalization.Away.lift_comp (f * g) hfgS
  have hmapY : ∀ j, φ (y j) = seq j := by
    intro j
    have hcompA := congrArg (fun q : A →+* S => q (a j)) hcomp
    have hcompD := congrArg (fun q : A →+* S => q (d j)) hcomp
    have hdunitS : IsUnit (algebraMap A S (d j)) :=
      IsLocalization.map_units S (⟨d j, (hrep j).1⟩ : p.primeCompl)
    have hcompD' : φ (algebraMap A B (d j)) = algebraMap A S (d j) := by
      simpa only [RingHom.comp_apply] using hcompD
    have hcompA' : φ (algebraMap A B (a j)) = algebraMap A S (a j) := by
      simpa only [RingHom.comp_apply] using hcompA
    have hunitvals : φ (hdunitB j).unit = hdunitS.unit := by
      rw [(hdunitB j).unit_spec, hdunitS.unit_spec]
      exact hcompD' 
    have hunitinv : φ (↑((hdunitB j).unit⁻¹)) = ↑(hdunitS.unit⁻¹) := by
      apply hdunitS.mul_left_inj.mp
      calc
        φ (↑((hdunitB j).unit⁻¹)) * algebraMap A S (d j) =
            φ (↑((hdunitB j).unit⁻¹)) * φ (↑((hdunitB j).unit)) := by
          rw [← hdunitS.unit_spec, ← hunitvals]
        _ = φ (↑((hdunitB j).unit⁻¹ * (hdunitB j).unit)) := by
          simpa only [Units.val_mul] using
            (map_mul φ (↑((hdunitB j).unit⁻¹)) (↑((hdunitB j).unit))).symm
        _ = 1 := by simp
        _ = ↑(hdunitS.unit⁻¹) * ↑hdunitS.unit := by simp
        _ = ↑(hdunitS.unit⁻¹) * algebraMap A S (d j) := by
          rw [hdunitS.unit_spec]
    calc
      φ (y j) = φ (algebraMap A B (a j)) *
          φ (↑((hdunitB j).unit⁻¹)) := by simp [y]
      _ = algebraMap A S (a j) * ↑(hdunitS.unit⁻¹) := by rw [hcompA', hunitinv]
      _ = seq j := by
        rw [(hrep j).2]
        calc
          seq j * algebraMap A S (d j) * ↑(hdunitS.unit⁻¹) =
              seq j * ↑hdunitS.unit * ↑(hdunitS.unit⁻¹) := by
                exact congrArg (fun z : S => seq j * z * ↑(hdunitS.unit⁻¹))
                  hdunitS.unit_spec.symm
          _ = seq j * ↑(hdunitS.unit * hdunitS.unit⁻¹) := by rw [Units.val_mul, mul_assoc]
          _ = seq j := by simp
  have hunique : ∀ y' : Fin r → B,
      (∀ j, φ (y' j) = seq j) → y' = y := by
    intro y' hy'
    funext j
    apply hphi_injective
    calc
      φ (y' j) = seq j := hy' j
      _ = φ (y j) := (hmapY j).symm
  exact ⟨y, hregularY, hmapY, hunique⟩

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out.algebra_localization_spreads_out.generators_spread_out"]
theorem HodgeAtoms.generators_spread_out
    {A S : Type u} [CommRing A] [CommRing S]
    (hNoeth : IsNoetherianRing A) (p : Ideal A) [p.IsPrime] [Algebra A S]
    (hLoc : IsLocalization.AtPrime S p)
    (I : Ideal A) (r : ℕ) (a : Fin r → A)
    (hgen : Ideal.map (algebraMap A S) I =
      Ideal.span (Set.range fun j => algebraMap A S (a j))) :
    ∃ f : A, f ∉ p ∧ ∀ g : A, g ∉ p → ∀ (B : Type u) [CommRing B]
      [Algebra A B] [IsLocalization.Away (f * g) B],
      Ideal.map (algebraMap A B) I =
        Ideal.span (Set.range fun j => algebraMap A B (a j)) := by
  classical
  let J : Ideal A := Ideal.span (Set.range a)
  have clear_finite (K : Ideal A) (s : Finset A)
      (H : ∀ x ∈ s, ∃ c : A, c ∉ p ∧ c * x ∈ K) :
      ∃ d : A, d ∉ p ∧ ∀ x ∈ s, d * x ∈ K := by
    revert H
    induction s using Finset.induction_on with
    | empty =>
        intro H
        refine ⟨1, ?_, ?_⟩
        · intro h1
          apply (inferInstance : p.IsPrime).ne_top
          ext z
          constructor
          · intro _
            simp
          · intro _
            simpa using p.mul_mem_left z h1
        · simp
    | @insert x s hxs ih =>
        intro H
        obtain ⟨d, hd, hds⟩ := ih (by
          intro y hy
          exact H y (Finset.mem_insert_of_mem hy))
        obtain ⟨c, hc, hcx⟩ := H x (Finset.mem_insert_self x s)
        refine ⟨d * c, ?_, ?_⟩
        · intro hdc
          rcases (inferInstance : p.IsPrime).mem_or_mem hdc with hd' | hc'
          · exact hd hd'
          · exact hc hc'
        · intro y hy
          rcases Finset.mem_insert.mp hy with hyx | hy
          · subst y
            simpa [mul_assoc, mul_comm, mul_left_comm] using K.mul_mem_left d hcx
          · simpa [mul_assoc, mul_comm, mul_left_comm] using K.mul_mem_left c (hds y hy)
  have hgensA : ∀ j : Fin r, ∃ c : A, c ∉ p ∧ c * a j ∈ I := by
    intro j
    have hj : algebraMap A S (a j) ∈ Ideal.map (algebraMap A S) I := by
      rw [hgen]
      exact Ideal.subset_span ⟨j, rfl⟩
    exact (@IsLocalization.algebraMap_mem_map_algebraMap_iff A _ p.primeCompl S _ _ hLoc I (a j)).mp hj
  have hA : ∃ dA : A, dA ∉ p ∧ ∀ x ∈ Finset.univ.image a, dA * x ∈ I := by
    apply clear_finite I (Finset.univ.image a)
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
    exact hgensA j
  obtain ⟨dA, hdA, hdAgen⟩ := hA
  obtain ⟨sI, hsI⟩ := IsNoetherian.noetherian I
  have hgensI : ∀ x ∈ sI, ∃ c : A, c ∉ p ∧ c * x ∈ J := by
    intro x hx
    have hxI : x ∈ I := by
      rw [← hsI]
      exact Ideal.subset_span hx
    have hmapJ : Ideal.map (algebraMap A S) J =
        Ideal.span (Set.range fun j => algebraMap A S (a j)) := by
      change Ideal.map (algebraMap A S) (Ideal.span (Set.range a)) = _
      rw [Ideal.map_span, ← Set.range_comp]
      simp [Function.comp_def]
    have hxJ : algebraMap A S x ∈ Ideal.map (algebraMap A S) J := by
      rw [hmapJ, ← hgen]
      exact Ideal.mem_map_of_mem _ hxI
    exact (@IsLocalization.algebraMap_mem_map_algebraMap_iff A _ p.primeCompl S _ _ hLoc J x).mp hxJ
  obtain ⟨dI, hdI, hdIgen⟩ := clear_finite J sI hgensI
  let f : A := dA * dI
  refine ⟨f, ?_, ?_⟩
  · intro hfp
    rcases (inferInstance : p.IsPrime).mem_or_mem hfp with h | h
    · exact hdA h
    · exact hdI h
  · intro g hg B _ _ hAway
    let JB : Ideal B := Ideal.span (Set.range fun j => algebraMap A B (a j))
    have hUnitF : IsUnit (algebraMap A B f) :=
      IsLocalization.Away.isUnit_of_dvd (f * g) ⟨g, by simp [mul_comm]⟩
    have hspan : JB = Ideal.map (algebraMap A B) J := by
      change Ideal.span (Set.range fun j => algebraMap A B (a j)) =
        Ideal.map (algebraMap A B) (Ideal.span (Set.range a))
      rw [Ideal.map_span, ← Set.range_comp]
      simp [Function.comp_def]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hxI
      have hdx : dI * x ∈ J := by
        rw [← hsI] at hxI
        refine Submodule.span_induction (p := fun y _ => dI * y ∈ J)
          ?_ ?_ ?_ ?_ hxI
        · exact hdIgen
        · simp
        · intro y z _ _ hy hz
          simpa [mul_add] using J.add_mem hy hz
        · intro a y _ hy
          simpa [mul_assoc, mul_comm, mul_left_comm] using J.mul_mem_left a hy
      have hfx : f * x ∈ J := by
        simpa [f, mul_assoc] using J.mul_mem_left dA hdx
      apply (JB.unit_mul_mem_iff_mem hUnitF).mp
      rw [← map_mul, hspan]
      exact Ideal.mem_map_of_mem (algebraMap A B) hfx
    · rw [Ideal.span_le]
      intro y hy
      rcases Set.mem_range.mp hy with ⟨j, rfl⟩
      have hmemI : f * a j ∈ I := by
        have hda : dA * a j ∈ I := hdAgen (a j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        simpa [f, mul_assoc, mul_comm, mul_left_comm] using I.mul_mem_left dI hda
      apply ((Ideal.map (algebraMap A B) I).unit_mul_mem_iff_mem hUnitF).mp
      rw [← map_mul]
      exact Ideal.mem_map_of_mem (algebraMap A B) hmemI

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out.algebra_localization_spreads_out"]
theorem HodgeAtoms.algebra_localization_spreads_out
    {A S : Type u} [CommRing A] [CommRing S]
    (hNoeth : IsNoetherianRing A) (p : Ideal A) [p.IsPrime] [Algebra A S]
    (hLoc : IsLocalization.AtPrime S p)
    (I : Ideal A) (r : ℕ) (a : Fin r → A)
    (hreg : RingTheory.Sequence.IsRegular S
      (List.ofFn fun j => algebraMap A S (a j)))
    (hgen : Ideal.map (algebraMap A S) I =
      Ideal.span (Set.range fun j => algebraMap A S (a j))) :
    ∃ f : A, f ∉ p ∧ ∀ (B : Type u) [CommRing B] [Algebra A B]
      [IsLocalization.Away f B],
      RingTheory.Sequence.IsRegular B
        (List.ofFn fun j => algebraMap A B (a j)) ∧
      Ideal.map (algebraMap A B) I =
        Ideal.span (Set.range fun j => algebraMap A B (a j)) := by
  obtain ⟨freg, hfreg, hregular⟩ :=
    HodgeAtoms.regular_sequence_spreads_out hNoeth p hLoc r
      (fun j => algebraMap A S (a j)) hreg
  obtain ⟨fgen, hfgen, hgenerators⟩ :=
    HodgeAtoms.generators_spread_out hNoeth p hLoc I r a hgen
  refine ⟨freg * fgen, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem (inferInstance : p.IsPrime) hmem with h | h
    · exact hfreg h
    · exact hfgen h
  · intro B _ _ hAway
    have hcomm : Associated (freg * fgen) (fgen * freg) :=
      Associated.of_eq (mul_comm freg fgen)
    have hAwayComm : IsLocalization.Away (fgen * freg) B :=
      IsLocalization.Away.of_associated hcomm
    have hregfg : IsUnit (algebraMap A S (freg * fgen)) :=
      IsLocalization.map_units S
        (⟨freg * fgen, (inferInstance : p.IsPrime).mul_notMem hfreg hfgen⟩ : p.primeCompl)
    obtain ⟨t, htreg, htmap, htunique⟩ := hregular fgen hfgen hregfg B
    let ψ : B →+* S := IsLocalization.Away.lift (freg * fgen) hregfg
    have hcompψ : ψ.comp (algebraMap A B) = algebraMap A S :=
      IsLocalization.Away.lift_comp (freg * fgen) hregfg
    have htEq : (fun j => algebraMap A B (a j)) = t := by
      apply htunique
      intro j
      rw [← RingHom.comp_apply, hcompψ]
    have hregB : RingTheory.Sequence.IsRegular B
        (List.ofFn fun j => algebraMap A B (a j)) := by
      rw [htEq]
      exact htreg
    have hgenB := @hgenerators freg hfreg B _ _ hAwayComm
    refine ⟨hregB, ?_⟩
    simpa [mul_comm] using hgenB

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out"]
theorem HodgeAtoms.stalk_regular_sequence_spreads_out
    {X Z : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) (r : ℕ)
    (t : Fin r → X.presheaf.stalk (i z))
    (_hreg : RingTheory.Sequence.IsRegular
      (X.presheaf.stalk (i z)) (List.ofFn t))
    (_hgen : Ideal.span (Set.range t) = RingHom.ker (i.stalkMap z).hom) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (_hz : i z ∈ U)
      (s : Fin r → Γ(X, U)),
      RingTheory.Sequence.IsRegular (Γ(X, U)) (List.ofFn s) ∧
        Ideal.span (Set.range s) = i.ker.ideal ⟨U, hU⟩ := by
  classical
  obtain ⟨V₀, hxV₀⟩ := exists_affineOpens_mem (i z)
  obtain ⟨V, hxV, _, a, ha⟩ := exists_affineOpen_germ_eq V₀ hxV₀ t
  let := X.presheaf.algebra_section_stalk ⟨i z, hxV⟩
  let p := (V.2.primeIdealOf ⟨i z, hxV⟩).asIdeal
  have hLoc : IsLocalization.AtPrime (X.presheaf.stalk (i z)) p :=
    V.2.isLocalization_stalk ⟨i z, hxV⟩
  have hmap :
      (i.ker.ideal V).map (algebraMap Γ(X, V.1) (X.presheaf.stalk (i z))) =
        (Ideal.span (Set.range a)).map
          (algebraMap Γ(X, V.1) (X.presheaf.stalk (i z))) := by
    rw [RingHom.algebraMap_toAlgebra (X.presheaf.germ V.1 (i z) hxV).hom]
    rw [← Scheme.IdealSheafData.stalkIdeal_eq_map_germ i.ker V hxV,
      ← ker_stalkMap_of_isClosedImmersion i z, ← _hgen, Ideal.map_span,
      ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext ha).symm
  have hNoeth : IsNoetherianRing Γ(X, V.1) := IsLocallyNoetherian.component_noetherian V
  have hregp : RingTheory.Sequence.IsRegular
      (X.presheaf.stalk (i z))
      (List.ofFn fun j => X.presheaf.germ V.1 (i z) hxV (a j)) := by
    simpa only [RingHom.algebraMap_toAlgebra, ha] using _hreg
  have hmap' : (i.ker.ideal V).map (algebraMap Γ(X, V.1) (X.presheaf.stalk (i z))) =
      Ideal.span (Set.range fun j => algebraMap Γ(X, V.1) (X.presheaf.stalk (i z)) (a j)) := by
    simpa only [Ideal.map_span, ← Set.range_comp'] using hmap
  obtain ⟨f, hf, hlocal⟩ :=
    HodgeAtoms.algebra_localization_spreads_out hNoeth p hLoc (i.ker.ideal V) r a hregp hmap'
  let U := X.basicOpen f
  have hU : IsAffineOpen U := V.2.basicOpen f
  have hUV : U ≤ V.1 := X.basicOpen_le f
  have hxU : i z ∈ U := (mem_basicOpen_iff_notMem_primeIdealOf V.2 hxV f).mpr hf
  let hAlg : Algebra Γ(X, V.1) Γ(X, U) :=
    (X.presheaf.map (homOfLE hUV).op).hom.toAlgebra
  have hAway : @IsLocalization.Away Γ(X, V.1) _ f Γ(X, U) _ hAlg :=
    V.2.isLocalization_of_eq_basicOpen f (homOfLE hUV) rfl
  let b : Fin r → Γ(X, U) := fun j => (X.presheaf.map (homOfLE hUV).op).hom (a j)
  have hPair := @hlocal (Γ(X, U)) inferInstance hAlg hAway
  have hgenU : i.ker.ideal ⟨U, hU⟩ = Ideal.span (Set.range b) := by
    rw [← Scheme.IdealSheafData.map_ideal i.ker (U := ⟨U, hU⟩) (V := V) hUV]
    change (i.ker.ideal V).map (X.presheaf.map (homOfLE hUV).op).hom = _
    exact hPair.2
  have hregU : RingTheory.Sequence.IsRegular (Γ(X, U)) (List.ofFn b) := by
    exact hPair.1
  exact ⟨U, hU, hxU, b, hregU, hgenU.symm⟩
