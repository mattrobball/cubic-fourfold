module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Normalization.Finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.residue_field_sections_ess_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_compact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite_public.generic_residue_field_coproduct_quasi_separated

public section

universe u

open AlgebraicGeometry

/-- A product of two essentially finite-type algebras is essentially of finite type. -/
private theorem Algebra.EssFiniteType.prod
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    [Algebra.EssFiniteType R A] [Algebra.EssFiniteType R B] :
    Algebra.EssFiniteType R (A × B) := by
  classical
  obtain ⟨σA, hA⟩ := (Algebra.essFiniteType_iff (R := R) (S := A)).mp ‹_›
  obtain ⟨σB, hB⟩ := (Algebra.essFiniteType_iff (R := R) (S := B)).mp ‹_›
  let A0 := Algebra.adjoin R (σA : Set A)
  let B0 := Algebra.adjoin R (σB : Set B)
  let S0 : Subalgebra R (A × B) := A0.prod B0
  have : Algebra.FiniteType R A0 := inferInstance
  have : Algebra.FiniteType R B0 := inferInstance
  have : Algebra.FiniteType R (A0 × B0) := inferInstance
  have hS0 : Algebra.FiniteType R S0 := by
    let f : (A0 × B0) →ₐ[R] S0 :=
      { toFun := fun x => ⟨(x.1.1, x.2.1), by
          rw [Subalgebra.mem_prod]
          exact ⟨x.1.2, x.2.2⟩⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl
        commutes' := fun _ => Subtype.ext rfl }
    refine Algebra.FiniteType.of_surjective f ?_
    intro ⟨p, hp⟩
    rw [Subalgebra.mem_prod] at hp
    exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), Subtype.ext rfl⟩
  have hfg : S0.FG := (Subalgebra.fg_iff_finiteType S0).2 hS0
  obtain ⟨t, ht⟩ := hfg
  rw [Algebra.essFiniteType_iff]
  refine ⟨t, fun s => ?_⟩
  obtain ⟨tA, htA, htAu, hA'⟩ := hA s.1
  obtain ⟨tB, htB, htBu, hB'⟩ := hB s.2
  have htmem : (tA, tB) ∈ S0 := by
    rw [Subalgebra.mem_prod]
    exact ⟨htA, htB⟩
  have hsmem : (s.1 * tA, s.2 * tB) ∈ S0 := by
    rw [Subalgebra.mem_prod]
    exact ⟨hA', hB'⟩
  refine ⟨(tA, tB), ?_, (Prod.isUnit_iff).2 ⟨htAu, htBu⟩, ?_⟩
  · rw [ht]
    exact htmem
  · have : s * (tA, tB) = (s.1 * tA, s.2 * tB) := rfl
    rw [this, ht]
    exact hsmem

/-- A product of essentially finite-type algebras indexed by `Fin n` is essentially of finite type. -/
private theorem Algebra.EssFiniteType.pi_fin (n : ℕ) :
    ∀ {R : Type u} [CommRing R] {A : Fin n → Type u}
      [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
      [∀ i, Algebra.EssFiniteType R (A i)],
      Algebra.EssFiniteType R (∀ i, A i) := by
  induction n with
  | zero =>
    intro R _ A _ _ _
    have : Algebra.FiniteType R (∀ i : Fin 0, A i) := by
      refine Algebra.FiniteType.of_surjective (Algebra.ofId R _) ?_
      intro x
      exact ⟨1, Subsingleton.elim _ _⟩
    infer_instance
  | succ n ih =>
    intro R _ A _ _ _
    let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv n
    have hsome : Algebra.EssFiniteType R (∀ i : Fin n, A (e.symm (some i))) :=
      ih (A := fun i => A (e.symm (some i)))
    have hprod : Algebra.EssFiniteType R
        (A (e.symm none) × ∀ i : Fin n, A (e.symm (some i))) :=
      Algebra.EssFiniteType.prod
    have hopt : Algebra.EssFiniteType R (∀ j : Option (Fin n), A (e.symm j)) :=
      (Algebra.EssFiniteType.iff_of_algEquiv
        (AlgEquiv.ofRingEquiv
          (e := (RingEquiv.piOptionEquivProd (R := fun j => A (e.symm j))).symm)
          (fun r => by
            ext j
            cases j <;> simp))).mp hprod
    exact (Algebra.EssFiniteType.iff_of_algEquiv
      (AlgEquiv.ofRingEquiv
        (e := RingEquiv.piCongrLeft A e.symm)
        (fun r => by
          ext i
          change (e.symm_apply_apply i).ndrec
              ((algebraMap R (∀ j : Option (Fin n), A (e.symm j)) r) (e i)) =
            algebraMap R (A i) r
          apply eq_of_heq
          rw [eqRec_heq_iff]
          simp only [Pi.algebraMap_apply]
          exact congr_arg_heq (fun j => algebraMap R (A j) r) (e.symm_apply_apply i)))).mp hopt

/-- A finite product of essentially finite-type algebras is essentially of finite type. -/
private theorem Algebra.EssFiniteType.pi {ι : Type u} [Finite ι]
    (R : Type u) [CommRing R] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.EssFiniteType R (A i)] :
    Algebra.EssFiniteType R (∀ i, A i) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have : Algebra.EssFiniteType R (∀ i : Fin (Fintype.card ι), A (e.symm i)) :=
    Algebra.EssFiniteType.pi_fin (Fintype.card ι)
  exact (Algebra.EssFiniteType.iff_of_algEquiv
    (AlgEquiv.ofRingEquiv (e := RingEquiv.piCongrLeft A e.symm) (fun r => by
      ext i
      change (e.symm_apply_apply i).ndrec
          ((algebraMap R (∀ j : Fin (Fintype.card ι), A (e.symm j)) r) (e i)) =
        algebraMap R (A i) r
      apply eq_of_heq
      rw [eqRec_heq_iff]
      simp only [Pi.algebraMap_apply]
      exact congr_arg_heq (fun j => algebraMap R (A j) r) (e.symm_apply_apply i)))).mp this

open CategoryTheory Opposite CategoryTheory.Limits

/-- Split an `Option`-indexed coproduct of schemes into a binary coproduct. -/
private noncomputable def sigmaOptionIso {α : Type u} (Z : Option α → Scheme.{u}) :
    ((∐ fun i : α => Z (some i)) ⨿ Z none) ≅ ∐ Z where
  hom := coprod.desc (Sigma.desc fun i => Sigma.ι Z (some i)) (Sigma.ι Z none)
  inv := Sigma.desc fun j =>
    Option.casesOn j
      (coprod.inr (X := ∐ fun i : α => Z (some i)) (Y := Z none))
      (fun i => Sigma.ι (fun i : α => Z (some i)) i ≫
        coprod.inl (X := ∐ fun i : α => Z (some i)) (Y := Z none))
  hom_inv_id := by
    apply coprod.hom_ext
    · apply Sigma.hom_ext
      intro i
      simp
    · simp
  inv_hom_id := by
    apply Sigma.hom_ext
    intro j
    cases j with
    | none => simp
    | some i => simp

/-- Essential finite type of sections is unchanged by precomposing the structure map with a
scheme isomorphism. `gA` must be definitionally `φ ≫ gB`. -/
private theorem Algebra.EssFiniteType.of_scheme_iso_app
    {A B Y : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (gB : B ⟶ Y) {U : Y.Opens} :
    let gA := φ ≫ gB
    letI := (gB.app U).hom.toAlgebra
    letI := (gA.app U).hom.toAlgebra
    (Algebra.EssFiniteType Γ(Y, U) Γ(B, gB ⁻¹ᵁ U) ↔
      Algebra.EssFiniteType Γ(Y, U) Γ(A, gA ⁻¹ᵁ U)) := by
  intro gA
  letI := (gB.app U).hom.toAlgebra
  letI := (gA.app U).hom.toAlgebra
  exact Algebra.EssFiniteType.iff_of_algEquiv
    (AlgEquiv.ofRingEquiv
      (e := (asIso (φ.app (gB ⁻¹ᵁ U))).commRingCatIsoToRingEquiv)
      (fun r => by
        change (φ.app (gB ⁻¹ᵁ U)) ((gB.app U) r) = gA.app U r
        rw [← CommRingCat.comp_apply (gB.app U) (φ.app (gB ⁻¹ᵁ U)),
          ← Scheme.Hom.comp_app]
        rfl))

set_option backward.isDefEq.respectTransparency.types false in
/-- Sections of a binary coproduct are essentially of finite type when each component is. -/
private theorem Algebra.EssFiniteType.coprod_desc
    {P Q S : Scheme.{u}} (f : P ⟶ S) (g : Q ⟶ S) {U : S.Opens} :
    letI := (f.app U).hom.toAlgebra
    letI := (g.app U).hom.toAlgebra
    Algebra.EssFiniteType Γ(S, U) Γ(P, f ⁻¹ᵁ U) →
      Algebra.EssFiniteType Γ(S, U) Γ(Q, g ⁻¹ᵁ U) →
    let d := coprod.desc f g
    letI := (d.app U).hom.toAlgebra
    Algebra.EssFiniteType Γ(S, U) Γ(P ⨿ Q, d ⁻¹ᵁ U) := by
  intro hf hg d
  letI := (f.app U).hom.toAlgebra
  letI := (g.app U).hom.toAlgebra
  letI := (d.app U).hom.toAlgebra
  let ι₁ : P ⟶ P ⨿ Q := coprod.inl
  let ι₂ : Q ⟶ P ⨿ Q := coprod.inr
  have hleg1 : ι₁ ≫ d = f := by simpa [ι₁, d] using coprod.inl_desc f g
  have hleg2 : ι₂ ≫ d = g := by simpa [ι₂, d] using coprod.inr_desc f g
  have hopen1 : f ⁻¹ᵁ U = (ι₁ ≫ d) ⁻¹ᵁ U :=
    (congr_arg (fun φ : P ⟶ S => φ ⁻¹ᵁ U) hleg1).symm
  have hopen2 : g ⁻¹ᵁ U = (ι₂ ≫ d) ⁻¹ᵁ U :=
    (congr_arg (fun φ : Q ⟶ S => φ ⁻¹ᵁ U) hleg2).symm
  letI := ((ι₁ ≫ d).app U).hom.toAlgebra
  letI := ((ι₂ ≫ d).app U).hom.toAlgebra
  let ψ1 : Γ(P, (ι₁ ≫ d) ⁻¹ᵁ U) ≅ Γ(P, f ⁻¹ᵁ U) :=
    P.presheaf.mapIso (eqToIso hopen1).op
  let ψ2 : Γ(Q, (ι₂ ≫ d) ⁻¹ᵁ U) ≅ Γ(Q, g ⁻¹ᵁ U) :=
    Q.presheaf.mapIso (eqToIso hopen2).op
  have hE1 : Algebra.EssFiniteType Γ(S, U) Γ(P, (ι₁ ≫ d) ⁻¹ᵁ U) :=
    (Algebra.EssFiniteType.iff_of_algEquiv
      (AlgEquiv.ofRingEquiv (e := ψ1.commRingCatIsoToRingEquiv) (fun r => by
        change ψ1.hom ((ι₁ ≫ d).app U r) = f.app U r
        have hψ : ψ1.hom = P.presheaf.map (eqToHom hopen1).op := by
          simp [ψ1, Functor.mapIso_hom, Iso.op_hom]
        rw [← CommRingCat.comp_apply]
        have hcong := (Scheme.Hom.congr_app hleg1.symm U).symm
        have : (ι₁ ≫ d).app U ≫ ψ1.hom = f.app U := by
          rw [hψ, ← hcong]
        rw [this]))).mpr hf
  have hE2 : Algebra.EssFiniteType Γ(S, U) Γ(Q, (ι₂ ≫ d) ⁻¹ᵁ U) :=
    (Algebra.EssFiniteType.iff_of_algEquiv
      (AlgEquiv.ofRingEquiv (e := ψ2.commRingCatIsoToRingEquiv) (fun r => by
        change ψ2.hom ((ι₂ ≫ d).app U r) = g.app U r
        have hψ : ψ2.hom = Q.presheaf.map (eqToHom hopen2).op := by
          simp [ψ2, Functor.mapIso_hom, Iso.op_hom]
        rw [← CommRingCat.comp_apply]
        have hcong := (Scheme.Hom.congr_app hleg2.symm U).symm
        have : (ι₂ ≫ d).app U ≫ ψ2.hom = g.app U := by
          rw [hψ, ← hcong]
        rw [this]))).mpr hg
  haveI := hE1
  haveI := hE2
  let BP := Γ(P, (ι₁ ≫ d) ⁻¹ᵁ U)
  let BQ := Γ(Q, (ι₂ ≫ d) ⁻¹ᵁ U)
  let e0 : Γ(P ⨿ Q, d ⁻¹ᵁ U) ≅ BP ⨯ BQ := Scheme.coprodPresheafObjIso (d ⁻¹ᵁ U)
  let t : LimitCone (pair BP BQ) :=
    ⟨CommRingCat.prodFan BP BQ, CommRingCat.prodFanIsLimit BP BQ⟩
  let e₂ : (BP ⨯ BQ) ≅ CommRingCat.of (BP × BQ) := limit.isoLimitCone t
  have hprod : Algebra.EssFiniteType Γ(S, U) (BP × BQ) :=
    Algebra.EssFiniteType.prod (R := Γ(S, U))
  refine (Algebra.EssFiniteType.iff_of_algEquiv
      (AlgEquiv.ofRingEquiv
        (e := (e0 ≪≫ e₂).commRingCatIsoToRingEquiv)
        (fun r => ?_))).mpr hprod
  show (e0 ≪≫ e₂).hom (d.app U r) = ((ι₁ ≫ d).app U r, (ι₂ ≫ d).app U r)
  have hfstFan : e₂.hom ≫ CommRingCat.ofHom (RingHom.fst BP BQ) = prod.fst := by
    simpa [e₂, t, CommRingCat.prodFan, BinaryFan.π_app_left] using
      (limit.isoLimitCone_hom_π t ⟨WalkingPair.left⟩)
  have hsndFan : e₂.hom ≫ CommRingCat.ofHom (RingHom.snd BP BQ) = prod.snd := by
    simpa [e₂, t, CommRingCat.prodFan, BinaryFan.π_app_right] using
      (limit.isoLimitCone_hom_π t ⟨WalkingPair.right⟩)
  apply Prod.ext
  · have hmor : d.app U ≫ (e0 ≪≫ e₂).hom ≫ CommRingCat.ofHom (RingHom.fst BP BQ) =
        (ι₁ ≫ d).app U := by
      rw [Iso.trans_hom, Category.assoc, hfstFan]
      change d.app U ≫ (Scheme.coprodPresheafObjIso (d ⁻¹ᵁ U)).hom ≫ prod.fst = (ι₁ ≫ d).app U
      rw [Scheme.coprodPresheafObjIso_hom_fst]
      exact (Scheme.Hom.comp_app ι₁ d U).symm
    have happ := RingHom.congr_fun (congr_arg CommRingCat.Hom.hom hmor) r
    rw [← happ]
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
      CommRingCat.hom_ofHom, RingHom.coe_fst]
  · have hmor : d.app U ≫ (e0 ≪≫ e₂).hom ≫ CommRingCat.ofHom (RingHom.snd BP BQ) =
        (ι₂ ≫ d).app U := by
      rw [Iso.trans_hom, Category.assoc, hsndFan]
      change d.app U ≫ (Scheme.coprodPresheafObjIso (d ⁻¹ᵁ U)).hom ≫ prod.snd = (ι₂ ≫ d).app U
      rw [Scheme.coprodPresheafObjIso_hom_snd]
      exact (Scheme.Hom.comp_app ι₂ d U).symm
    have happ := RingHom.congr_fun (congr_arg CommRingCat.Hom.hom hmor) r
    rw [← happ]
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
      CommRingCat.hom_ofHom, RingHom.coe_snd]

set_option backward.isDefEq.respectTransparency.types false in
/-- Essential finite type of sections depends only on the scheme map up to equality. -/
private theorem Algebra.EssFiniteType.of_scheme_hom_eq
    {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens} :
    letI := (f.app U).hom.toAlgebra
    letI := (g.app U).hom.toAlgebra
    (Algebra.EssFiniteType Γ(Y, U) Γ(X, f ⁻¹ᵁ U) ↔
      Algebra.EssFiniteType Γ(Y, U) Γ(X, g ⁻¹ᵁ U)) := by
  letI := (f.app U).hom.toAlgebra
  letI := (g.app U).hom.toAlgebra
  have hopen : g ⁻¹ᵁ U = f ⁻¹ᵁ U := (congr_arg (fun φ : X ⟶ Y => φ ⁻¹ᵁ U) h).symm
  let ψ : Γ(X, f ⁻¹ᵁ U) ≅ Γ(X, g ⁻¹ᵁ U) := X.presheaf.mapIso (eqToIso hopen).op
  exact Algebra.EssFiniteType.iff_of_algEquiv
    (AlgEquiv.ofRingEquiv (e := ψ.commRingCatIsoToRingEquiv) (fun r => by
      change ψ.hom (f.app U r) = g.app U r
      have hψ : ψ.hom = X.presheaf.map (eqToHom hopen).op := by
        simp [ψ, Functor.mapIso_hom, Iso.op_hom]
      rw [← CommRingCat.comp_apply]
      have hcong := (Scheme.Hom.congr_app h.symm U).symm
      have : f.app U ≫ ψ.hom = g.app U := by
        rw [hψ, ← hcong]
      rw [this]))

set_option backward.isDefEq.respectTransparency.types false in
/-- Sections of a finite coproduct of residue-field spectra are essentially of finite type. -/
private theorem Algebra.EssFiniteType.of_sigma_fromSpecResidueField
    {Y : Scheme.{u}} {ι : Type u} [Finite ι] (x : ι → Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    let g := Sigma.desc (fun i => Y.fromSpecResidueField (x i))
    letI := (g.app U).hom.toAlgebra
    Algebra.EssFiniteType Γ(Y, U)
      Γ(∐ fun i => Spec (Y.residueField (x i)), g ⁻¹ᵁ U) := by
  intro g
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  suffices hrec : ∀ n {ι : Type u} [Fintype ι] (x : ι → Y)
      (g : (∐ fun i => Spec (Y.residueField (x i))) ⟶ Y),
      g = Sigma.desc (fun i => Y.fromSpecResidueField (x i)) →
      Fintype.card ι = n →
      letI := (g.app U).hom.toAlgebra
      Algebra.EssFiniteType Γ(Y, U)
        Γ(∐ fun i => Spec (Y.residueField (x i)), g ⁻¹ᵁ U) by
    exact hrec (Fintype.card ι) x g rfl rfl
  intro n
  induction n with
  | zero =>
    intro ι _ x g _ hcard
    letI := (g.app U).hom.toAlgebra
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    let fam : ι → Scheme.{u} := fun i => Spec (Y.residueField (x i))
    haveI : IsEmpty (∐ fam : Scheme.{u}) :=
      (isInitial_iff_isEmpty (X := ∐ fam)).mp ⟨
        IsInitial.ofUniqueHom
          (fun Y => Sigma.desc (fun i => show fam i ⟶ Y from IsEmpty.elim ‹IsEmpty ι› i))
          (fun Y m => by
            apply Sigma.hom_ext
            intro i
            exact IsEmpty.elim ‹IsEmpty ι› i)⟩
    have hsub : Subsingleton Γ(∐ fam, g ⁻¹ᵁ U) := inferInstance
    have : Algebra.FiniteType Γ(Y, U) Γ(∐ fam, g ⁻¹ᵁ U) :=
      Algebra.FiniteType.of_surjective (Algebra.ofId _ _) fun b => ⟨0, hsub.elim _ _⟩
    infer_instance
  | succ n ih =>
    intro ι _ x g hg hcard
    letI := (g.app U).hom.toAlgebra
    letI : DecidableEq ι := Classical.decEq ι
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let α := {b : ι // b ≠ i0}
    letI : Fintype α := Fintype.ofFinite α
    have hcardα : Fintype.card α = n := by
      rw [Fintype.card_subtype_compl (fun b : ι => b = i0), Fintype.card_subtype_eq i0, hcard]
      omega
    let e : Option α ≃ ι := Equiv.optionSubtypeNe i0
    let fam : ι → Scheme.{u} := fun i => Spec (Y.residueField (x i))
    let Z : Option α → Scheme.{u} := fam ∘ ⇑e
    let legSome : (∐ fun i : α => Z (some i)) ⟶ Y :=
      Sigma.desc (fun i => Y.fromSpecResidueField (x (e (some i))))
    let legNone : Z none ⟶ Y := Y.fromSpecResidueField (x (e none))
    let d := coprod.desc legSome legNone
    letI := (legSome.app U).hom.toAlgebra
    letI := (legNone.app U).hom.toAlgebra
    letI := (d.app U).hom.toAlgebra
    have hSome : Algebra.EssFiniteType Γ(Y, U)
        Γ(∐ fun i : α => Z (some i), legSome ⁻¹ᵁ U) :=
      ih (x := fun i => x (e (some i))) legSome rfl hcardα
    have hNone : Algebra.EssFiniteType Γ(Y, U) Γ(Z none, legNone ⁻¹ᵁ U) :=
      HodgeAtoms.essFiniteType_app_fromSpecResidueField (x (e none)) hU
    have hd : Algebra.EssFiniteType Γ(Y, U)
        Γ((∐ fun i : α => Z (some i)) ⨿ Z none, d ⁻¹ᵁ U) :=
      Algebra.EssFiniteType.coprod_desc legSome legNone hSome hNone
    let φ : ((∐ fun i : α => Z (some i)) ⨿ Z none) ⟶ ∐ fam :=
      (sigmaOptionIso Z).hom ≫ (Sigma.reindex e fam).hom
    have hφ : φ ≫ g = d := by
      rw [hg]
      apply coprod.hom_ext
      · apply Sigma.hom_ext
        intro i
        simp [φ, d, legSome, sigmaOptionIso, Z]
        rw [Sigma.ι_comp_desc]
      · simp [φ, d, legNone, sigmaOptionIso, Z]
        rw [Sigma.ι_comp_desc]
    letI := ((φ ≫ g).app U).hom.toAlgebra
    have hcomp : Algebra.EssFiniteType Γ(Y, U)
        Γ((∐ fun i : α => Z (some i)) ⨿ Z none, (φ ≫ g) ⁻¹ᵁ U) :=
      (Algebra.EssFiniteType.of_scheme_hom_eq hφ.symm).mp hd
    exact (Algebra.EssFiniteType.of_scheme_iso_app (φ := φ) (gB := g) (U := U)).mpr hcomp



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite"]
theorem normalization_finite_at_generic_residue_field_coproduct
    (k : Type u) [Field k] (D : AlgebraicGeometry.Scheme.{u})
    (rho : D ⟶ AlgebraicGeometry.Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsReduced D]
    [AlgebraicGeometry.LocallyOfFiniteType rho]
    [AlgebraicGeometry.QuasiCompact rho] :
    AlgebraicGeometry.IsFinite
      (@AlgebraicGeometry.Scheme.Hom.fromNormalization _ D
        (CategoryTheory.Limits.Sigma.desc
          (fun Z : irreducibleComponents D =>
            D.fromSpecResidueField (Z.property.1.genericPoint)))
        (generic_residue_field_coproduct_quasi_compact k D rho)
        (generic_residue_field_coproduct_quasi_separated k D rho)) := by
  let g := CategoryTheory.Limits.Sigma.desc
    (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField (Z.property.1.genericPoint))
  letI : AlgebraicGeometry.QuasiCompact g :=
    generic_residue_field_coproduct_quasi_compact k D rho
  letI : AlgebraicGeometry.QuasiSeparated g :=
    generic_residue_field_coproduct_quasi_separated k D rho
  refine (AlgebraicGeometry.Scheme.Hom.isFinite_fromNormalization_iff g).mpr ?_
  intro U hU
  classical
  let X : AlgebraicGeometry.Scheme.{u} :=
    ∐ fun Z : irreducibleComponents D =>
      AlgebraicGeometry.Spec (D.residueField (Z.property.1.genericPoint))
  letI := (g.app U).hom.toAlgebra
  have hNagata : TauCeti.Ring.IsNagata (Γ(D, U)) := by
    let φ : k →+* Γ(D, U) :=
      (rho.appLE ⊤ U le_top).hom.comp
        (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    let : Algebra k Γ(D, U) := φ.toAlgebra
    have : Algebra.FiniteType k Γ(D, U) := by
      rw [← RingHom.finiteType_algebraMap]
      exact RingHom.FiniteType.comp
        (rho.finiteType_appLE (AlgebraicGeometry.isAffineOpen_top _) hU le_top)
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
    exact TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k (Γ(D, U))
  have hBred : _root_.IsReduced (Γ(X, g ⁻¹ᵁ U)) := by
    have hX : IsReduced X := by
      let fam : irreducibleComponents D → Scheme.{u} := fun Z =>
        Spec (D.residueField (Z.property.1.genericPoint))
      apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := sigmaOpenCover fam)
      intro i
      rw [show (sigmaOpenCover fam).X i = fam i from rfl]
      exact (affine_isReduced_iff _).2 inferInstance
    exact hX.component_reduced (g ⁻¹ᵁ U)
  have : Algebra.EssFiniteType (Γ(D, U)) (Γ(X, g ⁻¹ᵁ U)) := by
    have : IsNoetherian D := by
      have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
      have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
      exact {}
    have : Finite (irreducibleComponents D) :=
      finite_irreducibleComponents_of_isNoetherian.to_subtype
    simpa [g, X] using
      Algebra.EssFiniteType.of_sigma_fromSpecResidueField
        (fun Z : irreducibleComponents D => Z.property.1.genericPoint) hU
  exact TauCeti.Ring.IsNagata.finite_integralClosure (Γ(X, g ⁻¹ᵁ U))
