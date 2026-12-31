module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory TopCat TopologicalSpace

universe u

/-- For every acyclic resolution `0 → F → L⁰ → L¹ → ⋯` of abelian sheaves (augmentation `ι`
a monomorphism with `F → L⁰ → L¹` exact, `L` exact in every degree `n + 1`, and every `Lʲ` with
vanishing positive-degree Ext cohomology), Ext cohomology of `F` in degree `n + 1` is naturally
isomorphic to degree-one Ext cohomology of the `n`-th cycle sheaf of `L`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child4"]
theorem acyclic_resolution_dimension_shifting (X : TopCat.{u}) :
    ∃ e : ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (_ : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (_ : ∀ j, L.ExactAt (j + 1))
        (_ : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (n : ℕ),
        CategoryTheory.Sheaf.H.{u} F (n + 1) ≃+ CategoryTheory.Sheaf.H.{u} (L.cycles n) 1,
      ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (hL : ∀ j, L.ExactAt (j + 1))
        (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1)))
        (F' : Sheaf AddCommGrpCat.{u} X) (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι' : F' ⟶ L'.X 0) [Mono ι'] (hι' : ι' ≫ L'.d 0 1 = 0)
        (hex' : (ShortComplex.mk ι' (L'.d 0 1) hι').Exact) (hL' : ∀ j, L'.ExactAt (j + 1))
        (hLa' : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L'.X j) (k + 1)))
        (f : F ⟶ F') (g : L ⟶ L') (_ : ι ≫ g.f 0 = f ≫ ι')
        (n : ℕ) (x : CategoryTheory.Sheaf.H.{u} F (n + 1)),
        e F' L' ι' hι' hex' hL' hLa' n (CategoryTheory.Sheaf.H.map f (n + 1) x) =
          CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) 1
            (e F L ι hι hex hL hLa n x) :=
  open CategoryTheory.Category CategoryTheory.Limits Opposite in
  by
    classical
    let : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance
    let : Abelian (Sheaf AddCommGrpCat.{u} X) := inferInstance
    let : HasExt.{u} (Sheaf AddCommGrpCat.{u} X) := inferInstance
    let : ∀ (F : Sheaf AddCommGrpCat.{u} X) (p : ℕ), AddCommGroup (CategoryTheory.Sheaf.H.{u} F p) := fun _ _ => Abelian.Ext.instAddCommGroup
    have mpr3_iCycles_toCycles_zero
        (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (n : ℕ) :
        L.iCycles n ≫ L.toCycles n (n + 1) = 0 := by
      rw [← cancel_mono (L.iCycles (n + 1)), assoc, L.toCycles_i,
        L.iCycles_d, zero_comp]
    have mpr3_epi_toCycles
        (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (n : ℕ) (h : L.ExactAt (n + 1)) :
        Epi (L.toCycles n (n + 1)) := by
      have hprev : (ComplexShape.up ℕ).prev (n + 1) = n :=
        (ComplexShape.up ℕ).prev_eq' (show n + 1 = n + 1 from rfl)
      have hto : L.toCycles ((ComplexShape.up ℕ).prev (n + 1)) (n + 1) =
          (L.sc (n + 1)).toCycles := by
        apply (cancel_mono (L.iCycles (n + 1))).1
        rw [L.toCycles_i]
        change (L.sc (n + 1)).f =
          (L.sc (n + 1)).toCycles ≫ (L.sc (n + 1)).iCycles
        exact (ShortComplex.toCycles_i _).symm
      have he : Epi (L.toCycles ((ComplexShape.up ℕ).prev (n + 1)) (n + 1)) := by
        rw [hto]
        exact ShortComplex.Exact.epi_toCycles h
      exact Eq.mp (congrArg (fun i : ℕ => Epi (L.toCycles i (n + 1))) hprev) he
    have mpr3_cycles_shortExact
        (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (n : ℕ) (h : L.ExactAt (n + 1)) :
        (ShortComplex.mk (L.iCycles n) (L.toCycles n (n + 1))
          (mpr3_iCycles_toCycles_zero L n)).ShortExact := by
      refine
        { exact := ?_
          mono_f := inferInstanceAs (Mono (L.iCycles n))
          epi_g := mpr3_epi_toCycles L n h }
      apply ShortComplex.exact_of_f_is_kernel
      exact isKernelOfComp (L.iCycles (n + 1)) (L.d n (n + 1))
        (L.cyclesIsKernel n (n + 1)
          ((ComplexShape.up ℕ).next_eq' (show n + 1 = n + 1 from rfl)))
        (mpr3_iCycles_toCycles_zero L n) (L.toCycles_i n (n + 1))
    have mpr3_toCycles_naturality
        {L L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ} (g : L ⟶ L') (n : ℕ) :
        L.toCycles n (n + 1) ≫ HomologicalComplex.cyclesMap g (n + 1) =
          g.f n ≫ L'.toCycles n (n + 1) := by
      apply (cancel_mono (L'.iCycles (n + 1))).1
      simp only [assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.toCycles_i_assoc, HomologicalComplex.toCycles_i]
      exact (g.comm n (n + 1)).symm
    have mpr3_leftHomology_commf
        {S S' : ShortComplex AddCommGrpCat.{u}} (φ : S ⟶ S')
        (h : S.LeftHomologyData) (h' : S'.LeftHomologyData)
        (φK : h.K ⟶ h'.K) (hi : φK ≫ h'.i = h.i ≫ φ.τ₂) :
        h.f' ≫ φK = φ.τ₁ ≫ h'.f' := by
      apply (cancel_mono h'.i).1
      calc
        (h.f' ≫ φK) ≫ h'.i = S.f ≫ φ.τ₂ := by
          rw [assoc, hi, h.f'_i_assoc]
        _ = (φ.τ₁ ≫ h'.f') ≫ h'.i := by
          rw [assoc, h'.f'_i, φ.comm₁₂]
    have mpr3_delta_surjective
        {S : ShortComplex (Sheaf AddCommGrpCat.{u} X)}
        (hS : S.ShortExact) (n : ℕ)
        (h1 : Subsingleton (CategoryTheory.Sheaf.H.{u} S.X₂ (n + 1))) :
        Function.Surjective (CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl) := by
      intro x
      exact CategoryTheory.Sheaf.H.longSequence_exact₁ hS x (h1.elim _ _) rfl
    have mpr3_delta_bijective
        {S : ShortComplex (Sheaf AddCommGrpCat.{u} X)}
        (hS : S.ShortExact) (n : ℕ)
        (h0 : Subsingleton (CategoryTheory.Sheaf.H.{u} S.X₂ n))
        (h1 : Subsingleton (CategoryTheory.Sheaf.H.{u} S.X₂ (n + 1))) :
        Function.Bijective (CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl) := by
      refine ⟨?_, mpr3_delta_surjective hS n h1⟩
      apply (injective_iff_map_eq_zero (CategoryTheory.Sheaf.H.δ hS n (n + 1) rfl)).2
      intro x hx
      obtain ⟨y, hy⟩ := CategoryTheory.Sheaf.H.longSequence_exact₃ hS x rfl hx
      rw [h0.elim y 0, map_zero] at hy
      exact hy.symm
    have mpr3_augmentation_iso :
        ∃ η : ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
            (ι : F ⟶ L.X 0) (_ : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
            (_ : (ShortComplex.mk ι (L.d 0 1) hι).Exact), F ≅ L.cycles 0,
          (∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
            (ι : F ⟶ L.X 0) (hm : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
            (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact),
            (η F L ι hm hι hex).hom ≫ L.iCycles 0 = ι) ∧
          ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
            (ι : F ⟶ L.X 0) (hm : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
            (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact)
            (F' : Sheaf AddCommGrpCat.{u} X) (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
            (ι' : F' ⟶ L'.X 0) (hm' : Mono ι') (hι' : ι' ≫ L'.d 0 1 = 0)
            (hex' : (ShortComplex.mk ι' (L'.d 0 1) hι').Exact)
            (f : F ⟶ F') (g : L ⟶ L') (_ : ι ≫ g.f 0 = f ≫ ι'),
            (η F L ι hm hι hex).hom ≫ HomologicalComplex.cyclesMap g 0 =
              f ≫ (η F' L' ι' hm' hι' hex').hom := by
      let η (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
          (ι : F ⟶ L.X 0) (hι : ι ≫ L.d 0 1 = 0) : F ⟶ L.cycles 0 :=
        L.liftCycles ι 1 (by simp) hι
      have hη (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
          (ι : F ⟶ L.X 0) (hm : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
          (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) : IsIso (η F L ι hι) :=
        (CochainComplex.isIso_liftCycles_iff L ι hι).2 ⟨hex, hm⟩
      refine ⟨fun F L ι hm hι hex => by letI := hη F L ι hm hι hex; exact asIso (η F L ι hι),
        ?_, ?_⟩
      · intro F L ι hm hι hex
        exact L.liftCycles_i ι 1 (by simp) hι
      · intro F L ι hm hι hex F' L' ι' hm' hι' hex' f g h
        change η F L ι hι ≫ HomologicalComplex.cyclesMap g 0 = f ≫ η F' L' ι' hι'
        apply (cancel_mono (L'.iCycles 0)).1
        dsimp only [η]
        simpa only [assoc, HomologicalComplex.cyclesMap_i,
          HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i] using h
    have mpr3_iterated_delta :
        ∃ e : ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
            (_ : ∀ j, L.ExactAt (j + 1))
            (_ : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (n q : ℕ),
            CategoryTheory.Sheaf.H.{u} (L.cycles n) (q + 1) ≃+
              CategoryTheory.Sheaf.H.{u} (L.cycles 0) (n + q + 1),
          ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
            (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1)))
            (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL' : ∀ j, L'.ExactAt (j + 1))
            (hLa' : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L'.X j) (k + 1)))
            (g : L ⟶ L') (n q : ℕ) (x : CategoryTheory.Sheaf.H.{u} (L.cycles n) (q + 1)),
            e L' hL' hLa' n q
                (CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) (q + 1) x) =
              CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g 0) (n + q + 1)
                (e L hL hLa n q x) := by
      have cast_natural (F G : Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G)
          (i j : ℕ) (h : i = j) (x : CategoryTheory.Sheaf.H.{u} F i) :
          AddEquiv.cast (M := fun k => CategoryTheory.Sheaf.H.{u} G k) h
              (CategoryTheory.Sheaf.H.map f i x) =
            CategoryTheory.Sheaf.H.map f j
              (AddEquiv.cast (M := fun k => CategoryTheory.Sheaf.H.{u} F k) h x) := by
        subst j
        rfl
      have step : ∀ n : ℕ,
          ∃ e : ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
              (_ : ∀ j, L.ExactAt (j + 1))
              (_ : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (q : ℕ),
              CategoryTheory.Sheaf.H.{u} (L.cycles n) (q + 1) ≃+
                CategoryTheory.Sheaf.H.{u} (L.cycles 0) (n + q + 1),
            ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
              (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1)))
              (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL' : ∀ j, L'.ExactAt (j + 1))
              (hLa' : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L'.X j) (k + 1)))
              (g : L ⟶ L') (q : ℕ) (x : CategoryTheory.Sheaf.H.{u} (L.cycles n) (q + 1)),
              e L' hL' hLa' q
                  (CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) (q + 1) x) =
                CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g 0) (n + q + 1)
                  (e L hL hLa q x) := by
        intro n
        induction n with
        | zero =>
          refine ⟨fun L _ _ q => AddEquiv.cast
            (M := fun k => CategoryTheory.Sheaf.H.{u} (L.cycles 0) k)
            (congrArg (fun k => k + 1) (Nat.zero_add q).symm), ?_⟩
          intro L hL hLa L' hL' hLa' g q x
          exact cast_natural _ _ (HomologicalComplex.cyclesMap g 0)
            (q + 1) (0 + q + 1) (congrArg (fun k => k + 1) (Nat.zero_add q).symm) x
        | succ n ih =>
          obtain ⟨e, he⟩ := ih
          have hdegree (q : ℕ) : n + (q + 1) + 1 = (n + 1) + q + 1 := by omega
          let δ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
              (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (q : ℕ) :
              CategoryTheory.Sheaf.H.{u} (L.cycles (n + 1)) (q + 1) ≃+
                CategoryTheory.Sheaf.H.{u} (L.cycles n) (q + 1 + 1) :=
            AddEquiv.ofBijective
              (CategoryTheory.Sheaf.H.δ (mpr3_cycles_shortExact L n (hL n))
                (q + 1) (q + 1 + 1) rfl)
              (mpr3_delta_bijective (mpr3_cycles_shortExact L n (hL n))
                (q + 1) (hLa n q) (hLa n (q + 1)))
          refine ⟨fun L hL hLa q => ((δ L hL hLa q).trans (e L hL hLa (q + 1))).trans
            (AddEquiv.cast (M := fun k => CategoryTheory.Sheaf.H.{u} (L.cycles 0) k)
              (hdegree q)), ?_⟩
          intro L hL hLa L' hL' hLa' g q x
          let φ : ShortComplex.mk (L.iCycles n) (L.toCycles n (n + 1))
              (mpr3_iCycles_toCycles_zero L n) ⟶
              ShortComplex.mk (L'.iCycles n) (L'.toCycles n (n + 1))
                (mpr3_iCycles_toCycles_zero L' n) :=
            { τ₁ := HomologicalComplex.cyclesMap g n
              τ₂ := g.f n
              τ₃ := HomologicalComplex.cyclesMap g (n + 1)
              comm₁₂ := HomologicalComplex.cyclesMap_i g n
              comm₂₃ := (mpr3_toCycles_naturality g n).symm }
          change AddEquiv.cast
              (M := fun k => CategoryTheory.Sheaf.H.{u} (L'.cycles 0) k) (hdegree q)
              (e L' hL' hLa' (q + 1)
                (CategoryTheory.Sheaf.H.δ (mpr3_cycles_shortExact L' n (hL' n))
                  (q + 1) (q + 1 + 1) rfl
                  (CategoryTheory.Sheaf.H.map φ.τ₃ (q + 1) x))) = _
          rw [CategoryTheory.Sheaf.H.δ_naturality (q + 1) (q + 1 + 1) rfl
            (mpr3_cycles_shortExact L n (hL n))
            (mpr3_cycles_shortExact L' n (hL' n)) φ]
          rw [he L hL hLa L' hL' hLa' g (q + 1)]
          exact cast_natural _ _ (HomologicalComplex.cyclesMap g 0)
            (n + (q + 1) + 1) ((n + 1) + q + 1) (hdegree q)
            (e L hL hLa (q + 1)
              (CategoryTheory.Sheaf.H.δ (mpr3_cycles_shortExact L n (hL n))
                (q + 1) (q + 1 + 1) rfl x))
      choose e he using step
      exact ⟨fun L hL hLa n q => e n L hL hLa q,
        fun L hL hLa L' hL' hLa' g n q x => he n L hL hLa L' hL' hLa' g q x⟩
    obtain ⟨η, _, hη⟩ := mpr3_augmentation_iso
    obtain ⟨E, hE⟩ := mpr3_iterated_delta
    let ηH (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) (hm : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
        (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) (q : ℕ) :
        CategoryTheory.Sheaf.H.{u} F q ≃+
          CategoryTheory.Sheaf.H.{u} (L.cycles 0) q :=
      ((CategoryTheory.Sheaf.functorH.{u}
        (Opens.grothendieckTopology X) q).mapIso (η F L ι hm hι hex)).addCommGroupIsoToAddEquiv
    refine ⟨fun F L ι hm hι hex hL hLa n =>
      (ηH F L ι hm hι hex (n + 1)).trans (E L hL hLa n 0).symm, ?_⟩
    intro F L ι hm hι hex hL hLa F' L' ι' hm' hι' hex' hL' hLa' f g h n x
    apply (E L' hL' hLa' n 0).injective
    change E L' hL' hLa' n 0 ((E L' hL' hLa' n 0).symm (ηH F' L' ι' hm' hι' hex' (n + 1)
        (CategoryTheory.Sheaf.H.map f (n + 1) x))) =
      E L' hL' hLa' n 0 (CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) 1
        ((E L hL hLa n 0).symm (ηH F L ι hm hι hex (n + 1) x)))
    have hn : ηH F' L' ι' hm' hι' hex' (n + 1) (CategoryTheory.Sheaf.H.map f (n + 1) x) =
        CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g 0) (n + 1)
          (ηH F L ι hm hι hex (n + 1) x) := by
      exact (CategoryTheory.Sheaf.H.map_comp_apply f (η F' L' ι' hm' hι' hex').hom x).symm.trans
        ((congrArg (fun k => CategoryTheory.Sheaf.H.map k (n + 1) x)
          (hη F L ι hm hι hex F' L' ι' hm' hι' hex' f g h).symm).trans
          (CategoryTheory.Sheaf.H.map_comp_apply (η F L ι hm hι hex).hom
            (HomologicalComplex.cyclesMap g 0) x))
    exact ((E L' hL' hLa' n 0).apply_symm_apply _).trans
      (hn.trans
        ((congrArg (CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g 0) (n + 1))
          ((E L hL hLa n 0).apply_symm_apply (ηH F L ι hm hι hex (n + 1) x))).symm.trans
          (hE L hL hLa L' hL' hLa' g n 0 ((E L hL hLa n 0).symm (ηH F L ι hm hι hex (n + 1) x))).symm))
