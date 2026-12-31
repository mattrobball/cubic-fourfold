module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory TopCat TopologicalSpace

universe u

/-- For every cochain complex `L` of abelian sheaves in degrees `≥ 0` that is exact in every
degree `n + 1` and whose terms have vanishing positive-degree Ext cohomology (in particular the
complex of an acyclic resolution), the `(n + 1)`-st homology of the global-sections complex is
naturally isomorphic to degree-one Ext cohomology of the `n`-th cycle sheaf of `L`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child2"]
theorem acyclic_resolution_positive_homology (X : TopCat.{u}) :
        ∃ e : ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
            (_ : ∀ j, L.ExactAt (j + 1))
            (_ : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (n : ℕ),
            (((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
              (ComplexShape.up ℕ)).obj L).homology (n + 1) ≅
              AddCommGrpCat.of (CategoryTheory.Sheaf.H.{u} (L.cycles n) 1),
          ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
            (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1)))
            (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL' : ∀ j, L'.ExactAt (j + 1))
            (hLa' : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L'.X j) (k + 1)))
            (g : L ⟶ L') (n : ℕ),
            HomologicalComplex.homologyMap
                (((CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
                  (ComplexShape.up ℕ)).map g) (n + 1) ≫
                  (e L' hL' hLa' n).hom =
              (e L hL hLa n).hom ≫ AddCommGrpCat.ofHom
                (CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) 1) :=
  open CategoryTheory.Category CategoryTheory.Limits Opposite in
  by
  classical
  let : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance
  let : Abelian (Sheaf AddCommGrpCat.{u} X) := inferInstance
  let : HasExt.{u} (Sheaf AddCommGrpCat.{u} X) := inferInstance
  let : ∀ (F : Sheaf AddCommGrpCat.{u} X) (p : ℕ), AddCommGroup (CategoryTheory.Sheaf.H.{u} F p) :=
    fun _ _ => Abelian.Ext.instAddCommGroup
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
  have mpr3_H0_iso_globalSections :
      Nonempty (CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0 ≅
        CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := by
    let hT : IsTerminal (⊤ : Opens X) := isTerminalTop
    let e : CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0 ≅
        (CategoryTheory.sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (op (⊤ : Opens X)) :=
      NatIso.ofComponents
        (fun F => (CategoryTheory.Sheaf.H.equiv₀ F hT).toAddCommGrpIso)
        (by
          intro F G f
          ext x
          exact (CategoryTheory.Sheaf.H.equiv₀_naturality hT f x).symm)
    exact ⟨e ≪≫ (CategoryTheory.Sheaf.ΓNatIsoSheafSections
      (Opens.grothendieckTopology X) AddCommGrpCat.{u} hT).symm⟩
  have mpr3_H0_preservesFiniteLimits :
      PreservesFiniteLimits
        (CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0) := by
    obtain ⟨e⟩ := mpr3_H0_iso_globalSections
    exact preservesFiniteLimits_of_natIso e.symm
  let : (show Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} from
      CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0).PreservesZeroMorphisms :=
    inferInstanceAs (CategoryTheory.Sheaf.functorH.{u}
      (Opens.grothendieckTopology X) 0).PreservesZeroMorphisms
  have mpr3_positive_homology :
      let H0 : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} := CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0
      ∃ e : ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
          (_ : ∀ j, L.ExactAt (j + 1))
          (_ : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (n : ℕ),
          ((H0.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).homology (n + 1) ≅
            AddCommGrpCat.of (CategoryTheory.Sheaf.H.{u} (L.cycles n) 1),
        ∀ (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
          (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1)))
          (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL' : ∀ j, L'.ExactAt (j + 1))
          (hLa' : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L'.X j) (k + 1)))
          (g : L ⟶ L') (n : ℕ),
          HomologicalComplex.homologyMap
              ((H0.mapHomologicalComplex (ComplexShape.up ℕ)).map g) (n + 1) ≫
                (e L' hL' hLa' n).hom =
            (e L hL hLa n).hom ≫ AddCommGrpCat.ofHom
              (CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) 1) := by
    let H0 : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} := CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0
    let : H0.Additive := inferInstanceAs
      (CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0).Additive
    let : PreservesFiniteLimits H0 := mpr3_H0_preservesFiniteLimits
    let K (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) : CochainComplex AddCommGrpCat.{u} ℕ :=
      (H0.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
    let S (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (n : ℕ) :
        ShortComplex (Sheaf AddCommGrpCat.{u} X) :=
      ShortComplex.mk (L.iCycles n) (L.toCycles n (n + 1))
        (mpr3_iCycles_toCycles_zero L n)
    have hS (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
        (n : ℕ) : (S L n).ShortExact :=
      mpr3_cycles_shortExact L n (hL n)
    let data (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) (hL : ∀ j, L.ExactAt (j + 1))
        (hLa : ∀ j k, Subsingleton (CategoryTheory.Sheaf.H.{u} (L.X j) (k + 1))) (n : ℕ) :
        ((K L).sc' n (n + 1) (n + 2)).LeftHomologyData := by
      let δ : H0.obj (L.cycles (n + 1)) ⟶
          AddCommGrpCat.of (CategoryTheory.Sheaf.H.{u} (L.cycles n) 1) :=
        AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.δ (hS L hL n) 0 1 rfl)
      have hδ : Epi δ := (AddCommGrpCat.epi_iff_surjective δ).2
        (mpr3_delta_surjective (hS L hL n) 0 (hLa n 0))
      let : Epi (AddCommGrpCat.ofHom
          (CategoryTheory.Sheaf.H.δ (hS L hL n) 0 1 rfl)) := hδ
      have wi : H0.map (L.iCycles (n + 1)) ≫ ((K L).sc' n (n + 1) (n + 2)).g = 0 := by
        change H0.map (L.iCycles (n + 1)) ≫
          H0.map (L.d (n + 1) (n + 2)) = 0
        rw [← H0.map_comp, L.iCycles_d, H0.map_zero]
      let hi : IsLimit (KernelFork.ofι (H0.map (L.iCycles (n + 1))) wi) :=
        KernelFork.mapIsLimit _ (L.cyclesIsKernel (n + 1) (n + 2) (by simp)) H0
      let : Mono (H0.map (L.iCycles (n + 1))) := Fork.IsLimit.mono hi
      have hf : hi.lift (KernelFork.ofι ((K L).sc' n (n + 1) (n + 2)).f
          ((K L).sc' n (n + 1) (n + 2)).zero) = H0.map (L.toCycles n (n + 1)) := by
        apply (cancel_mono (H0.map (L.iCycles (n + 1)))).1
        calc
          _ = H0.map (L.d n (n + 1)) := Fork.IsLimit.lift_ι hi
          _ = _ := (congrArg H0.map (L.toCycles_i n (n + 1))).symm.trans
            (H0.map_comp _ _)
      refine
        { K := H0.obj (L.cycles (n + 1))
          H := AddCommGrpCat.of (CategoryTheory.Sheaf.H.{u} (L.cycles n) 1)
          i := H0.map (L.iCycles (n + 1))
          π := δ
          wi := wi
          hi := hi
          wπ := ?_
          hπ := ?_ }
      · exact (congrArg (fun k => k ≫ δ) hf).trans
          ((CategoryTheory.Sheaf.H.longSequence_exact (hS L hL n) 0 1 rfl).zero 1)
      · exact isCokernelOfComp (𝟙 _) (H0.map (L.toCycles n (n + 1)))
          (CategoryTheory.Sheaf.H.longSequence_exact₃' (hS L hL n) 0 1 rfl).gIsCokernel
          (by
            exact (congrArg (fun k => k ≫ δ) hf).trans
              ((CategoryTheory.Sheaf.H.longSequence_exact (hS L hL n) 0 1 rfl).zero 1))
          ((id_comp _).trans hf)
    let α (n : ℕ) := HomologicalComplex.homologyFunctorIso'
      AddCommGrpCat.{u} (ComplexShape.up ℕ) n (n + 1) (n + 2) (by simp) (by simp)
    refine ⟨fun L hL hLa n => (α n).app (K L) ≪≫ (data L hL hLa n).homologyIso, ?_⟩
    intro L hL hLa L' hL' hLa' g n
    let φ : S L n ⟶ S L' n :=
      { τ₁ := HomologicalComplex.cyclesMap g n
        τ₂ := g.f n
        τ₃ := HomologicalComplex.cyclesMap g (n + 1)
        comm₁₂ := HomologicalComplex.cyclesMap_i g n
        comm₂₃ := (mpr3_toCycles_naturality g n).symm }
    let ψ := (HomologicalComplex.shortComplexFunctor' _ _ n (n + 1) (n + 2)).map
      ((H0.mapHomologicalComplex (ComplexShape.up ℕ)).map g)
    have hi : H0.map (HomologicalComplex.cyclesMap g (n + 1)) ≫ (data L' hL' hLa' n).i =
        (data L hL hLa n).i ≫ ψ.τ₂ := by
      change H0.map (HomologicalComplex.cyclesMap g (n + 1)) ≫
          H0.map (L'.iCycles (n + 1)) =
        H0.map (L.iCycles (n + 1)) ≫ H0.map (g.f (n + 1))
      simp only [← H0.map_comp, HomologicalComplex.cyclesMap_i]
    let γ : ShortComplex.LeftHomologyMapData ψ (data L hL hLa n) (data L' hL' hLa' n) :=
      { φK := H0.map (HomologicalComplex.cyclesMap g (n + 1))
        φH := AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map (HomologicalComplex.cyclesMap g n) 1)
        commi := hi
        commf' := mpr3_leftHomology_commf ψ (data L hL hLa n) (data L' hL' hLa' n) _ hi
        commπ := by
          ext x
          exact (CategoryTheory.Sheaf.H.δ_naturality 0 1 rfl
            (hS L hL n) (hS L' hL' n) φ x).symm }
    have hα : HomologicalComplex.homologyMap
        ((H0.mapHomologicalComplex (ComplexShape.up ℕ)).map g) (n + 1) ≫
          ((α n).app (K L')).hom =
        ((α n).app (K L)).hom ≫ ShortComplex.homologyMap ψ :=
      (α n).hom.naturality ((H0.mapHomologicalComplex (ComplexShape.up ℕ)).map g)
    change _ ≫ ((α n).app (K L')).hom ≫ (data L' hL' hLa' n).homologyIso.hom =
      (((α n).app (K L)).hom ≫ (data L hL hLa n).homologyIso.hom) ≫ γ.φH
    exact (assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ (data L' hL' hLa' n).homologyIso.hom) hα).trans
        ((assoc _ _ _).trans
          ((congrArg (fun k => ((α n).app (K L)).hom ≫ k) γ.homologyMap_comm).trans
            (assoc _ _ _).symm)))
  obtain ⟨κ, hκ⟩ := mpr3_positive_homology
  obtain ⟨ρ⟩ := mpr3_H0_iso_globalSections
  let H0 : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
    CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X) 0
  let q (p : ℕ) := Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex ρ (ComplexShape.up ℕ))
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) p)
  refine ⟨fun L hL hLa n => ((q (n + 1)).app L).symm ≪≫ κ L hL hLa n, ?_⟩
  intro L hL hLa L' hL' hLa' g n
  change _ ≫ (((q (n + 1)).app L').inv ≫ (κ L' hL' hLa' n).hom) =
    (((q (n + 1)).app L).inv ≫ (κ L hL hLa n).hom) ≫ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (κ L' hL' hLa' n).hom) ((q (n + 1)).inv.naturality g)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => ((q (n + 1)).app L).inv ≫ k) (hκ L hL hLa L' hL' hLa' g n)).trans
          (Category.assoc _ _ _).symm)))

end
