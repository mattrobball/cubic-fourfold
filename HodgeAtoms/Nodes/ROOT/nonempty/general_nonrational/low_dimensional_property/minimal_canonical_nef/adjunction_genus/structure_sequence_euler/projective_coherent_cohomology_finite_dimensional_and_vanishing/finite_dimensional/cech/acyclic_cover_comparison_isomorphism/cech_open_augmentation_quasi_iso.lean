module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.Topology.Sheaves.Cohomology.Restriction

public section

open CategoryTheory TopologicalSpace Limits Opposite

namespace HodgeAtoms

/-- On each nonempty finite intersection of an acyclic family, indexed by a nonempty finite
tuple, the augmentation into an injective resolution is a quasi-isomorphism after taking
sections. -/
@[blueprint "cech_open_augmentation_quasi_iso"]
theorem cechOpenAugmentation_quasiIso
    (X : TopCat.{0}) (I : Type) (U : I → TopologicalSpace.Opens X)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (h_acyclic : ∀ (J : Finset I), J.Nonempty → ∀ (q : ℕ), 0 < q →
      Subsingleton (CategoryTheory.Sheaf.H ((⨅ j ∈ J, U j).sheafRestrict.obj F) q))
    (R : CategoryTheory.InjectiveResolution F) (n : ℕ)
    (a : Fin (n + 1) → I) :
    let E := CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      (CategoryTheory.evaluation (TopologicalSpace.Opens X)ᵒᵖ AddCommGrpCat.{0}).obj
        (Opposite.op (∏ᶜ fun j => U (a j)))
    letI : E.PreservesZeroMorphisms := inferInstance
    QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat)) := by
  classical
  dsimp only
  let V : TopologicalSpace.Opens X := ∏ᶜ fun j => U (a j)
  let E := CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
    (CategoryTheory.evaluation (TopologicalSpace.Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op V)
  let J : Finset I := Finset.univ.image a
  have hJ : J.Nonempty := ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ 0)⟩
  have hVW : V = ⨅ j ∈ J, U j := by
    apply le_antisymm
    · refine le_iInf₂ fun i hi => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact leOfHom (Pi.π (fun j => U (a j)) j)
    · exact leOfHom (limit.lift (Discrete.functor fun j => U (a j))
        (Fan.mk (⨅ j ∈ J, U j) fun j =>
          homOfLE (iInf₂_le (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)))))
  have hV_acyclic : ∀ (q : ℕ), 0 < q →
      Subsingleton (CategoryTheory.Sheaf.H (V.sheafRestrict.obj F) q) := by
    intro q hq
    rw [hVW]
    exact h_acyclic J hJ q hq
  have hzero_succ : ∀ q : ℕ,
      IsZero (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).homology (q + 1)) := by
    intro q
    have : Subsingleton (CategoryTheory.Sheaf.H (V.sheafRestrict.obj F) (q + 1)) :=
      hV_acyclic (q + 1) (Nat.succ_pos q)
    have : Subsingleton (CategoryTheory.Sheaf.H'.{0} F (q + 1) V) :=
      (V.cohomologyPresheafObjIsoSheafRestrictH F (q + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
    let e2 : CategoryTheory.Sheaf.H'.{0} F (q + 1) V ≃+
        ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).homology (q + 1) :=
      Sheaf.H'.addEquivHomologyOfResolution (R.ι.f 0)
        R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ V
        (fun j k => Abelian.Ext.subsingleton_of_injective _ (R.cocomplex.X j) k) (q + 1)
    exact AddCommGrpCat.isZero_iff_subsingleton.mpr e2.symm.toEquiv.subsingleton
  -- Prove `QuasiIso` on the ℕ-indexed cochain complex.
  have hqNat : QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι) := by
    rw [quasiIso_iff]
    intro q
    rw [quasiIsoAt_iff_isIso_homologyMap]
    cases q with
    | zero =>
      have hker : IsLimit (KernelFork.ofι (R.ι.f 0) R.ι_f_zero_comp_complex_d) :=
        R.exact₀.fIsKernel
      let hkerE_fork :=
        (isLimitMapConeForkEquiv E (R.ι_f_zero_comp_complex_d.trans (Limits.comp_zero).symm))
          (isLimitOfPreserves E hker)
      let scS := ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((CochainComplex.single₀ _).obj F)).sc 0
      let scT := ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex).sc 0
      have hprev0 : (ComplexShape.up ℕ).prev 0 = 0 :=
        ComplexShape.prev_eq_self (ComplexShape.up ℕ) 0 (fun h => Nat.succ_ne_zero _ h)
      have hnext0 : (ComplexShape.up ℕ).next 0 = 1 :=
        ComplexShape.next_eq' _ rfl
      have hscT_g_aux : ∀ (k : ℕ) (hk : (ComplexShape.up ℕ).next 0 = k),
          scT.g = E.map (R.cocomplex.d 0 k) ≫
            eqToHom (congrArg (fun j => E.obj (R.cocomplex.X j)) hk.symm) := by
        intro k hk
        subst hk
        exact (Category.comp_id _).symm
      have hscT_g : scT.g = E.map (R.cocomplex.d 0 1) ≫
          eqToHom (congrArg (fun k => E.obj (R.cocomplex.X k)) hnext0.symm) :=
        hscT_g_aux 1 hnext0
      have hwiT : E.map (R.ι.f 0) ≫ scT.g = 0 := by
        rw [hscT_g, ← Category.assoc, ← E.map_comp, R.ι_f_zero_comp_complex_d, E.map_zero,
          Limits.zero_comp]
      have hkerE : IsLimit (KernelFork.ofι (E.map (R.ι.f 0)) hwiT) := by
        refine KernelFork.IsLimit.ofι _ _
          (fun {W} u hu => (Fork.IsLimit.lift' hkerE_fork u (by
            rw [E.map_zero, Limits.comp_zero,
              ← cancel_mono (eqToHom (congrArg (fun k => E.obj (R.cocomplex.X k)) hnext0.symm)),
              Limits.zero_comp, Category.assoc, ← hscT_g]
            exact hu)).1)
          (fun {W} u hu => (Fork.IsLimit.lift' hkerE_fork u _).2)
          (fun {W} u hu m hm => Fork.IsLimit.hom_ext hkerE_fork
            (hm.trans (Fork.IsLimit.lift' hkerE_fork u _).2.symm))
      have hS_f : scS.f = 0 := by
        change E.map (((CochainComplex.single₀ _).obj F).d ((ComplexShape.up ℕ).prev 0) 0) = 0
        rw [hprev0, HomologicalComplex.shape _ _ _ (by dsimp [ComplexShape.up]; omega),
          E.map_zero]
      have hS_g : scS.g = 0 := by
        change E.map (((CochainComplex.single₀ _).obj F).d 0 ((ComplexShape.up ℕ).next 0)) = 0
        have h1 : (((CochainComplex.single₀ _).obj F).d 0 ((ComplexShape.up ℕ).next 0)) = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ _ _ _
            (by rw [hnext0]; exact Nat.succ_ne_zero 0)).eq_of_tgt _ _
        rw [h1, E.map_zero]
      let hS : scS.LeftHomologyData := ShortComplex.LeftHomologyData.ofZeros scS hS_f hS_g
      have hT_f : scT.f = 0 := by
        change E.map (R.cocomplex.d ((ComplexShape.up ℕ).prev 0) 0) = 0
        rw [hprev0, HomologicalComplex.shape _ _ _ (by dsimp [ComplexShape.up]; omega),
          E.map_zero]
      have hT_lift0 : (KernelFork.IsLimit.lift' hkerE scT.f (by rw [hT_f, Limits.zero_comp])).1 = 0 :=
        Fork.IsLimit.hom_ext hkerE
          (((KernelFork.IsLimit.lift' hkerE scT.f _).2).trans (hT_f.trans (Limits.zero_comp).symm))
      let hT : scT.LeftHomologyData :=
        { K := E.obj F
          H := E.obj F
          i := E.map (R.ι.f 0)
          π := 𝟙 (E.obj F)
          wi := hwiT
          hi := hkerE
          wπ := (Category.comp_id _).trans hT_lift0
          hπ := CokernelCofork.IsColimit.ofπ (𝟙 _) ((Category.comp_id _).trans hT_lift0)
            (fun g _ => g)
            (fun _ _ => Category.id_comp _) (fun _ _ _ h => (Category.id_comp _).symm.trans h) }
      let φsc := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 0).map
        ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι)
      let hdata : ShortComplex.LeftHomologyMapData φsc hS hT :=
        { φK := 𝟙 (E.obj F)
          φH := 𝟙 (E.obj F)
          commi := by
            change 𝟙 (E.obj F) ≫ E.map (R.ι.f 0) = E.map (R.ι.f 0) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id]
          commf' := by
            have hT_f' : hT.f' = 0 := Fork.IsLimit.hom_ext hkerE
              ((hT.f'_i).trans (hT_f.trans (Limits.zero_comp).symm))
            have hS_f' : hS.f' = 0 := by
              change scS.f = 0
              exact hS_f
            rw [hS_f', hT_f', Limits.zero_comp, Limits.comp_zero]
          commπ := by
            change 𝟙 (E.obj F) ≫ 𝟙 (E.obj F) = 𝟙 (E.obj F) ≫ 𝟙 (E.obj F)
            rfl }
      have : IsIso hdata.φH := ⟨𝟙 (E.obj F), Category.id_comp _, Category.id_comp _⟩
      have hisoH : IsIso (ShortComplex.homologyMap φsc) := by
        rw [hdata.homologyMap_eq]
        infer_instance
      exact hisoH
    | succ q =>
      have hsrcX : IsZero (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((CochainComplex.single₀ _).obj F)).X (q + 1)) :=
        E.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero q))
      have hsrc : IsZero (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((CochainComplex.single₀ _).obj F)).homology (q + 1)) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _ hsrcX
      exact isIso_of_source_target_iso_zero _ hsrc.isoZero (hzero_succ q).isoZero
  -- Transfer `QuasiIso` through `extendMap`.
  have hqExt : QuasiIso (HomologicalComplex.extendMap
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι) ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hqNat
  have hsq := HomologicalComplex.mapExtendCanonicalIso_naturality E
    ((CochainComplex.single₀ _).obj F) ComplexShape.embeddingUpNat R.ι
  have hcomp : QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat) ≫
      (HomologicalComplex.mapExtendCanonicalIso E R.cocomplex ComplexShape.embeddingUpNat).hom) := by
    rw [hsq]
    infer_instance
  exact quasiIso_of_comp_right _
    (HomologicalComplex.mapExtendCanonicalIso E R.cocomplex ComplexShape.embeddingUpNat).hom

end HodgeAtoms
